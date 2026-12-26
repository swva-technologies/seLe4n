-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Lifecycle.Operations.Cleanup
import SeLe4n.Kernel.Architecture.PageTableInstall
-- WS-SM SM6.E: `returnDonatedSchedContext_preserves_objects_invExt` (AI4-A).
import SeLe4n.Kernel.IPC.Invariant.Defs

/-!
AN4-G.5 (LIF-M05) child module extracted from
`SeLe4n.Kernel.Lifecycle.Operations`. Contains the cleanup-primitive
preservation theorems, the `detachCNodeSlots` helper, the composite
`lifecyclePreRetypeCleanup` pipeline and the named `lifecycleCleanupPipeline`
wrapper (AN4-G.2). Private helpers are promoted to file-boundary scope so the
sibling `ScrubAndUntyped` and `RetypeWrappers` modules can reference them.

The pipeline is an object's destroy step.  The in-place retype that ran it was
retired at WS-ZA ZA5.4 part 14 (every object is carved from an untyped), so no
transition runs it now; it is kept for seL4's `finaliseCap` on a kernel
object's final delete, which reuses it (WS-ZA ZA5.4
part 24; `docs/REGISTERED_DEBT.md`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (bootCoreId)

-- ============================================================================
-- R4-A: Cleanup preservation theorems
-- ============================================================================

/-- WS-ZA ZA4.4, WS-WQ: the unlink writes `objects` and nothing else — the ring
links and one notification, each a record update of the state's object store.
Every component frame below is read off this. -/
theorem removeFromNotificationWaitQueue_eq_objects (st : SystemState) (tid : SeLe4n.ThreadId) :
    ∃ objs, removeFromNotificationWaitQueue st tid = { st with objects := objs } := by
  unfold removeFromNotificationWaitQueue
  split
  · split
    · split
      · exact ⟨_, rfl⟩
      · exact ⟨st.objects, rfl⟩
    · exact ⟨st.objects, rfl⟩
  · exact ⟨st.objects, rfl⟩

/-- W6-B: removeFromNotificationWaitQueue only modifies `objects`, preserving
    scheduler and lifecycle simultaneously. -/
theorem removeFromNotificationWaitQueue_preserves
    (st : SystemState) (tid : SeLe4n.ThreadId) :
    (removeFromNotificationWaitQueue st tid).scheduler = st.scheduler ∧
    (removeFromNotificationWaitQueue st tid).lifecycle = st.lifecycle := by
  obtain ⟨_, h⟩ := removeFromNotificationWaitQueue_eq_objects st tid
  rw [h]; exact ⟨rfl, rfl⟩

/-- WS-SM SM8.B: removeFromNotificationWaitQueue only modifies `objects` —
the machine is framed. -/
theorem removeFromNotificationWaitQueue_machine_eq
    (st : SystemState) (tid : SeLe4n.ThreadId) :
    (removeFromNotificationWaitQueue st tid).machine = st.machine := by
  obtain ⟨_, h⟩ := removeFromNotificationWaitQueue_eq_objects st tid
  rw [h]

/-- R4-A.2: removeFromNotificationWaitQueue preserves the scheduler. -/
theorem removeFromNotificationWaitQueue_scheduler_eq
    (st : SystemState) (tid : SeLe4n.ThreadId) :
    (removeFromNotificationWaitQueue st tid).scheduler = st.scheduler :=
  (removeFromNotificationWaitQueue_preserves st tid).1

/-- R4-A.2: removeFromNotificationWaitQueue preserves lifecycle metadata. -/
theorem removeFromNotificationWaitQueue_lifecycle_eq
    (st : SystemState) (tid : SeLe4n.ThreadId) :
    (removeFromNotificationWaitQueue st tid).lifecycle = st.lifecycle :=
  (removeFromNotificationWaitQueue_preserves st tid).2

/-- WS-SM SM7.B: removeFromNotificationWaitQueue only modifies `objects`
— the TLB-shootdown state is framed. -/
theorem removeFromNotificationWaitQueue_tlbShootdown_eq
    (st : SystemState) (tid : SeLe4n.ThreadId) :
    (removeFromNotificationWaitQueue st tid).tlbShootdown = st.tlbShootdown := by
  obtain ⟨_, h⟩ := removeFromNotificationWaitQueue_eq_objects st tid
  rw [h]

-- ============================================================================
-- WS-WQ: the endpoint dequeue (`removeFromBlockingEndpoint`, seL4's
-- `tcbEPDequeue`) — ring links, then one endpoint word
-- ============================================================================

/-- WS-WQ: the endpoint dequeue writes `objects` and nothing else — the ring
links and one endpoint's word. -/
theorem removeFromBlockingEndpoint_eq_objects (st : SystemState) (tid : SeLe4n.ThreadId)
    (e : SeLe4n.ObjId) :
    ∃ objs, removeFromBlockingEndpoint st tid e = { st with objects := objs } := by
  unfold removeFromBlockingEndpoint
  split
  · exact ⟨_, rfl⟩
  · exact ⟨st.objects, rfl⟩

/-- WS-WQ: the destroy path's dequeue writes `objects` and nothing else. -/
theorem removeFromEndpointWaitQueue_eq_objects (st : SystemState) (tid : SeLe4n.ThreadId) :
    ∃ objs, removeFromEndpointWaitQueue st tid = { st with objects := objs } := by
  unfold removeFromEndpointWaitQueue
  split
  · split
    · exact removeFromBlockingEndpoint_eq_objects _ _ _
    · exact removeFromBlockingEndpoint_eq_objects _ _ _
    · exact removeFromBlockingEndpoint_eq_objects _ _ _
    · exact ⟨st.objects, rfl⟩
  · exact ⟨st.objects, rfl⟩

/-- **A property of the state and of every endpoint dequeue out of it is a
property of the destroy path's dequeue.** -/
theorem removeFromEndpointWaitQueue_elim {P : SystemState → Prop} (st : SystemState)
    (tid : SeLe4n.ThreadId) (hS : P st) (hB : ∀ e, P (removeFromBlockingEndpoint st tid e)) :
    P (removeFromEndpointWaitQueue st tid) := by
  unfold removeFromEndpointWaitQueue
  split
  · split
    · exact hB _
    · exact hB _
    · exact hB _
    · exact hS
  · exact hS

theorem removeFromBlockingEndpoint_preserves (st : SystemState) (tid : SeLe4n.ThreadId)
    (e : SeLe4n.ObjId) :
    (removeFromBlockingEndpoint st tid e).scheduler = st.scheduler ∧
    (removeFromBlockingEndpoint st tid e).lifecycle = st.lifecycle := by
  obtain ⟨_, h⟩ := removeFromBlockingEndpoint_eq_objects st tid e
  rw [h]; exact ⟨rfl, rfl⟩

theorem removeFromBlockingEndpoint_scheduler_eq (st : SystemState) (tid : SeLe4n.ThreadId)
    (e : SeLe4n.ObjId) : (removeFromBlockingEndpoint st tid e).scheduler = st.scheduler :=
  (removeFromBlockingEndpoint_preserves st tid e).1

theorem removeFromBlockingEndpoint_lifecycle_eq (st : SystemState) (tid : SeLe4n.ThreadId)
    (e : SeLe4n.ObjId) : (removeFromBlockingEndpoint st tid e).lifecycle = st.lifecycle :=
  (removeFromBlockingEndpoint_preserves st tid e).2

theorem removeFromBlockingEndpoint_tlbShootdown_eq (st : SystemState) (tid : SeLe4n.ThreadId)
    (e : SeLe4n.ObjId) :
    (removeFromBlockingEndpoint st tid e).tlbShootdown = st.tlbShootdown := by
  obtain ⟨_, h⟩ := removeFromBlockingEndpoint_eq_objects st tid e
  rw [h]

theorem removeFromBlockingEndpoint_machine_eq (st : SystemState) (tid : SeLe4n.ThreadId)
    (e : SeLe4n.ObjId) : (removeFromBlockingEndpoint st tid e).machine = st.machine := by
  obtain ⟨_, h⟩ := removeFromBlockingEndpoint_eq_objects st tid e
  rw [h]

theorem removeFromEndpointWaitQueue_preserves (st : SystemState) (tid : SeLe4n.ThreadId) :
    (removeFromEndpointWaitQueue st tid).scheduler = st.scheduler ∧
    (removeFromEndpointWaitQueue st tid).lifecycle = st.lifecycle := by
  obtain ⟨_, h⟩ := removeFromEndpointWaitQueue_eq_objects st tid
  rw [h]; exact ⟨rfl, rfl⟩

theorem removeFromEndpointWaitQueue_scheduler_eq (st : SystemState) (tid : SeLe4n.ThreadId) :
    (removeFromEndpointWaitQueue st tid).scheduler = st.scheduler :=
  (removeFromEndpointWaitQueue_preserves st tid).1

theorem removeFromEndpointWaitQueue_lifecycle_eq (st : SystemState) (tid : SeLe4n.ThreadId) :
    (removeFromEndpointWaitQueue st tid).lifecycle = st.lifecycle :=
  (removeFromEndpointWaitQueue_preserves st tid).2

theorem removeFromEndpointWaitQueue_tlbShootdown_eq (st : SystemState) (tid : SeLe4n.ThreadId) :
    (removeFromEndpointWaitQueue st tid).tlbShootdown = st.tlbShootdown := by
  obtain ⟨_, h⟩ := removeFromEndpointWaitQueue_eq_objects st tid
  rw [h]

theorem removeFromEndpointWaitQueue_machine_eq (st : SystemState) (tid : SeLe4n.ThreadId) :
    (removeFromEndpointWaitQueue st tid).machine = st.machine := by
  obtain ⟨_, h⟩ := removeFromEndpointWaitQueue_eq_objects st tid
  rw [h]

/-- WS-WQ: what the endpoint dequeue may do to one slot of the object table —
nothing, an endpoint whose word alone is rewritten, or a TCB whose ring links
alone are rewritten (the dequeued thread and its neighbours). -/
def epUnlinkSlotRel (o o' : Option KernelObject) : Prop :=
  o' = o ∨
  (∃ e c, o = some (.endpoint e) ∧ o' = some (.endpoint { e with waitHeadCode := c })) ∨
  (∃ t t', o = some (.tcb t) ∧ o' = some (.tcb t') ∧ tcbNtfnLinkRewrite t' t)

/-- The endpoint dequeue's reach from `st`: the table stays well formed and
every slot is related to its pre-state reading. -/
def epUnlinkReach (st s : SystemState) : Prop :=
  s.objects.invExt ∧ ∀ k : SeLe4n.ObjId, epUnlinkSlotRel (st.objects[k]?) (s.objects[k]?)

theorem epUnlinkReach.refl {st : SystemState} (hInv : st.objects.invExt) : epUnlinkReach st st :=
  ⟨hInv, fun _ => Or.inl rfl⟩

/-- **WS-WQ: the endpoint dequeue in one statement.**  It rewrites ring links
(`WaitRing.removeLinks`) and the endpoint's word; every other slot is
untouched. -/
theorem removeFromBlockingEndpoint_reach (st : SystemState) (tid : SeLe4n.ThreadId)
    (e : SeLe4n.ObjId) (hInv : st.objects.invExt) :
    epUnlinkReach st (removeFromBlockingEndpoint st tid e) := by
  unfold removeFromBlockingEndpoint
  split
  · next ep hE _ =>
    have hE' := (SystemState.getEndpoint?_eq_some_iff st e ep).mp hE
    dsimp only
    have hL := WaitRing.LinkRewrite.removeLinks st.objects ep.waitHeadCode tid.word
    have hInv1 := hL.1 hInv
    have hE1 : (WaitRing.removeLinks st.objects ep.waitHeadCode tid.word)[e]? =
        some (.endpoint ep) := by
      rw [hL.non_tcb fun x h => by rw [hE'] at h; cases h]; exact hE'
    refine ⟨SystemState.rewriteObject_preserves_objects_invExt _ _ _ _ hInv1, fun k => ?_⟩
    by_cases hk : e = k
    · subst hk
      rw [SystemState.rewriteObject_objects_self _ _ _ _ hInv1, hE']
      exact Or.inr (Or.inl ⟨ep, _, rfl, rfl⟩)
    · rw [SystemState.rewriteObject_objects_ne _ _ _ _ _ hk hInv1]
      rcases hL.2.2 k with h | ⟨t, t', h0, h1, r⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨t, t', h0, h1, r⟩)
  · exact epUnlinkReach.refl hInv

/-- **WS-WQ: the endpoint dequeue is an endpoint ring write** wherever its
endpoint is one, so every carriage stated for ring writes applies to it. -/
theorem removeFromBlockingEndpoint_ringWrite (st : SystemState) (tid : SeLe4n.ThreadId)
    (e : SeLe4n.ObjId) {ep : Endpoint} (hE : st.objects[e]? = some (.endpoint ep)) :
    EndpointRingWrite st (removeFromBlockingEndpoint st tid e) e := by
  have hEg : st.getEndpoint? e = some ep := (SystemState.getEndpoint?_eq_some_iff st e ep).mpr hE
  unfold removeFromBlockingEndpoint
  rw [SystemState.getEndpointWitnessed?_eq_some hEg]
  dsimp only
  have hL := WaitRing.LinkRewrite.removeLinks st.objects ep.waitHeadCode tid.word
  have hE1 : (WaitRing.removeLinks st.objects ep.waitHeadCode tid.word)[e]? =
      some (.endpoint ep) := by
    rw [hL.non_tcb fun x h => by rw [hE] at h; cases h]; exact hE
  refine ⟨rfl, ⟨ep, hE⟩, fun hInv => ?_, fun hInv => ?_⟩
  · have hInv1 := hL.1 hInv
    refine ⟨SystemState.rewriteObject_preserves_objects_invExt _ _ _ _ hInv1,
      ⟨_, SystemState.rewriteObject_objects_self _ _ _ _ hInv1⟩, fun k hk => ?_⟩
    rw [SystemState.rewriteObject_objects_ne _ _ _ _ _ (Ne.symm hk) hInv1]
    exact hL.2.2 k
  · have hInv1 := hL.1 hInv
    exact (((ntfnLinksRewritten.refl hInv).ofLinkRewrite hL).kindPreserving
      (Nat.le_of_eq hL.2.1.symm)).trans
      (SystemState.rewriteObject_kindPreservingWrite _ _ _ _ hInv1
        (fun _ h => by rw [hE1] at h; cases h; rfl)
        (fun _ h => by rw [hE1] at h; cases h; rfl)
        (fun _ h => by rw [hE1] at h; cases h; rfl)
        (fun _ h => by rw [hE1] at h; cases h; rfl)
        (fun _ h => by rw [hE1] at h; cases h; rfl))

/-- WS-WQ: the destroy path's dequeue has the endpoint dequeue's reach. -/
theorem removeFromEndpointWaitQueue_reach (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) :
    epUnlinkReach st (removeFromEndpointWaitQueue st tid) :=
  removeFromEndpointWaitQueue_elim (P := epUnlinkReach st) st tid (epUnlinkReach.refl hInv)
    fun e => removeFromBlockingEndpoint_reach st tid e hInv

/-- A TCB before the dequeue is a TCB after it, with at most its ring links
rewritten. -/
theorem epUnlinkReach.tcb_forward {st s : SystemState} (h : epUnlinkReach st s)
    {k : SeLe4n.ObjId} {t0 : TCB} (hPre : st.objects[k]? = some (.tcb t0)) :
    ∃ t', s.objects[k]? = some (.tcb t') ∧ tcbNtfnLinkRewrite t' t0 := by
  rcases h.2 k with e | ⟨_, _, he, _⟩ | ⟨t, t', ht, ht', hR⟩
  · exact ⟨t0, e.trans hPre, tcbNtfnLinkRewrite.refl t0⟩
  · rw [hPre] at he; cases he
  · rw [hPre] at ht; cases ht; exact ⟨t', ht', hR⟩

/-- And a TCB after the dequeue was one before it. -/
theorem epUnlinkReach.tcb_backward {st s : SystemState} (h : epUnlinkReach st s)
    {k : SeLe4n.ObjId} {t' : TCB} (hPost : s.objects[k]? = some (.tcb t')) :
    ∃ t0, st.objects[k]? = some (.tcb t0) ∧ tcbNtfnLinkRewrite t' t0 := by
  rcases h.2 k with e | ⟨_, _, _, he'⟩ | ⟨t, t'', ht, ht', hR⟩
  · exact ⟨t', e ▸ hPost, tcbNtfnLinkRewrite.refl t'⟩
  · rw [hPost] at he'; cases he'
  · rw [hPost] at ht'; cases ht'; exact ⟨t, ht, hR⟩

/-- A slot holding neither an endpoint nor a TCB is untouched. -/
theorem epUnlinkReach.other_slot {st s : SystemState} (h : epUnlinkReach st s)
    (k : SeLe4n.ObjId) (o : KernelObject) (hNotE : ∀ e, o ≠ .endpoint e)
    (hNotT : ∀ t, o ≠ .tcb t) : s.objects[k]? = some o ↔ st.objects[k]? = some o := by
  rcases h.2 k with e | ⟨e0, c, he, he'⟩ | ⟨t, t', ht, ht', _⟩
  · rw [e]
  · rw [he, he']
    exact ⟨fun x => absurd (Option.some.inj x).symm (hNotE _),
      fun x => absurd (Option.some.inj x).symm (hNotE _)⟩
  · rw [ht, ht']
    exact ⟨fun x => absurd (Option.some.inj x).symm (hNotT _),
      fun x => absurd (Option.some.inj x).symm (hNotT _)⟩

/-- A notification is untouched by the dequeue. -/
theorem epUnlinkReach.notification_eq {st s : SystemState} (h : epUnlinkReach st s)
    (k : SeLe4n.ObjId) (n : Notification) :
    s.objects[k]? = some (.notification n) ↔ st.objects[k]? = some (.notification n) :=
  h.other_slot k _ (fun _ e => by cases e) (fun _ e => by cases e)

/-- Every TCB field the ring links do not carry reads the same through
`getTcb?` after the dequeue. -/
theorem epUnlinkReach.tcbField_frame {α : Type} (f : TCB → α)
    (hf : ∀ (t : TCB) np nn lp ln,
      f { t with
        waitPrevWord := np, waitNextWord := nn, runLeadPrevWord := lp, runLeadNextWord := ln } = f t)
    {st s : SystemState} (h : epUnlinkReach st s) (x : SeLe4n.ThreadId) :
    (s.getTcb? x).map f = (st.getTcb? x).map f := by
  refine SystemState.map_tcbField_eq_of_refines f (fun t0 hT0 => ?_) (fun t' hT' => ?_)
  · obtain ⟨t', hL', hRw⟩ := h.tcb_forward ((SystemState.getTcb?_eq_some_iff st x t0).mp hT0)
    exact ⟨t', (SystemState.getTcb?_eq_some_iff _ x t').mpr hL', hRw.field f hf⟩
  · obtain ⟨t0, hL0, _⟩ := h.tcb_backward ((SystemState.getTcb?_eq_some_iff _ x t').mp hT')
    exact ⟨t0, (SystemState.getTcb?_eq_some_iff st x t0).mpr hL0⟩

/-- The dequeue keeps every slot's binding words. -/
theorem epUnlinkReach.objBindingWords {st s : SystemState} (h : epUnlinkReach st s)
    (x : SeLe4n.ObjId) : objBindingWords s.objects[x]? = objBindingWords st.objects[x]? := by
  rcases h.2 x with e | ⟨e0, c, he, he'⟩ | ⟨t, t', ht, ht', np, nn, lp, ln, rfl⟩
  · rw [e]
  · rw [he, he']; rfl
  · rw [ht, ht']; rfl

/-- The dequeue keeps `ipcInvariant`: it writes no notification. -/
theorem epUnlinkReach.ipcInvariant {st s : SystemState} (h : epUnlinkReach st s)
    (hIpc : ipcInvariant st) : ipcInvariant s :=
  fun oid ntfn hL => hIpc oid ntfn ((h.notification_eq oid ntfn).mp hL)

theorem removeFromBlockingEndpoint_preserves_objects_invExt (st : SystemState)
    (tid : SeLe4n.ThreadId) (e : SeLe4n.ObjId) (hInv : st.objects.invExt) :
    (removeFromBlockingEndpoint st tid e).objects.invExt :=
  (removeFromBlockingEndpoint_reach st tid e hInv).1

theorem removeFromEndpointWaitQueue_preserves_objects_invExt (st : SystemState)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    (removeFromEndpointWaitQueue st tid).objects.invExt :=
  (removeFromEndpointWaitQueue_reach st tid hInv).1

/-- WS-WQ WQ3.3: **the endpoint dequeue of a waiter leaves every queued
thread as it was**: the ring it leaves holds no thread on a run queue. -/
theorem removeFromBlockingEndpoint_queued_kept {st : SystemState} {tid : SeLe4n.ThreadId}
    {e : SeLe4n.ObjId} (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    {tcb : TCB} (hT : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hB : tcb.ipcState.ringWait? = some e)
    {k : SeLe4n.ObjId} {t0 : TCB} (hPre : st.objects[k]? = some (.tcb t0))
    (hQ : t0.runCoreCode < SeLe4n.Kernel.Concurrency.numCores) :
    (removeFromBlockingEndpoint st tid e).objects[k]? = st.objects[k]? := by
  unfold removeFromBlockingEndpoint
  split
  · next ep hE _ =>
    have hE' := (SystemState.getEndpoint?_eq_some_iff st e ep).mp hE
    dsimp only
    have hInv1 := (WaitRing.LinkRewrite.removeLinks st.objects ep.waitHeadCode tid.word).1 hInv
    have hk : e ≠ k := fun h => by subst h; rw [hE'] at hPre; cases hPre
    rw [SystemState.rewriteObject_objects_ne _ _ _ _ _ hk hInv1]
    obtain ⟨q, hq⟩ := hRings.holderRing hE' trivial
    exact hRings.removeLinks_get_queued hq (hq.mem_of_waits hT hB) hPre hQ
  · rfl

/-- …and so does the destroy path's dequeue, which dequeues only a thread
waiting on an endpoint. -/
theorem removeFromEndpointWaitQueue_queued_kept {st : SystemState} {tid : SeLe4n.ThreadId}
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    {k : SeLe4n.ObjId} {t0 : TCB} (hPre : st.objects[k]? = some (.tcb t0))
    (hQ : t0.runCoreCode < SeLe4n.Kernel.Concurrency.numCores) :
    (removeFromEndpointWaitQueue st tid).objects[k]? = st.objects[k]? := by
  unfold removeFromEndpointWaitQueue
  split
  · next tcb hG =>
    have hT := (SystemState.getTcb?_eq_some_iff st tid tcb).mp hG
    split
    · next e hS => exact removeFromBlockingEndpoint_queued_kept hInv hRings hT (by rw [hS]; rfl) hPre hQ
    · next e hS => exact removeFromBlockingEndpoint_queued_kept hInv hRings hT (by rw [hS]; rfl) hPre hQ
    · next e hS => exact removeFromBlockingEndpoint_queued_kept hInv hRings hT (by rw [hS]; rfl) hPre hQ
    · rfl
  · rfl

/-- A link rewrite that leaves every queued thread as it was keeps every
thread's placement. -/
theorem placement_of_queued_kept {a b : Option KernelObject} {t0 t' : TCB}
    (hPre : b = some (.tcb t0)) (h : a = some (.tcb t')) (hRw : tcbNtfnLinkRewrite t' t0)
    (hK : t0.runCoreCode < SeLe4n.Kernel.Concurrency.numCores → a = b) :
    t'.placement = t0.placement := by
  by_cases hQ : t0.runCoreCode < SeLe4n.Kernel.Concurrency.numCores
  · rw [hK hQ, hPre] at h; cases h; rfl
  · exact TCB.placement_of_linkRewrite hRw (by omega)

/-- WS-WQ WQ3.3: a ring dequeue that leaves every queued thread as it was frames
every thread's placement. -/
theorem placement_frame_of_queued_kept {st s : SystemState}
    (hF : ∀ (k : SeLe4n.ObjId) (t0 : TCB), st.objects[k]? = some (.tcb t0) →
      ∃ t', s.objects[k]? = some (.tcb t') ∧ tcbNtfnLinkRewrite t' t0)
    (hB : ∀ (k : SeLe4n.ObjId) (t' : TCB), s.objects[k]? = some (.tcb t') →
      ∃ t0, st.objects[k]? = some (.tcb t0))
    (hK : ∀ (k : SeLe4n.ObjId) (t0 : TCB), st.objects[k]? = some (.tcb t0) →
      t0.runCoreCode < SeLe4n.Kernel.Concurrency.numCores → s.objects[k]? = st.objects[k]?)
    (x : SeLe4n.ThreadId) :
    (s.getTcb? x).map TCB.placement = (st.getTcb? x).map TCB.placement := by
  refine SystemState.map_tcbField_eq_of_refines TCB.placement (fun t0 hT0 => ?_) (fun t' hT' => ?_)
  · have hP := (SystemState.getTcb?_eq_some_iff st x t0).mp hT0
    obtain ⟨t', hL', hRw⟩ := hF _ _ hP
    exact ⟨t', (SystemState.getTcb?_eq_some_iff _ x t').mpr hL',
      placement_of_queued_kept hP hL' hRw (hK _ _ hP)⟩
  · obtain ⟨t0, hL0⟩ := hB _ _ ((SystemState.getTcb?_eq_some_iff _ x t').mp hT')
    exact ⟨t0, (SystemState.getTcb?_eq_some_iff st x t0).mpr hL0⟩

/-- The endpoint dequeue of a waiter frames every thread's placement. -/
theorem removeFromBlockingEndpoint_placement_frame {st : SystemState} {tid : SeLe4n.ThreadId}
    {e : SeLe4n.ObjId} (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    {tcb : TCB} (hT : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hB : tcb.ipcState.ringWait? = some e) (x : SeLe4n.ThreadId) :
    ((removeFromBlockingEndpoint st tid e).getTcb? x).map TCB.placement
      = (st.getTcb? x).map TCB.placement :=
  have hR := removeFromBlockingEndpoint_reach st tid e hInv
  placement_frame_of_queued_kept (fun _ _ h => hR.tcb_forward h)
    (fun _ _ h => let ⟨t0, h0, _⟩ := hR.tcb_backward h; ⟨t0, h0⟩)
    (fun _ _ h hQ => removeFromBlockingEndpoint_queued_kept hInv hRings hT hB h hQ) x

/-- The destroy path's endpoint dequeue frames every thread's placement. -/
theorem removeFromEndpointWaitQueue_placement_frame {st : SystemState} {tid : SeLe4n.ThreadId}
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st) (x : SeLe4n.ThreadId) :
    ((removeFromEndpointWaitQueue st tid).getTcb? x).map TCB.placement
      = (st.getTcb? x).map TCB.placement :=
  have hR := removeFromEndpointWaitQueue_reach st tid hInv
  placement_frame_of_queued_kept (fun _ _ h => hR.tcb_forward h)
    (fun _ _ h => let ⟨t0, h0, _⟩ := hR.tcb_backward h; ⟨t0, h0⟩)
    (fun _ _ h hQ => removeFromEndpointWaitQueue_queued_kept hInv hRings h hQ) x

theorem removeFromBlockingEndpoint_tcb_lookup
    (st : SystemState) (tid : SeLe4n.ThreadId) (e : SeLe4n.ObjId) (k : SeLe4n.ObjId) (t0 : TCB)
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    {tcb : TCB} (hT : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hB : tcb.ipcState.ringWait? = some e)
    (hPre : st.objects[k]? = some (.tcb t0)) :
    (removeFromBlockingEndpoint st tid e).objects.invExt
    ∧ ∃ t' : TCB,
      (removeFromBlockingEndpoint st tid e).objects[k]? = some (.tcb t')
      ∧ t'.placement = t0.placement := by
  have hR := removeFromBlockingEndpoint_reach st tid e hInv
  obtain ⟨t', h, hRw⟩ := hR.tcb_forward hPre
  exact ⟨hR.1, t', h, placement_of_queued_kept hPre h hRw
    (removeFromBlockingEndpoint_queued_kept hInv hRings hT hB hPre)⟩

theorem removeFromEndpointWaitQueue_tcb_lookup
    (st : SystemState) (tid : SeLe4n.ThreadId) (k : SeLe4n.ObjId) (t0 : TCB)
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hPre : st.objects[k]? = some (.tcb t0)) :
    (removeFromEndpointWaitQueue st tid).objects.invExt
    ∧ ∃ t' : TCB,
      (removeFromEndpointWaitQueue st tid).objects[k]? = some (.tcb t')
      ∧ t'.placement = t0.placement := by
  have hR := removeFromEndpointWaitQueue_reach st tid hInv
  obtain ⟨t', h, hRw⟩ := hR.tcb_forward hPre
  exact ⟨hR.1, t', h, placement_of_queued_kept hPre h hRw
    (removeFromEndpointWaitQueue_queued_kept hInv hRings hPre)⟩

theorem removeFromBlockingEndpoint_no_tcb
    (st : SystemState) (tid : SeLe4n.ThreadId) (e : SeLe4n.ObjId)
    (hInv : st.objects.invExt)
    (hNo : ∀ t : TCB, st.objects[tid.toObjId]? ≠ some (.tcb t)) :
    (removeFromBlockingEndpoint st tid e).objects.invExt
    ∧ ∀ t : TCB,
      (removeFromBlockingEndpoint st tid e).objects[tid.toObjId]? ≠ some (.tcb t) := by
  have hR := removeFromBlockingEndpoint_reach st tid e hInv
  refine ⟨hR.1, fun t h => ?_⟩
  obtain ⟨t0, h0, _⟩ := hR.tcb_backward h
  exact hNo t0 h0

theorem removeFromEndpointWaitQueue_no_tcb
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt)
    (hNo : ∀ t : TCB, st.objects[tid.toObjId]? ≠ some (.tcb t)) :
    (removeFromEndpointWaitQueue st tid).objects.invExt
    ∧ ∀ t : TCB,
      (removeFromEndpointWaitQueue st tid).objects[tid.toObjId]? ≠ some (.tcb t) := by
  have hR := removeFromEndpointWaitQueue_reach st tid hInv
  refine ⟨hR.1, fun t h => ?_⟩
  obtain ⟨t0, h0, _⟩ := hR.tcb_backward h
  exact hNo t0 h0

theorem removeFromBlockingEndpoint_preserves_ipcInvariant
    (st : SystemState) (tid : SeLe4n.ThreadId) (e : SeLe4n.ObjId)
    (hInv : st.objects.invExt) (hIpc : ipcInvariant st) :
    ipcInvariant (removeFromBlockingEndpoint st tid e) :=
  (removeFromBlockingEndpoint_reach st tid e hInv).ipcInvariant hIpc

theorem removeFromEndpointWaitQueue_preserves_ipcInvariant
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) (hIpc : ipcInvariant st) :
    ipcInvariant (removeFromEndpointWaitQueue st tid) :=
  (removeFromEndpointWaitQueue_reach st tid hInv).ipcInvariant hIpc

/-- WS-SM SM7.B: the composed TCB reference scrub only modifies scheduler
and `objects` — the TLB-shootdown state is framed. -/
theorem cleanupTcbReferences_tlbShootdown_eq
    (st : SystemState) (tid : SeLe4n.ThreadId) :
    (cleanupTcbReferences st tid).tlbShootdown = st.tlbShootdown := by
  unfold cleanupTcbReferences
  rw [removeFromNotificationWaitQueue_tlbShootdown_eq,
      removeFromEndpointWaitQueue_tlbShootdown_eq]
  -- Via the sweep's own frame.  Reducing through `removeRunnableFromAllCores`
  -- here would have to whnf the per-core guard at every core.
  exact removeRunnableFromAllCores_tlbShootdown st tid

-- ============================================================================
-- WS-SM SM6.E: cleanup primitives preserve `objects.invExt`
-- ============================================================================
-- The per-step object-store invariant, needed by the SM6.E
-- cancellation invariant surface (`cancelIpcBlocking_preserves_objects_invExt`
-- composes these with `restoreToReady_invExt`).  Every mutation below is an
-- `objects.insert`, so each step is `ObjectStore.invExt_insert` and the
-- store-wide sweeps compose via `ObjectStore.fold_preserves`.

-- ============================================================================
-- WS-ZA ZA6.33: the targeted dequeue (`removeFromBlockingEndpoint`, seL4's
-- `tcbEPDequeue`) — the splice, then at most one endpoint rewrite
-- ============================================================================

/-- WS-ZA ZA4.4, WS-WQ: the unlink's notification rewrite is well formed — the
first waiter can only become none from a `.waiting` state it then corrects to
`.idle`, and an `.idle` or `.active` notification has no first waiter to
replace (`WaitRing.removeHead` keeps an empty ring's word `0`). -/
theorem notificationQueueWellFormed_unlink (notif : Notification) (hc : UInt64)
    (hHead : notif.waitHeadCode = 0 → hc = 0) (hWF : notificationQueueWellFormed notif) :
    notificationQueueWellFormed
      { notif with
          waitHeadCode := hc
          state := if notif.state = .waiting ∧ hc = 0 then .idle else notif.state } := by
  have hW : notif.waitHead = none ↔ notif.waitHeadCode = 0 := by
    rw [← Notification.ofLinkCode_waitHeadCode]
    unfold SeLe4n.ThreadId.ofLinkCode; split <;> simp_all
  unfold notificationQueueWellFormed at hWF ⊢
  have hPB : ({ notif with waitHeadCode := hc, state := if notif.state = .waiting ∧ hc = 0 then .idle else notif.state } : Notification).pendingBadge = notif.pendingBadge := rfl
  have hWH : ({ notif with waitHeadCode := hc, state := if notif.state = .waiting ∧ hc = 0 then .idle else notif.state } : Notification).waitHead = SeLe4n.ThreadId.ofLinkCode hc := rfl
  rw [hPB, hWH]
  cases hState : notif.state with
  | idle =>
    simp only [hState] at hWF
    simp [hHead (hW.mp hWF.1), hWF.2]
  | waiting =>
    simp only [hState] at hWF
    by_cases h0 : hc = 0
    · simp [h0, hWF.2]
    · simp [h0, hWF.2, SeLe4n.ThreadId.ofLinkCode]
  | active =>
    simp only [hState] at hWF
    simp [hHead (hW.mp hWF.1), hWF.2]

/-- WS-ZA ZA4.4: what the notification unlink may do to one slot of the object
table — nothing, a notification rewritten with its pending badge and bound thread
kept, or a TCB whose intrusive links alone are rewritten (the unlinked waiter's
neighbours). -/
def ntfnUnlinkSlotRel (o o' : Option KernelObject) : Prop :=
  o' = o ∨
  (∃ n n', o = some (.notification n) ∧ o' = some (.notification n') ∧
    n'.pendingBadge = n.pendingBadge ∧ n'.boundTCB = n.boundTCB ∧
    (notificationQueueWellFormed n → notificationQueueWellFormed n') ∧
    n'.schedContextCode = n.schedContextCode) ∨
  (∃ t t', o = some (.tcb t) ∧ o' = some (.tcb t') ∧ tcbNtfnLinkRewrite t' t)

theorem ntfnUnlinkSlotRel.trans {a b c : Option KernelObject}
    (h1 : ntfnUnlinkSlotRel a b) (h2 : ntfnUnlinkSlotRel b c) : ntfnUnlinkSlotRel a c := by
  rcases h1 with rfl | ⟨n, n', rfl, rfl, hB, hT, hW, hS⟩ | ⟨t, t', rfl, rfl, hR⟩
  · exact h2
  · rcases h2 with rfl | ⟨m, m', hm, rfl, hB2, hT2, hW2, hS2⟩ | ⟨u, u', hu, _, _⟩
    · exact Or.inr (Or.inl ⟨n, n', rfl, rfl, hB, hT, hW, hS⟩)
    · cases hm
      exact Or.inr (Or.inl ⟨n, m', rfl, rfl, hB2.trans hB, hT2.trans hT, hW2 ∘ hW,
        hS2.trans hS⟩)
    · cases hu
  · rcases h2 with rfl | ⟨m, m', hm, _, _, _, _⟩ | ⟨u, u', hu, rfl, hR2⟩
    · exact Or.inr (Or.inr ⟨t, t', rfl, rfl, hR⟩)
    · cases hm
    · cases hu; exact Or.inr (Or.inr ⟨t, u', rfl, rfl, hR2.trans hR⟩)

/-- The unlink's reach from `st`: the table stays well formed and every slot is
related to its pre-state reading. -/
def ntfnUnlinkReach (st s : SystemState) : Prop :=
  s.objects.invExt ∧ ∀ k : SeLe4n.ObjId, ntfnUnlinkSlotRel (st.objects[k]?) (s.objects[k]?)

theorem ntfnUnlinkReach_rewriteNotification {st : SystemState} (hInv : st.objects.invExt)
    (oid : SeLe4n.ObjId) (n n' : Notification)
    (hN : st.objects[oid]? = some (.notification n))
    (hB : n'.pendingBadge = n.pendingBadge) (hT : n'.boundTCB = n.boundTCB)
    (hW : notificationQueueWellFormed n → notificationQueueWellFormed n')
    (hS : n'.schedContextCode = n.schedContextCode)
    (hAdm : st.rewriteAdmissible oid (.notification n')) :
    ntfnUnlinkReach st (st.rewriteObject oid (.notification n') hAdm) := by
  refine ⟨SystemState.rewriteObject_preserves_objects_invExt _ _ _ _ hInv, fun k => ?_⟩
  by_cases hk : oid = k
  · subst hk
    rw [SystemState.rewriteObject_objects_self _ _ _ _ hInv, hN]
    exact Or.inr (Or.inl ⟨n, n', rfl, rfl, hB, hT, hW, hS⟩)
  · rw [SystemState.rewriteObject_objects_ne _ _ _ _ _ hk hInv]
    exact Or.inl rfl

/-- The unlink's reach composes. -/
theorem ntfnUnlinkReach.trans {st s s' : SystemState} (h1 : ntfnUnlinkReach st s)
    (h2 : ntfnUnlinkReach s s') : ntfnUnlinkReach st s' :=
  ⟨h2.1, fun k => (h1.2 k).trans (h2.2 k)⟩

/-- WS-WQ: the ring writes rewrite intrusive links only. -/
theorem ntfnUnlinkReach_ofLinkRewrite {st : SystemState} {o : ObjectStore}
    (hInv : st.objects.invExt) (hL : WaitRing.LinkRewrite st.objects o) :
    ntfnUnlinkReach st { st with objects := o } :=
  ⟨hL.1 hInv, fun k => by
    rcases hL.2.2 k with e | ⟨t, t', h0, h1, r⟩
    · exact Or.inl e
    · exact Or.inr (Or.inr ⟨t, t', h0, h1, r⟩)⟩

/-- **WS-ZA ZA4.4, WS-WQ: the notification unlink in one statement.**  It
rewrites ring links (`WaitRing.removeLinks`) and the waiter's notification (its
first waiter and the state derived from it); every other slot is untouched. -/
theorem removeFromNotificationWaitQueue_reach (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) :
    ntfnUnlinkReach st (removeFromNotificationWaitQueue st tid) := by
  have hRefl : ntfnUnlinkReach st st := ⟨hInv, fun _ => Or.inl rfl⟩
  unfold removeFromNotificationWaitQueue
  split
  · split
    · next oid _ =>
      split
      · next notif hN _ =>
        have hN' := (SystemState.getNotification?_eq_some_iff st oid notif).mp hN
        dsimp only
        have hL := WaitRing.LinkRewrite.removeLinks st.objects notif.waitHeadCode tid.word
        have h1 := ntfnUnlinkReach_ofLinkRewrite hInv hL
        have hN1 : (WaitRing.removeLinks st.objects notif.waitHeadCode tid.word)[oid]? =
            some (.notification notif) := by
          rw [hL.non_tcb fun x e => by rw [hN'] at e; cases e]; exact hN'
        have hW := notificationQueueWellFormed_unlink notif
          (WaitRing.removeHead st.objects notif.waitHeadCode tid.word)
          (fun h0 => by unfold WaitRing.removeHead; simp [h0])
        refine h1.trans (ntfnUnlinkReach_rewriteNotification h1.1 oid notif _ hN1
          ?_ ?_ hW ?_ _) <;> rfl
      · exact hRefl
    · exact hRefl
  · exact hRefl

/-- **One slot of the notification unlink keeps its binding words** (WS-SX
SX15.1): the sibling of `ntfnUnlinkSlotRel`; a notification keeps its context
word, and a thread is rewritten in its notification links alone. -/
theorem ntfnUnlinkSlotRel.objBindingWords {o o' : Option KernelObject}
    (h : ntfnUnlinkSlotRel o o') : objBindingWords o' = objBindingWords o := by
  rcases h with rfl | ⟨n, n', rfl, rfl, -, -, -, hS⟩ | ⟨t, t', rfl, rfl, np, nn, lp, ln, rfl⟩
  · rfl
  · show (0, 0, 0, n'.schedContextCode) = (0, 0, 0, n.schedContextCode); rw [hS]
  · rfl

/-- **The notification unlink's reach keeps every slot's binding words.** -/
theorem ntfnUnlinkReach.objBindingWords {st s : SystemState} (h : ntfnUnlinkReach st s)
    (x : SeLe4n.ObjId) : objBindingWords s.objects[x]? = objBindingWords st.objects[x]? :=
  (h.2 x).objBindingWords

/-- **The notification-queue removal keeps every slot's binding words** (WS-SX
SX15.1). -/
theorem removeFromNotificationWaitQueue_objBindingWords (st : SystemState)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) (x : SeLe4n.ObjId) :
    objBindingWords (removeFromNotificationWaitQueue st tid).objects[x]? =
      objBindingWords st.objects[x]? :=
  (removeFromNotificationWaitQueue_reach st tid hInv).objBindingWords x

/-- WS-SM SM6.E: `removeFromNotificationWaitQueue` preserves
`objects.invExt` — every write of the unlink is an in-place rewrite
(`removeFromNotificationWaitQueue_reach`). -/
theorem removeFromNotificationWaitQueue_preserves_objects_invExt
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) :
    (removeFromNotificationWaitQueue st tid).objects.invExt :=
  (removeFromNotificationWaitQueue_reach st tid hInv).1

/-! ### WS-WQ: one ring holder's word and ring links rewritten

A priority change re-sorts a waiter on whichever ring it waits on, a
notification's or an endpoint's (seL4-MCS's `reorderNTFN` / `reorderEP`), so
its reach is stated over both kinds of ring holder at once. -/

/-- What a ring write may do to one slot of the object table: nothing, a
notification rewritten with its pending badge, bound thread and context kept
and its well-formedness carried, an endpoint whose word alone is rewritten, or
a TCB whose ring links alone are rewritten. -/
def ringRewriteSlotRel (o o' : Option KernelObject) : Prop :=
  o' = o ∨
  (∃ n n', o = some (.notification n) ∧ o' = some (.notification n') ∧
    n'.pendingBadge = n.pendingBadge ∧ n'.boundTCB = n.boundTCB ∧
    (notificationQueueWellFormed n → notificationQueueWellFormed n') ∧
    n'.schedContextCode = n.schedContextCode) ∨
  (∃ e c, o = some (.endpoint e) ∧ o' = some (.endpoint { e with waitHeadCode := c })) ∨
  (∃ t t', o = some (.tcb t) ∧ o' = some (.tcb t') ∧ tcbNtfnLinkRewrite t' t)

theorem ringRewriteSlotRel.trans {a b c : Option KernelObject}
    (h1 : ringRewriteSlotRel a b) (h2 : ringRewriteSlotRel b c) : ringRewriteSlotRel a c := by
  rcases h1 with rfl | ⟨n, n', rfl, rfl, hB, hT, hW, hS⟩ | ⟨e, w, rfl, rfl⟩ | ⟨t, t', rfl, rfl, hR⟩
  · exact h2
  · rcases h2 with rfl | ⟨m, m', hm, rfl, hB2, hT2, hW2, hS2⟩ | ⟨_, _, hu, _⟩ | ⟨_, _, hu, _, _⟩
    · exact Or.inr (Or.inl ⟨n, n', rfl, rfl, hB, hT, hW, hS⟩)
    · cases hm
      exact Or.inr (Or.inl ⟨n, m', rfl, rfl, hB2.trans hB, hT2.trans hT, hW2 ∘ hW,
        hS2.trans hS⟩)
    · cases hu
    · cases hu
  · rcases h2 with rfl | ⟨_, _, hu, _⟩ | ⟨m, w', hm, rfl⟩ | ⟨_, _, hu, _, _⟩
    · exact Or.inr (Or.inr (Or.inl ⟨e, w, rfl, rfl⟩))
    · cases hu
    · cases hm; exact Or.inr (Or.inr (Or.inl ⟨e, w', rfl, rfl⟩))
    · cases hu
  · rcases h2 with rfl | ⟨_, _, hu, _⟩ | ⟨_, _, hu, _⟩ | ⟨u, u', hu, rfl, hR2⟩
    · exact Or.inr (Or.inr (Or.inr ⟨t, t', rfl, rfl, hR⟩))
    · cases hu
    · cases hu
    · cases hu; exact Or.inr (Or.inr (Or.inr ⟨t, u', rfl, rfl, hR2.trans hR⟩))

/-- A ring write's reach from `st`: the table stays well formed and every slot
is related to its pre-state reading. -/
def ringRewriteReach (st s : SystemState) : Prop :=
  s.objects.invExt ∧ ∀ k : SeLe4n.ObjId, ringRewriteSlotRel (st.objects[k]?) (s.objects[k]?)

theorem ringRewriteReach.refl {st : SystemState} (hInv : st.objects.invExt) :
    ringRewriteReach st st :=
  ⟨hInv, fun _ => Or.inl rfl⟩

theorem ringRewriteReach.trans {st s s' : SystemState} (h1 : ringRewriteReach st s)
    (h2 : ringRewriteReach s s') : ringRewriteReach st s' :=
  ⟨h2.1, fun k => (h1.2 k).trans (h2.2 k)⟩

/-- A notification unlink is a ring write. -/
theorem ntfnUnlinkReach.toRing {st s : SystemState} (h : ntfnUnlinkReach st s) :
    ringRewriteReach st s :=
  ⟨h.1, fun k => by
    rcases h.2 k with e | hn | ht
    · exact Or.inl e
    · exact Or.inr (Or.inl hn)
    · exact Or.inr (Or.inr (Or.inr ht))⟩

/-- An endpoint unlink is a ring write. -/
theorem epUnlinkReach.toRing {st s : SystemState} (h : epUnlinkReach st s) :
    ringRewriteReach st s :=
  ⟨h.1, fun k => by
    rcases h.2 k with e | he | ht
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inl he))
    · exact Or.inr (Or.inr (Or.inr ht))⟩

/-- One slot of a ring write keeps its binding words. -/
theorem ringRewriteSlotRel.objBindingWords {o o' : Option KernelObject}
    (h : ringRewriteSlotRel o o') : objBindingWords o' = objBindingWords o := by
  rcases h with rfl | ⟨n, n', rfl, rfl, -, -, -, hS⟩ | ⟨e, c, rfl, rfl⟩ |
    ⟨t, t', rfl, rfl, np, nn, lp, ln, rfl⟩
  · rfl
  · show (0, 0, 0, n'.schedContextCode) = (0, 0, 0, n.schedContextCode); rw [hS]
  · rfl
  · rfl

/-- A ring write's reach keeps every slot's binding words. -/
theorem ringRewriteReach.objBindingWords {st s : SystemState} (h : ringRewriteReach st s)
    (x : SeLe4n.ObjId) : objBindingWords s.objects[x]? = objBindingWords st.objects[x]? :=
  (h.2 x).objBindingWords

/-- WS-ZA ZA4.4, WS-WQ: the unlink writes the notification the victim waits
on, the victim itself (its wait links cleared), its two ring neighbours and its
two run-leader neighbours, and no other slot. -/
theorem removeFromNotificationWaitQueue_objects_off (st : SystemState)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) (tcb : TCB)
    (hT : st.getTcb? tid = some tcb) (k : SeLe4n.ObjId)
    (hOff : ∀ oid, tcb.ipcState = .blockedOnNotification oid → oid ≠ k)
    (hV : tid.toObjId ≠ k)
    (hLinks : ∀ w ∈ [tcb.waitPrevCode, tcb.waitNextCode, tcb.runLeadPrevCode,
      tcb.runLeadNextCode], (⟨w⟩ : SeLe4n.ObjId) ≠ k) :
    (removeFromNotificationWaitQueue st tid).objects[k]? = st.objects[k]? := by
  have hObj := (SystemState.getTcb?_eq_some_iff st tid tcb).mp hT
  have hw : ∀ f : TCB → UInt64, WaitRing.tcbWordAt st.objects f tid.word = f tcb := by
    intro f; unfold WaitRing.tcbWordAt; rw [show WaitRing.keyOf tid.word = tid.toObjId from rfl, hObj]
  have hne : ∀ w, (⟨w⟩ : SeLe4n.ObjId) ≠ k → k.word ≠ w :=
    fun w h e => h (by cases k; cases e; rfl)
  unfold removeFromNotificationWaitQueue
  simp only [hT]
  cases hS : tcb.ipcState with
  | blockedOnNotification oid =>
    dsimp only
    split
    · rw [SystemState.rewriteObject_objects_ne _ oid k _ _ (hOff oid hS)
        ((WaitRing.LinkRewrite.removeLinks _ _ _).1 hInv)]
      show (WaitRing.removeLinks st.objects _ tid.word)[WaitRing.keyOf k.word]? =
        st.objects[WaitRing.keyOf k.word]?
      refine WaitRing.removeLinks_get_off
        (fun e => hV (by cases k; cases e; rfl)) ?_ ?_ ?_ ?_ <;> rw [hw]
      · exact hne _ (hLinks _ (by simp))
      · exact hne _ (hLinks _ (by simp))
      · exact hne _ (hLinks _ (by simp))
      · exact hne _ (hLinks _ (by simp))
    · rfl
  | _ => rfl

/-- WS-WQ: the endpoint unlink writes the endpoint, the leaving thread (its
wait links cleared), its two ring neighbours and its two run-leader
neighbours, and no other slot. -/
theorem removeFromBlockingEndpoint_objects_off (st : SystemState)
    (tid : SeLe4n.ThreadId) (e : SeLe4n.ObjId) (hInv : st.objects.invExt) (tcb : TCB)
    (hT : st.getTcb? tid = some tcb) (k : SeLe4n.ObjId)
    (hE : e ≠ k) (hV : tid.toObjId ≠ k)
    (hLinks : ∀ w ∈ [tcb.waitPrevCode, tcb.waitNextCode, tcb.runLeadPrevCode,
      tcb.runLeadNextCode], (⟨w⟩ : SeLe4n.ObjId) ≠ k) :
    (removeFromBlockingEndpoint st tid e).objects[k]? = st.objects[k]? := by
  have hObj := (SystemState.getTcb?_eq_some_iff st tid tcb).mp hT
  have hw : ∀ f : TCB → UInt64, WaitRing.tcbWordAt st.objects f tid.word = f tcb := by
    intro f; unfold WaitRing.tcbWordAt; rw [show WaitRing.keyOf tid.word = tid.toObjId from rfl, hObj]
  have hne : ∀ w, (⟨w⟩ : SeLe4n.ObjId) ≠ k → k.word ≠ w :=
    fun w h e => h (by cases k; cases e; rfl)
  unfold removeFromBlockingEndpoint
  split
  · dsimp only
    rw [SystemState.rewriteObject_objects_ne _ e k _ _ hE
      ((WaitRing.LinkRewrite.removeLinks _ _ _).1 hInv)]
    show (WaitRing.removeLinks st.objects _ tid.word)[WaitRing.keyOf k.word]? =
      st.objects[WaitRing.keyOf k.word]?
    refine WaitRing.removeLinks_get_off
      (fun e => hV (by cases k; cases e; rfl)) ?_ ?_ ?_ ?_ <;> rw [hw]
    · exact hne _ (hLinks _ (by simp))
    · exact hne _ (hLinks _ (by simp))
    · exact hne _ (hLinks _ (by simp))
    · exact hne _ (hLinks _ (by simp))
  · rfl

-- ============================================================================
-- WS-SM SM6.E: per-key lookup characterisation of the cleanup sweeps
-- ============================================================================
-- The frame facts the cross-core cancellation composite needs closed-form:
-- a key holding a TCB before the sweep holds a TCB with the **same
-- `cpuAffinity`** afterwards (the sweeps rewrite endpoints/notifications and
-- patch queue-link fields only), and a key holding no TCB never acquires
-- one.  Built on the SM6.E fold keystone
-- (`ObjectStore.fold_preserves_of_lookup`): the fold step learns the visited
-- key's stored value, so an endpoint-valued visit can never alias a
-- TCB-holding key.

/-- WS-SM SM6.E: re-inserting a rewrite `q` of the TCB `p` read at key `nid`
preserves TCB-kind at every key that held a TCB before the insert, and carries
whatever relation `q` bears to `p` — the single-step frame instantiated by both
`spliceOutMidQueueNode` link patches and by every conditional TCB rewrite in
the suspend teardown (`restoreToReady`, `consumeReplyLink`).

**`v0.35.183` (register row 63): the relation is a PARAMETER.**  It was fixed at
`cpuAffinity` agreement, which is one consequence of what the callers actually
know: the splice's patches are *link rewrites* (`tcbQueueLinkRewrite`), which fix
every non-link field at once, while the suspend teardown's rewrites clear IPC
fields and genuinely agree on the affinity alone.  Two different relations, one
question — so the relation is the argument, and `motive` need only be reflexive,
because at every key the insert does not touch the pre-state value is returned
unchanged. -/
theorem insert_tcb_rewrite_lookup {motive : TCB → TCB → Prop}
    (objs : ObjectStore)
    (nid k : SeLe4n.ObjId) (p q t0 : TCB)
    (hRefl : ∀ t : TCB, motive t t)
    (hInv : objs.invExt)
    (hRead : objs[nid]? = some (.tcb p))
    (hRel : motive q p)
    (hPre : objs[k]? = some (.tcb t0)) :
    ∃ t' : TCB, (objs.insert nid (.tcb q))[k]? = some (.tcb t')
      ∧ motive t' t0 := by
  by_cases hK : nid = k
  · -- The patched neighbour *is* `k`: the read value is `t0` (lookup
    -- determinism), and the rewrite bears `motive` to it by hypothesis.
    subst hK
    have hpt : p = t0 := by
      rw [hPre] at hRead
      injection hRead with h
      injection h with h
      exact h.symm
    subst hpt
    exact ⟨q, ObjectStore.getElem?_insert_self _ _ _ hInv, hRel⟩
  · refine ⟨t0, ?_, hRefl t0⟩
    show (objs.insert nid (.tcb q))[k]? = some (.tcb t0)
    rw [ObjectStore.getElem?_insert_ne _ _ (Ne.symm hK) hInv]
    exact hPre

/-- WS-ZA ZA4.4: a TCB before the unlink is a TCB after it, with at most its
intrusive links rewritten. -/
theorem removeFromNotificationWaitQueue_tcb_forward
    (st : SystemState) (tid : SeLe4n.ThreadId) (k : SeLe4n.ObjId) (t0 : TCB)
    (hInv : st.objects.invExt)
    (hPre : st.objects[k]? = some (.tcb t0)) :
    ∃ t' : TCB, (removeFromNotificationWaitQueue st tid).objects[k]? = some (.tcb t')
      ∧ tcbNtfnLinkRewrite t' t0 := by
  rcases (removeFromNotificationWaitQueue_reach st tid hInv).2 k with
    h | ⟨n, _, hn, _, _, _, _⟩ | ⟨t, t', ht, ht', hR⟩
  · exact ⟨t0, h.trans hPre, tcbNtfnLinkRewrite.refl t0⟩
  · rw [hPre] at hn; cases hn
  · rw [hPre] at ht; cases ht; exact ⟨t', ht', hR⟩

/-- WS-ZA ZA4.4: and a TCB after the unlink was one before it. -/
theorem removeFromNotificationWaitQueue_tcb_backward
    (st : SystemState) (tid : SeLe4n.ThreadId) (k : SeLe4n.ObjId) (t' : TCB)
    (hInv : st.objects.invExt)
    (hPost : (removeFromNotificationWaitQueue st tid).objects[k]? = some (.tcb t')) :
    ∃ t0 : TCB, st.objects[k]? = some (.tcb t0) ∧ tcbNtfnLinkRewrite t' t0 := by
  rcases (removeFromNotificationWaitQueue_reach st tid hInv).2 k with
    h | ⟨n, n', _, hn', _, _, _⟩ | ⟨t, t2, ht, ht', hR⟩
  · exact ⟨t', h ▸ hPost, tcbNtfnLinkRewrite.refl t'⟩
  · rw [hPost] at hn'; cases hn'
  · rw [hPost] at ht'; cases ht'; exact ⟨t, ht, hR⟩

/-- WS-ZA ZA4.4: a slot holding neither a notification nor a TCB is untouched. -/
theorem removeFromNotificationWaitQueue_other_slot
    (st : SystemState) (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt)
    (k : SeLe4n.ObjId) (o : KernelObject) (hNotN : ∀ n, o ≠ .notification n)
    (hNotT : ∀ t, o ≠ .tcb t) :
    (removeFromNotificationWaitQueue st tid).objects[k]? = some o ↔
      st.objects[k]? = some o := by
  rcases (removeFromNotificationWaitQueue_reach st tid hInv).2 k with
    h | ⟨n, n', hn, hn', _, _, _⟩ | ⟨t, t2, ht, ht', _⟩
  · rw [h]
  · rw [hn, hn']
    exact ⟨fun h => absurd (Option.some.inj h).symm (hNotN n'),
      fun h => absurd (Option.some.inj h).symm (hNotN n)⟩
  · rw [ht, ht']
    exact ⟨fun h => absurd (Option.some.inj h).symm (hNotT t2),
      fun h => absurd (Option.some.inj h).symm (hNotT t)⟩

/-- WS-ZA ZA4.4: every TCB field the intrusive links do not carry reads the same
through `getTcb?` after the unlink. -/
theorem removeFromNotificationWaitQueue_tcbField_frame {α : Type} (f : TCB → α)
    (hf : ∀ (t : TCB) np nn lp ln,
      f { t with
        waitPrevWord := np, waitNextWord := nn, runLeadPrevWord := lp, runLeadNextWord := ln } = f t)
    (st : SystemState) (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt)
    (x : SeLe4n.ThreadId) :
    ((removeFromNotificationWaitQueue st tid).getTcb? x).map f = (st.getTcb? x).map f := by
  refine SystemState.map_tcbField_eq_of_refines f (fun t0 hT0 => ?_) (fun t' hT' => ?_)
  · obtain ⟨t', hL', hRw'⟩ := removeFromNotificationWaitQueue_tcb_forward st tid x.toObjId t0
      hInv ((SystemState.getTcb?_eq_some_iff st x t0).mp hT0)
    exact ⟨t', (SystemState.getTcb?_eq_some_iff _ x t').mpr hL', hRw'.field f hf⟩
  · obtain ⟨t0, hL0, _⟩ := removeFromNotificationWaitQueue_tcb_backward st tid x.toObjId t'
      hInv ((SystemState.getTcb?_eq_some_iff _ x t').mp hT')
    exact ⟨t0, (SystemState.getTcb?_eq_some_iff st x t0).mpr hL0⟩

/-- WS-WQ WQ3.3: the notification dequeue leaves every queued thread as it
was: it dequeues only a thread waiting on a notification, whose ring holds no
thread on a run queue. -/
theorem removeFromNotificationWaitQueue_queued_kept {st : SystemState} {tid : SeLe4n.ThreadId}
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    {k : SeLe4n.ObjId} {t0 : TCB} (hPre : st.objects[k]? = some (.tcb t0))
    (hQ : t0.runCoreCode < SeLe4n.Kernel.Concurrency.numCores) :
    (removeFromNotificationWaitQueue st tid).objects[k]? = st.objects[k]? := by
  unfold removeFromNotificationWaitQueue
  split
  · next tcb hG =>
    have hT := (SystemState.getTcb?_eq_some_iff st tid tcb).mp hG
    split
    · next oid hS =>
      split
      · next notif hN _ =>
        have hN' := (SystemState.getNotification?_eq_some_iff st oid notif).mp hN
        dsimp only
        have hInv1 := (WaitRing.LinkRewrite.removeLinks st.objects notif.waitHeadCode tid.word).1 hInv
        have hk : oid ≠ k := fun h => by subst h; rw [hN'] at hPre; cases hPre
        rw [SystemState.rewriteObject_objects_ne _ _ _ _ _ hk hInv1]
        obtain ⟨q, hq⟩ := hRings.holderRing hN' trivial
        exact hRings.removeLinks_get_queued hq (hq.mem_of_waits hT (by rw [hS]; rfl)) hPre hQ
      · rfl
    · rfl
  · rfl

/-- The notification dequeue frames every thread's placement. -/
theorem removeFromNotificationWaitQueue_placement_frame {st : SystemState}
    {tid : SeLe4n.ThreadId} (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (x : SeLe4n.ThreadId) :
    ((removeFromNotificationWaitQueue st tid).getTcb? x).map TCB.placement
      = (st.getTcb? x).map TCB.placement :=
  placement_frame_of_queued_kept
    (fun _ _ h => removeFromNotificationWaitQueue_tcb_forward st tid _ _ hInv h)
    (fun _ _ h => let ⟨t0, h0, _⟩ := removeFromNotificationWaitQueue_tcb_backward st tid _ _ hInv h
      ⟨t0, h0⟩)
    (fun _ _ h hQ => removeFromNotificationWaitQueue_queued_kept hInv hRings h hQ) x

/-- WS-SM SM6.E: the notification unlink preserves TCB-kind and `TCB.placement`
(home core and run-queue links) at every key (and `objects.invExt`). -/
theorem removeFromNotificationWaitQueue_tcb_lookup
    (st : SystemState) (tid : SeLe4n.ThreadId) (k : SeLe4n.ObjId) (t0 : TCB)
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hPre : st.objects[k]? = some (.tcb t0)) :
    (removeFromNotificationWaitQueue st tid).objects.invExt
    ∧ ∃ t' : TCB,
      (removeFromNotificationWaitQueue st tid).objects[k]? = some (.tcb t')
      ∧ t'.placement = t0.placement := by
  obtain ⟨t', h, hR⟩ := removeFromNotificationWaitQueue_tcb_forward st tid k t0 hInv hPre
  exact ⟨(removeFromNotificationWaitQueue_reach st tid hInv).1, t', h,
    placement_of_queued_kept hPre h hR (removeFromNotificationWaitQueue_queued_kept hInv hRings hPre)⟩

/-- WS-SM SM6.E: a thread id whose key holds no TCB resolves to `none` under
`lookupTcb` — both the reserved-id guard and the kind-mismatch arm return
`none`. -/
theorem lookupTcb_eq_none_of_no_tcb
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (hNo : ∀ t : TCB, st.objects[tid.toObjId]? ≠ some (.tcb t)) :
    lookupTcb st tid = none := by
  unfold lookupTcb SystemState.getTcb?
  split
  · rfl
  · split
    · rename_i t heq
      exact absurd heq (hNo t)
    · rfl

/-- WS-SM SM6.E: the notification unlink never materialises a TCB at a key
that held none — its TCB writes are in-place link rewrites. -/
theorem removeFromNotificationWaitQueue_no_tcb
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt)
    (hNo : ∀ t : TCB, st.objects[tid.toObjId]? ≠ some (.tcb t)) :
    (removeFromNotificationWaitQueue st tid).objects.invExt
    ∧ ∀ t : TCB,
      (removeFromNotificationWaitQueue st tid).objects[tid.toObjId]?
        ≠ some (.tcb t) := by
  refine ⟨(removeFromNotificationWaitQueue_reach st tid hInv).1, fun t h => ?_⟩
  obtain ⟨t0, h0, _⟩ := removeFromNotificationWaitQueue_tcb_backward st tid _ t hInv h
  exact hNo t0 h0

-- ============================================================================
-- WS-SM SM6.E: cleanup primitives preserve `ipcInvariant`
-- ============================================================================
-- The notification well-formedness invariant (`ipcInvariant`) across the
-- cancellation sweeps: the splice and the endpoint sweep write only
-- `.tcb`/`.endpoint` values (which can never be read back as a
-- notification), and the notification sweep's filter+state-correction
-- rewrite preserves the three-case well-formedness by construction.

/-- WS-SM SM6.E: a notification read through a non-notification insert was
already present in the base table — the table-level backward transport every
non-notification write in the cancellation path instantiates. -/
theorem notification_lookup_of_insert_no_notification
    (objs : ObjectStore)
    (nid : SeLe4n.ObjId) (v : KernelObject)
    (hInv : objs.invExt)
    (hV : ∀ n : Notification, v ≠ .notification n)
    (oid : SeLe4n.ObjId) (ntfn : Notification)
    (hL : (objs.insert nid v)[oid]? = some (.notification ntfn)) :
    objs[oid]? = some (.notification ntfn) := by
  by_cases hx : oid = nid
  · subst hx
    have hclash := (ObjectStore.getElem?_insert_self
      objs oid v hInv).symm.trans hL
    injection hclash with hclash
    exact absurd hclash (hV ntfn)
  · exact (ObjectStore.getElem?_insert_ne objs v hx hInv).symm.trans hL

/-- WS-SM SM6.E: inserting a non-notification value preserves `ipcInvariant`
— a notification read in the post-store either hits the inserted key (kind
clash, vacuous) or was already present. -/
theorem ipcInvariant_insert_no_notification
    (st : SystemState) (nid : SeLe4n.ObjId) (v : KernelObject)
    (hInv : st.objects.invExt)
    (hV : ∀ n : Notification, v ≠ .notification n)
    (hIpc : ipcInvariant st) :
    ipcInvariant { st with objects := st.objects.insert nid v } := by
  intro oid ntfn hL
  exact hIpc oid ntfn
    (notification_lookup_of_insert_no_notification st.objects nid v hInv hV oid ntfn hL)

/-- WS-SM SM6.E: `.tcb`-insert instance of
`ipcInvariant_insert_no_notification` (ctor-headed for robust inference). -/
theorem ipcInvariant_insert_tcb
    (st : SystemState) (nid : SeLe4n.ObjId) (t : TCB)
    (hInv : st.objects.invExt) (hIpc : ipcInvariant st) :
    ipcInvariant { st with objects := st.objects.insert nid (.tcb t) } :=
  ipcInvariant_insert_no_notification st nid (.tcb t) hInv
    (fun _ h => KernelObject.noConfusion h) hIpc

/-- WS-SM SM6.E: the notification unlink preserves `ipcInvariant` — its one
notification rewrite is well formed from the source's
(`notificationQueueWellFormed_unlink`), and its TCB writes touch no
notification. -/
theorem removeFromNotificationWaitQueue_preserves_ipcInvariant
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) (hIpc : ipcInvariant st) :
    ipcInvariant (removeFromNotificationWaitQueue st tid) := by
  intro oid ntfn hL
  rcases (removeFromNotificationWaitQueue_reach st tid hInv).2 oid with
    h | ⟨n, n', hn, hn', _, _, hW, -⟩ | ⟨t, t', _, ht', _⟩
  · exact hIpc oid ntfn (h ▸ hL)
  · rw [hL] at hn'; cases hn'; exact hW (hIpc oid n hn)
  · rw [hL] at ht'; cases ht'

-- ============================================================================
-- `v0.35.164`: the per-core donation-cancellation arms' frames
-- ============================================================================
--
-- The four WS-SM SM6.E.3 frames below moved here from
-- `IPC/CrossCore/Cancellation.lean` with the definitions they are about (see the
-- section note above `cancelBoundDonationOnCore` in `Cleanup.lean`): the destroy
-- path's proofs read them, and that layer sits above this module.  The
-- `_machine_eq` / `_tlbShootdown_eq` pair on each arm and the dispatcher's own
-- four are new — they are exactly what `lifecyclePreRetypeCleanup`'s theorems
-- read of the pipeline's first step.

/-- WS-SM SM6.E.3: `cancelBoundDonationOnCore` preserves `objects.invExt` —
the per-core replenish-queue purge does not touch `objects`; the object
writes are the same SchedContext deactivation and TCB unbind inserts as the
single-core arm. -/
theorem cancelBoundDonationOnCore_preserves_objects_invExt
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hInv : st.objects.invExt)
    (h : cancelBoundDonationOnCore st tid tcb = .ok st') :
    st'.objects.invExt := by
  unfold cancelBoundDonationOnCore at h
  split at h
  · injection h with h
    subst h
    rw [markKeyChangeFrom_objects]
    exact SystemState.updateTcb_preserves_objects_invExt _ _ _
      (SchedContextOps.purgeReplenishment_objects_invExt _ _
        (SystemState.updateSchedContext_preserves_objects_invExt _ _ _ hInv))
  · cases h

/-- WS-SM SM6.E.3: the bound arm's purge edits only the release queues —
every core's run queue and current slot are exactly the pre-state's (the
donation cancellation wakes and deschedules nothing). -/
theorem cancelBoundDonationOnCore_runQueue_current_eq
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (c : SeLe4n.Kernel.Concurrency.CoreId)
    (h : cancelBoundDonationOnCore st tid tcb = .ok st') :
    st'.scheduler.runQueueOnCore c = st.scheduler.runQueueOnCore c
    ∧ st'.scheduler.currentOnCore c = st.scheduler.currentOnCore c := by
  simp only [cancelBoundDonationOnCore] at h
  split at h
  · injection h with h
    subst h
    rw [markKeyChangeFrom_runQueueOnCore, markKeyChangeFrom_currentOnCore]
    constructor <;>
      (rw [SystemState.updateTcb_scheduler]
       simp [SystemState.updateSchedContext_scheduler])
  · cases h

/-- WS-SM SM6.E.3 / WS-ZA ZA6.3 (the purge, positively): on the `.bound scId`
arm every entry left on any core's queue was there before, and one naming the
SchedContext survives only on a core its own link did not name — the queue that
link names is purged exactly, and nothing else is. -/
theorem cancelBoundDonationOnCore_replenishQueue_purged
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (scId : SeLe4n.SchedContextId)
    (hBind : tcb.schedContextBinding = .bound scId)
    (hInv : st.objects.invExt)
    (h : cancelBoundDonationOnCore st tid tcb = .ok st')
    (c : SeLe4n.Kernel.Concurrency.CoreId) (e : SeLe4n.SchedContextId × UInt64)
    (he : e ∈ (st'.scheduler.replenishQueueOnCore c).entries) :
    e ∈ (st.scheduler.replenishQueueOnCore c).entries ∧
      (e.1 = scId → st.releaseCoreOf scId ≠ some c) := by
  simp only [cancelBoundDonationOnCore, hBind] at h
  injection h with h
  subst h
  rw [markKeyChangeFrom_replenishQueueOnCore, SystemState.updateTcb_scheduler] at he
  refine ⟨?_, fun hs => ?_⟩
  · have := SchedContextOps.purgeReplenishment_entries_subset _ scId c e he
    rwa [SystemState.updateSchedContext_scheduler] at this
  · rw [← SystemState.releaseCoreOf_updateSchedContext st scId
      (fun sc => { sc with boundThreadCode := 0, isActive := false })
      hInv (fun _ => rfl) scId]
    exact SchedContextOps.purgeReplenishment_entries_self _ scId c e he hs

/-- …and over agreeing queues, none naming the SchedContext survives anywhere. -/
theorem cancelBoundDonationOnCore_replenishQueue_purged_of_refined
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (scId : SeLe4n.SchedContextId)
    (hBind : tcb.schedContextBinding = .bound scId)
    (hInv : st.objects.invExt) (hRef : st.releaseQueueRefined)
    (h : cancelBoundDonationOnCore st tid tcb = .ok st')
    (c : SeLe4n.Kernel.Concurrency.CoreId) (e : SeLe4n.SchedContextId × UInt64)
    (he : e ∈ (st'.scheduler.replenishQueueOnCore c).entries) :
    e ∈ (st.scheduler.replenishQueueOnCore c).entries ∧ e.1 ≠ scId := by
  obtain ⟨hm, hs⟩ := cancelBoundDonationOnCore_replenishQueue_purged st st' tid tcb scId
    hBind hInv h c e he
  refine ⟨hm, fun hEq => hs hEq (SystemState.releaseCoreOf_of_queuedOn ?_)⟩
  refine ((hRef c).queued scId).mpr ?_
  exact List.mem_map.mpr ⟨e, hm, hEq⟩

/-- WS-ZA ZA6.3: the unbind keeps every core's release queue agreeing with the
contexts' links — the context write keeps its release fields, the purge unlinks
it through its neighbours, and the binding clear and key hook write none. -/
theorem cancelBoundDonationOnCore_refined {st st' : SystemState}
    {tid : SeLe4n.ThreadId} {tcb : TCB}
    (hInv : st.objects.invExt) (hRef : st.releaseQueueRefined)
    (h : cancelBoundDonationOnCore st tid tcb = .ok st') : st'.releaseQueueRefined := by
  unfold cancelBoundDonationOnCore at h
  split at h
  · rename_i scId _
    cases h
    have hMid := SystemState.updateSchedContext_preserves_objects_invExt st scId
      (fun sc => { sc with boundThreadCode := 0, isActive := false }) hInv
    have h1 := (SystemState.releaseStateAgree.updateSchedContext st scId
      (fun sc => { sc with boundThreadCode := 0, isActive := false }) hInv
      (fun _ => ⟨rfl, rfl, rfl, rfl⟩)).refined hRef
    have h2 := SchedContextOps.purgeReplenishment_refined h1 scId
    have hX := SchedContextOps.purgeReplenishment_objects_invExt _ scId hMid
    have h3 := (SystemState.releaseStateAgree.of_getSchedContext?
      (SystemState.updateTcb_getSchedContext? _ tid
        (fun tcb' => { tcb' with scBindingScCode := 0, scBindingOwnerCode := 0 }) hX)
      (by rw [SystemState.updateTcb_scheduler])).refined h2
    exact (SystemState.releaseStateAgree.of_objects_eq (markKeyChangeFrom_objects _ _ _)
      (markKeyChangeFrom_releaseSlots _ _ _)).refined h3
  · cases h

/-- `v0.35.164`: the bound arm writes no register bank — two object rewrites and
two record updates, none of which names `machine`. -/
theorem cancelBoundDonationOnCore_machine_eq
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (h : cancelBoundDonationOnCore st tid tcb = .ok st') :
    st'.machine = st.machine := by
  simp only [cancelBoundDonationOnCore] at h
  split at h
  · injection h with h
    subst h
    rw [markKeyChangeFrom_machine, SystemState.updateTcb_eq_objects_update]
    show (SchedContextOps.purgeReplenishment _ _).machine = _
    rw [SchedContextOps.purgeReplenishment_machine, SystemState.updateSchedContext_eq_objects_update]
  · cases h

/-- `v0.35.164`: ...nor the TLB-shootdown state, for the same reason. -/
theorem cancelBoundDonationOnCore_tlbShootdown_eq
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (h : cancelBoundDonationOnCore st tid tcb = .ok st') :
    st'.tlbShootdown = st.tlbShootdown := by
  simp only [cancelBoundDonationOnCore] at h
  split at h
  · injection h with h
    subst h
    rw [markKeyChangeFrom_tlbShootdown, SystemState.updateTcb_eq_objects_update]
    show (SchedContextOps.purgeReplenishment _ _).tlbShootdown = _
    rw [SchedContextOps.purgeReplenishment_tlbShootdown, SystemState.updateSchedContext_eq_objects_update]
  · cases h

/-- WS-SX SX8: the per-core donated arm preserves `objects.invExt` — it is the
bound arm on the owner-cleared record (`cancelDonatedDonationOnCore_ok_view`). -/
theorem cancelDonatedDonationOnCore_preserves_objects_invExt
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hInv : st.objects.invExt)
    (h : cancelDonatedDonationOnCore st tid tcb = .ok st') :
    st'.objects.invExt := by
  obtain ⟨_, _, -, -, hB⟩ := cancelDonatedDonationOnCore_ok_view h
  exact cancelBoundDonationOnCore_preserves_objects_invExt st st' tid _ hInv hB

/-- WS-SX SX8: the per-core donated arm never disturbs any core's run queue or
current slot, as the bound arm it is. -/
theorem cancelDonatedDonationOnCore_runQueue_current_eq
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (c : SeLe4n.Kernel.Concurrency.CoreId)
    (h : cancelDonatedDonationOnCore st tid tcb = .ok st') :
    st'.scheduler.runQueueOnCore c = st.scheduler.runQueueOnCore c
    ∧ st'.scheduler.currentOnCore c = st.scheduler.currentOnCore c := by
  obtain ⟨_, _, -, -, hB⟩ := cancelDonatedDonationOnCore_ok_view h
  exact cancelBoundDonationOnCore_runQueue_current_eq st st' tid _ c hB

/-- WS-SX SX8: the donated arm writes no register bank, as the bound arm it is. -/
theorem cancelDonatedDonationOnCore_machine_eq
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (h : cancelDonatedDonationOnCore st tid tcb = .ok st') :
    st'.machine = st.machine := by
  obtain ⟨_, _, -, -, hB⟩ := cancelDonatedDonationOnCore_ok_view h
  exact cancelBoundDonationOnCore_machine_eq st st' tid _ hB

/-- WS-SX SX8: ...nor the TLB-shootdown state. -/
theorem cancelDonatedDonationOnCore_tlbShootdown_eq
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (h : cancelDonatedDonationOnCore st tid tcb = .ok st') :
    st'.tlbShootdown = st.tlbShootdown := by
  obtain ⟨_, _, -, -, hB⟩ := cancelDonatedDonationOnCore_ok_view h
  exact cancelBoundDonationOnCore_tlbShootdown_eq st st' tid _ hB

/-- `v0.35.164`: the dispatcher preserves `objects.invExt` on every arm. -/
theorem cancelDonationArmOnCore_preserves_objects_invExt
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hInv : st.objects.invExt)
    (h : cancelDonationArmOnCore st tid tcb = .ok st') :
    st'.objects.invExt := by
  unfold cancelDonationArmOnCore at h
  split at h
  · injection h with h; subst h; exact hInv
  · exact cancelBoundDonationOnCore_preserves_objects_invExt _ _ _ _ hInv h
  · exact cancelDonatedDonationOnCore_preserves_objects_invExt _ _ _ _ hInv h

/-- `v0.35.164`: the dispatcher never disturbs any core's run queue or current
slot — it may purge or migrate a **replenish** queue, and that is all the
scheduler it writes.  What the destroy path's pipeline theorems read of its
first step, and what lets the retype's write set be read at the pipeline's
entry state (`lifecyclePreRetypeCleanup_confinedToCores`). -/
theorem cancelDonationArmOnCore_runQueue_current_eq
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (c : SeLe4n.Kernel.Concurrency.CoreId)
    (h : cancelDonationArmOnCore st tid tcb = .ok st') :
    st'.scheduler.runQueueOnCore c = st.scheduler.runQueueOnCore c
    ∧ st'.scheduler.currentOnCore c = st.scheduler.currentOnCore c := by
  unfold cancelDonationArmOnCore at h
  split at h
  · injection h with h; subst h; exact ⟨rfl, rfl⟩
  · exact cancelBoundDonationOnCore_runQueue_current_eq _ _ _ _ c h
  · exact cancelDonatedDonationOnCore_runQueue_current_eq _ _ _ _ c h

/-- `v0.35.164`: the dispatcher writes no register bank. -/
theorem cancelDonationArmOnCore_machine_eq
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (h : cancelDonationArmOnCore st tid tcb = .ok st') :
    st'.machine = st.machine := by
  unfold cancelDonationArmOnCore at h
  split at h
  · injection h with h; subst h; rfl
  · exact cancelBoundDonationOnCore_machine_eq _ _ _ _ h
  · exact cancelDonatedDonationOnCore_machine_eq _ _ _ _ h

/-- `v0.35.164`: the dispatcher never touches the TLB-shootdown state. -/
theorem cancelDonationArmOnCore_tlbShootdown_eq
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (h : cancelDonationArmOnCore st tid tcb = .ok st') :
    st'.tlbShootdown = st.tlbShootdown := by
  unfold cancelDonationArmOnCore at h
  split at h
  · injection h with h; subst h; rfl
  · exact cancelBoundDonationOnCore_tlbShootdown_eq _ _ _ _ h
  · exact cancelDonatedDonationOnCore_tlbShootdown_eq _ _ _ _ h

-- ----------------------------------------------------------------------------
-- `v0.35.164`: the arm leaves the replenish queues where the bound threads are
-- ----------------------------------------------------------------------------
--
-- Neither per-core arm carried `replenishQueueAffinityConsistent_smp` before
-- this version.  The suspend pipeline had run both since WS-SM SM6.E.3 with the
-- invariant stated of its G2 teardown
-- (`cancelIpcBlockingMigrated_establishes_replenishQueueAffinityConsistent_smp`)
-- and of nothing after it, so the theorem the destroy path inherits here is
-- also the one the suspend's own G3 was owed.  Stated once, at the arm, for
-- both callers -- and, for the `.donated` arm, through the general
-- `migrateSchedContextReplenishment_to_home_preserves_affinityConsistent_smp`
-- that `v0.35.161`'s pre-receive return composes, so the migration's
-- destination obligation has one owner rather than a copy per hand-off.

/-- `v0.35.164`: a successful in-place unbind witnesses the `.bound` binding it
matched on. -/
theorem cancelBoundDonationOnCore_ok_bound
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (h : cancelBoundDonationOnCore st tid tcb = .ok st') :
    ∃ scId, tcb.schedContextBinding = .bound scId := by
  unfold cancelBoundDonationOnCore at h
  split at h
  · rename_i scId hBind; exact ⟨scId, hBind⟩
  · cases h

/-- The read frame of the shape the in-place unbind writes: a SchedContext slot
rewritten through `g`, then -- after any scheduler or index edit, which `hs`
leaves free -- a TCB slot rewritten `cpuAffinity`-preserving.  Every other
SchedContext resolves as before, the rewritten one reads back through `g`, and
every thread keeps its home core.  Stated over an intermediate state `s` fixed
only by its object table, because the arm's intermediate state is a record
update chain whose spelling no consumer should have to reproduce. -/
private theorem scUpdate_then_tcbUpdate_read_frame
    (st s : SystemState) (scId : SeLe4n.SchedContextId)
    (g : SchedContext → SchedContext) (tid : SeLe4n.ThreadId) (f : TCB → TCB)
    (hf : ∀ t, (f t).cpuAffinity = t.cpuAffinity)
    (hInv : st.objects.invExt) (hsInv : s.objects.invExt)
    (hs : s.objectsAgreeOffReleaseLinks (st.updateSchedContext scId g)) :
    (∀ scId', scId' ≠ scId →
        ((s.updateTcb tid f).getSchedContext? scId').map (·.boundThread)
          = (st.getSchedContext? scId').map (·.boundThread)) ∧
    (((s.updateTcb tid f).getSchedContext? scId).map (·.boundThread)
          = (st.getSchedContext? scId).map (fun sc => (g sc).boundThread)) ∧
    (∀ x, ((s.updateTcb tid f).getTcb? x).map (·.cpuAffinity)
        = (st.getTcb? x).map (·.cpuAffinity)) := by
  have hsSc : ∀ k, (s.getSchedContext? k).map (·.boundThread)
      = ((st.updateSchedContext scId g).getSchedContext? k).map (·.boundThread) :=
    fun k => hs.getSchedContext?_map (·.boundThread) (fun _ => rfl) k
  have hsTcb : ∀ x, s.getTcb? x = (st.updateSchedContext scId g).getTcb? x := hs.getTcb?
  refine ⟨?_, ?_, ?_⟩
  · intro scId' hne
    rw [SystemState.updateTcb_getSchedContext? s tid f hsInv, hsSc,
      SystemState.updateSchedContext_getSchedContext?_ne st scId g hInv scId'
        (fun hEq => hne (SeLe4n.SchedContextId.toObjId_injective _ _ hEq).symm)]
  · rw [SystemState.updateTcb_getSchedContext? s tid f hsInv, hsSc,
      SystemState.updateSchedContext_getSchedContext?_self st scId g hInv]
    cases st.getSchedContext? scId <;> rfl
  · intro x
    by_cases hEq : tid.toObjId = x.toObjId
    · obtain rfl := SeLe4n.ThreadId.toObjId_injective _ _ hEq
      rw [SystemState.updateTcb_getTcb?_self s tid f hsInv, hsTcb,
        SystemState.updateSchedContext_getTcb? st scId g hInv tid]
      cases st.getTcb? tid with
      | none => rfl
      | some t => simp only [Option.map_some, hf]
    · rw [SystemState.updateTcb_getTcb?_ne s tid f hsInv x hEq, hsTcb,
        SystemState.updateSchedContext_getTcb? st scId g hInv x]

/-- The affinity argument of the in-place unbind, over the shape rather than the
arm: the entry class whose obligation the unbind changes is its own
SchedContext's, and post-state that SchedContext is bound to no thread (`hg`),
so those entries' obligations are vacuous wherever they survive; every other
entry keeps its SchedContext's bound thread and every thread its home core, and
its membership descends through the purge, which only ever removes (`hSub`).
Which queue the purge edits is therefore not read here at all — it is what
orphan-freedom (`replenishQueueEntriesBound_smp`) reads — and that is
`schedContextUnbind_preserves_replenishQueueAffinityConsistent_smp`'s own
argument (`SchedContext/BindingAffinity.lean`), restated for this shape. -/
private theorem unbind_shape_preserves_replenishQueueAffinityConsistent_smp
    (st s : SystemState) (scId : SeLe4n.SchedContextId)
    (g : SchedContext → SchedContext) (hg : ∀ sc, (g sc).boundThread = none)
    (tid : SeLe4n.ThreadId) (f : TCB → TCB) (hf : ∀ t, (f t).cpuAffinity = t.cpuAffinity)
    (hInv : st.objects.invExt) (hsInv : s.objects.invExt)
    (hSub : ∀ c e, e ∈ ((s.updateTcb tid f).scheduler.replenishQueueOnCore c).entries →
      e ∈ (st.scheduler.replenishQueueOnCore c).entries)
    (hs : s.objectsAgreeOffReleaseLinks (st.updateSchedContext scId g))
    (hCons : replenishQueueAffinityConsistent_smp st) :
    replenishQueueAffinityConsistent_smp (s.updateTcb tid f) := by
  obtain ⟨hOther, hSelf, hTgt⟩ :=
    scUpdate_then_tcbUpdate_read_frame st s scId g tid f hf hInv hsInv hs
  intro c scId₀ t hMem sc₀ hSc₀ tid₀ hTid₀
  have hMemPre := hSub c _ hMem
  rw [determineTargetCore_congr _ _ tid₀ (hTgt tid₀)]
  by_cases hk : scId₀ = scId
  · subst hk
    have e := hSelf
    rw [hSc₀] at e
    cases hPre : st.getSchedContext? scId₀ with
    | none => rw [hPre] at e; cases e
    | some scP =>
      rw [hPre] at e
      simp only [Option.map_some, Option.some.injEq, hg scP] at e
      rw [e] at hTid₀; cases hTid₀
  · have e := hOther scId₀ hk
    rw [hSc₀] at e
    cases hPre : st.getSchedContext? scId₀ with
    | none => rw [hPre] at e; cases e
    | some scP =>
      rw [hPre] at e
      simp only [Option.map_some, Option.some.injEq] at e
      exact hCons c scId₀ t hMemPre scP hPre tid₀ (e ▸ hTid₀)

/-- **`v0.35.164`: the in-place unbind preserves replenish-queue affinity, with
no hypothesis on the purge core** -- see the shape lemma above for why the core
is not read.  The `_replenishQueue_purged` / `_replenishQueue_ne` frames supply
the queue readings and `scUpdate_then_tcbUpdate_read_frame` the object ones. -/
theorem cancelBoundDonationOnCore_preserves_replenishQueueAffinityConsistent_smp
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hInv : st.objects.invExt)
    (hCons : replenishQueueAffinityConsistent_smp st)
    (h : cancelBoundDonationOnCore st tid tcb = .ok st') :
    replenishQueueAffinityConsistent_smp st' := by
  obtain ⟨scId, hBind⟩ := cancelBoundDonationOnCore_ok_bound st st' tid tcb h
  have hSub : ∀ c e, e ∈ (st'.scheduler.replenishQueueOnCore c).entries →
      e ∈ (st.scheduler.replenishQueueOnCore c).entries := fun c e he =>
    (cancelBoundDonationOnCore_replenishQueue_purged st st' tid tcb scId hBind hInv h c e he).1
  simp only [cancelBoundDonationOnCore, hBind] at h
  injection h with h
  subst h
  -- The key hook writes flags alone: transport the invariant across it.
  refine (replenishQueueAffinityConsistent_smp_congr
    (fun c => markKeyChangeFrom_replenishQueueOnCore _ _ _ c)
    (fun scId₀ => markKeyChangeFrom_getSchedContext? _ _ _ scId₀)
    (fun x => determineTargetCore_congr _ _ x (by rw [markKeyChangeFrom_getTcb?]))).mpr ?_
  simp only [markKeyChangeFrom_replenishQueueOnCore] at hSub
  have hInv1 := SystemState.updateSchedContext_preserves_objects_invExt st scId
    (fun sc => { sc with boundThreadCode := 0, isActive := false }) hInv
  exact unbind_shape_preserves_replenishQueueAffinityConsistent_smp st _ scId
    (fun sc => { sc with boundThreadCode := 0, isActive := false })
    (fun _ => rfl) tid (fun tcb' => { tcb' with scBindingScCode := 0, scBindingOwnerCode := 0 })
    (fun _ => rfl) hInv (SchedContextOps.purgeReplenishment_objects_invExt _ _ hInv1) hSub
    (SchedContextOps.purgeReplenishment_agree _ _) hCons

/-- WS-ZA ZA6.33: on refined release queues the purge leaves no entry of the
purged context on any core: every entry sits on the core its link names, and
that is the core the purge edits. -/
theorem purgeReplenishment_entries_absent {st : SystemState} (hR : st.releaseQueueRefined)
    (s : SeLe4n.SchedContextId) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (e : SeLe4n.SchedContextId × UInt64)
    (he : e ∈ ((SchedContextOps.purgeReplenishment st s).scheduler.replenishQueueOnCore c).entries)
    (hs : e.1 = s) : False := by
  have hm := SchedContextOps.purgeReplenishment_entries_subset st s c e he
  refine SchedContextOps.purgeReplenishment_entries_self st s c e he hs
    (SystemState.releaseCoreOf_of_queuedOn (((hR c).queued s).mpr ?_))
  rw [← hs]; exact List.mem_map_of_mem hm

/-- WS-ZA ZA6.33: **the settle keeps replenish-queue affinity** -- given it off
the settled context and a destination that is the home of whatever the context
is bound to: the purge leaves none of its entries (refined queues), and the
placement adds one on the destination alone. -/
theorem settleReturnedContext_preserves_affinityConsistent_smp (st : SystemState)
    (c : SeLe4n.Kernel.Concurrency.CoreId) (s : SeLe4n.SchedContextId)
    (hR : st.releaseQueueRefined)
    (hTarget : ∀ sc, st.getSchedContext? s = some sc → ∀ t, sc.boundThread = some t →
      determineTargetCore st t = c)
    (hCons : ∀ c' s0 t0, s0 ≠ s → (s0, t0) ∈ (st.scheduler.replenishQueueOnCore c').entries →
      ∀ sc, st.getSchedContext? s0 = some sc → ∀ tid, sc.boundThread = some tid →
        determineTargetCore st tid = c') :
    replenishQueueAffinityConsistent_smp (SchedContextOps.settleReturnedContext st c s) := by
  intro c' s0 t0 hMem sc hSc tid hB
  rw [SchedContextOps.settleReturnedContext_determineTargetCore]
  have hBt := SchedContextOps.settleReturnedContext_boundThread st c s s0
  rw [hSc] at hBt
  cases hst : st.getSchedContext? s0 with
  | none => rw [hst] at hBt; cases hBt
  | some sc0 =>
    rw [hst] at hBt
    have hB0 : sc0.boundThread = some tid := by
      simp only [Option.map_some, Option.some.injEq] at hBt; rw [← hBt, hB]
    have hOld : (s0, t0) ∈ ((SchedContextOps.purgeReplenishment st s).scheduler.replenishQueueOnCore c').entries
        ∨ (s0 = s ∧ c' = c) := by
      rcases SchedContextOps.settleReturnedContext_cases st c s with e | e <;> rw [e] at hMem
      · exact .inl hMem
      · by_cases hc : c' = c
        · rcases SystemState.releasePlace_entries_provenance _ c s c' _ hMem with h | h
          · exact .inl h
          · exact .inr ⟨h, hc⟩
        · rw [SystemState.releasePlace_replenishQueueOnCore_ne _ c s c' hc] at hMem
          exact .inl hMem
    rcases hOld with h | ⟨rfl, rfl⟩
    · by_cases hs : s0 = s
      · exact (purgeReplenishment_entries_absent hR s c' _ h hs).elim
      · exact hCons c' s0 t0 hs (SchedContextOps.purgeReplenishment_entries_subset st s c' _ h)
          sc0 hst tid hB0
    · exact hTarget sc0 hst tid hB0

/-- **WS-SX SX8: the donated arm preserves replenish-queue affinity** -- it is
the bound arm on the owner-cleared record, whose exact purge takes the context
off every queue and places it on none (an unheld context is on no release
queue). -/
theorem cancelDonatedDonationOnCore_preserves_replenishQueueAffinityConsistent_smp
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hInv : st.objects.invExt)
    (hCons : replenishQueueAffinityConsistent_smp st)
    (h : cancelDonatedDonationOnCore st tid tcb = .ok st') :
    replenishQueueAffinityConsistent_smp st' := by
  obtain ⟨_, _, -, -, hB⟩ := cancelDonatedDonationOnCore_ok_view h
  exact cancelBoundDonationOnCore_preserves_replenishQueueAffinityConsistent_smp
    _ _ _ _ hInv hCons hB

/-- **`v0.35.164`: the dispatcher preserves replenish-queue affinity on every
arm** -- the identity on `.unbound`, the two theorems above on the rest.  This is
the statement both callers consume: the destroy path
(`lifecyclePreRetypeCleanup`, whose retype of a bound or donated thread used to
falsify the invariant) and the suspend pipeline's G3, which had never had one. -/
theorem cancelDonationArmOnCore_preserves_replenishQueueAffinityConsistent_smp
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hInv : st.objects.invExt)
    (hCons : replenishQueueAffinityConsistent_smp st)
    (h : cancelDonationArmOnCore st tid tcb = .ok st') :
    replenishQueueAffinityConsistent_smp st' := by
  unfold cancelDonationArmOnCore at h
  split at h
  · injection h with h; subst h; exact hCons
  · exact cancelBoundDonationOnCore_preserves_replenishQueueAffinityConsistent_smp
      _ _ _ _ hInv hCons h
  · exact cancelDonatedDonationOnCore_preserves_replenishQueueAffinityConsistent_smp
      _ _ _ _ hInv hCons h

/-- **`v0.35.165`: the binding release leaves the replenish queues where the
bound threads are.**

Unconditional, and the reason is worth stating because it is *not*
`schedContextUnbind`'s argument: the release only ever **removes** replenish
entries, and it frames both readings the invariant makes — its one object write
is a TCB's `schedContextBinding`, which moves no scheduling context's record and
no thread's `cpuAffinity`.  An invariant quantified over the entries that are
*present* therefore descends to a state with fewer of them, whatever the
released context's own record still says.  (The unbind needs more because it
rewrites its context to `boundThread := none`, which is a change the invariant
reads.) -/
theorem releaseSchedContextBinding_preserves_replenishQueueAffinityConsistent_smp
    (st : SystemState) (scId : SeLe4n.SchedContextId) (sc : SeLe4n.Kernel.SchedContext)
    (hInv : st.objects.invExt)
    (hCons : replenishQueueAffinityConsistent_smp st) :
    replenishQueueAffinityConsistent_smp (releaseSchedContextBinding st scId sc) := by
  unfold releaseSchedContextBinding
  split
  · exact hCons
  · rename_i tid _
    split
    · -- The bound thread resolves: `scId`'s entry is purged from the queue
      -- holding it, and the bound thread unbound.
      rename_i tcb _
      intro c
      refine replenishQueueAffinityConsistentOnCore_transfer st _ c ?_ ?_ ?_ (hCons c)
      · -- Entries: the purge removes, and never adds (and the reschedule-pending
        -- mark writes no replenish queue).
        intro e hMem
        dsimp only at hMem
        rw [markKeyChangeFor_replenishQueueOnCore] at hMem
        have := SchedContextOps.purgeReplenishment_entries_subset _ scId c e hMem
        rwa [SystemState.updateTcb_scheduler] at this
      · -- `boundThread`: the purge writes release fields alone, the TCB write
        -- no context.
        intro k
        dsimp only
        rw [markKeyChangeFor_getSchedContext?,
          (SchedContextOps.purgeReplenishment_agree _ scId).getSchedContext?_map
            (·.boundThread) (fun _ => rfl),
          SystemState.updateTcb_getSchedContext? st tid _ hInv k]
      · -- Home cores: the TCB write moves no `cpuAffinity`.
        intro x
        refine determineTargetCore_congr _ _ x ?_
        dsimp only
        rw [markKeyChangeFor_getTcb?, SchedContextOps.purgeReplenishment_getTcb?]
        by_cases hx : tid.toObjId = x.toObjId
        · have hEq : tid = x := SeLe4n.ThreadId.toObjId_injective _ _ hx
          subst hEq
          rw [SystemState.updateTcb_getTcb?_self st tid _ hInv]
          cases st.getTcb? tid <;> rfl
        · rw [SystemState.updateTcb_getTcb?_ne st tid _ hInv x hx]
    · -- The bound thread is gone from the store: the purge alone.
      intro c
      refine replenishQueueAffinityConsistentOnCore_transfer st _ c ?_ ?_ ?_ (hCons c)
      · intro e hMem
        exact SchedContextOps.purgeReplenishment_entries_subset st scId c e hMem
      · intro k
        exact (SchedContextOps.purgeReplenishment_agree st scId).getSchedContext?_map
          (·.boundThread) (fun _ => rfl) k
      · intro x
        refine determineTargetCore_congr _ _ x ?_
        dsimp only
        rw [SchedContextOps.purgeReplenishment_getTcb?]

/-- After cleanup, the cleaned thread is not in the run queue (the sweep is the
cleanup's first step, so the agreement is read on its input). -/
theorem cleanupTcbReferences_removes_from_runnable
    (st : SystemState) (tid : SeLe4n.ThreadId) (hR : st.runQueueRefined) :
    ¬(tid ∈ ((cleanupTcbReferences st tid).scheduler.runQueueOnCore bootCoreId)) := by
  unfold cleanupTcbReferences
  rw [removeFromNotificationWaitQueue_scheduler_eq]
  rw [removeFromEndpointWaitQueue_scheduler_eq]
  exact removeRunnableFromAllCores_not_mem st tid bootCoreId hR

/-- Cleanup preserves lifecycle metadata. -/
theorem cleanupTcbReferences_lifecycle_eq
    (st : SystemState) (tid : SeLe4n.ThreadId) :
    (cleanupTcbReferences st tid).lifecycle = st.lifecycle := by
  unfold cleanupTcbReferences
  rw [removeFromNotificationWaitQueue_lifecycle_eq,
    removeFromEndpointWaitQueue_lifecycle_eq (removeRunnableFromAllCores st tid) tid]
  exact removeRunnableFromAllCores_lifecycle st tid

/-- WS-H2/A-11: Splice every slot of a CNode being replaced out of the
    derivation tree (`spliceDeletedCdtNode`, the delete's own tree step), so no
    edge outlives the CNode: each slot's children are derived from its parent
    instead. -/
def detachCNodeSlots (st : SystemState) (cnodeId : SeLe4n.ObjId) (cn : CNode) : SystemState :=
  cn.foldCells st (fun acc slot _cap =>
    spliceDeletedCdtNode acc { cnode := cnodeId, slot := slot })

/-- **`detachCNodeSlots` writes the tree and link words alone**: every other
field is the pre-state's. -/
theorem detachCNodeSlots_shape (st : SystemState) (cnodeId : SeLe4n.ObjId) (cn : CNode) :
    ∃ cdt, SystemState.linkReach { st with cdt := cdt } (detachCNodeSlots st cnodeId cn) := by
  unfold detachCNodeSlots
  exact SeLe4n.Model.CNode.foldCells_preserves cn st _
    (fun acc => ∃ cdt, SystemState.linkReach { st with cdt := cdt } acc)
    ⟨_, .refl _⟩ (fun acc slot _cap _ ⟨c, hAcc⟩ =>
      ⟨_, (hAcc.with_cdt _).trans (spliceDeletedCdtNode_reach acc _)⟩)

/-- `detachCNodeSlots` keeps every object up to derivation links, and the store
invariant. -/
theorem detachCNodeSlots_agree {st : SystemState} (hInv : st.objects.invExt)
    (cnodeId : SeLe4n.ObjId) (cn : CNode) :
    SystemState.objectsAgreeOffDerivationLinks (detachCNodeSlots st cnodeId cn) st ∧
      (detachCNodeSlots st cnodeId cn).objects.invExt := by
  obtain ⟨_, h⟩ := detachCNodeSlots_shape st cnodeId cn
  exact ⟨h.agree hInv, h.invExt hInv⟩

/-- `detachCNodeSlots` preserves lifecycle metadata (CDT-only operation). -/
theorem detachCNodeSlots_lifecycle_eq
    (st : SystemState) (cnodeId : SeLe4n.ObjId) (cn : CNode) :
    (detachCNodeSlots st cnodeId cn).lifecycle = st.lifecycle := by
  obtain ⟨_, h⟩ := detachCNodeSlots_shape st cnodeId cn; rw [h.fields]

/-- **Splice a slot out of the derivation tree if it holds a capability**
(`spliceDeletedCdtNode`).  An empty slot is outside the tree whenever the tree's
slots hold capabilities (`cdtCompleteness.not_mentions_of_empty`), as seL4's
empty CTE carries no mapping-database node, so it is left alone: the check is
on the slot itself, which the kernel holds, where the tree is ghost state. -/
@[inline] def spliceOccupiedSlot (st : SystemState) (ref : SlotRef) : SystemState :=
  if (st.slotCapAt ref).isSome then spliceDeletedCdtNode st ref else st

/-- `spliceOccupiedSlot` writes the tree and link words alone. -/
theorem spliceOccupiedSlot_shape (st : SystemState) (ref : SlotRef) :
    ∃ cdt, SystemState.linkReach { st with cdt := cdt } (spliceOccupiedSlot st ref) := by
  unfold spliceOccupiedSlot
  split
  · exact ⟨_, spliceDeletedCdtNode_reach st ref⟩
  · exact ⟨st.cdt, .refl _⟩

set_option compiler.extract_closed false in
/-- **Splice all four of a thread's slots out of the derivation tree**
(`spliceOccupiedSlot`, the delete's own tree step on a slot that holds a
capability), as `detachCNodeSlots` does a CNode's: run on a thread being
destroyed, so no edge outlives its CSpace and VSpace root slots, its
IPC-buffer slot and its fault-handler slot (seL4's `tcbCTable`, `tcbVTable`,
`tcbBuffer` and `tcbFaultHandler`) and each slot's children are derived from
its parent instead. -/
def detachTcbSlots (st : SystemState) (tcbId : SeLe4n.ObjId) : SystemState :=
  spliceOccupiedSlot
    (spliceOccupiedSlot
      (spliceOccupiedSlot
        (spliceOccupiedSlot st { cnode := tcbId, slot := TCB.cspaceRootSlot })
        { cnode := tcbId, slot := TCB.vspaceRootSlot })
      { cnode := tcbId, slot := TCB.ipcBufferSlot })
    { cnode := tcbId, slot := TCB.faultHandlerSlot }

/-- **`detachTcbSlots` writes the tree and link words alone**: every other
field is the pre-state's. -/
theorem detachTcbSlots_shape (st : SystemState) (tcbId : SeLe4n.ObjId) :
    ∃ cdt, SystemState.linkReach { st with cdt := cdt } (detachTcbSlots st tcbId) := by
  unfold detachTcbSlots
  obtain ⟨c₁, h₁⟩ := spliceOccupiedSlot_shape st { cnode := tcbId, slot := TCB.cspaceRootSlot }
  obtain ⟨c₂, h₂⟩ := spliceOccupiedSlot_shape
    (spliceOccupiedSlot st { cnode := tcbId, slot := TCB.cspaceRootSlot })
    { cnode := tcbId, slot := TCB.vspaceRootSlot }
  obtain ⟨c₃, h₃⟩ := spliceOccupiedSlot_shape
    (spliceOccupiedSlot
      (spliceOccupiedSlot st { cnode := tcbId, slot := TCB.cspaceRootSlot })
      { cnode := tcbId, slot := TCB.vspaceRootSlot })
    { cnode := tcbId, slot := TCB.ipcBufferSlot }
  obtain ⟨c₄, h₄⟩ := spliceOccupiedSlot_shape
    (spliceOccupiedSlot
      (spliceOccupiedSlot
        (spliceOccupiedSlot st { cnode := tcbId, slot := TCB.cspaceRootSlot })
        { cnode := tcbId, slot := TCB.vspaceRootSlot })
      { cnode := tcbId, slot := TCB.ipcBufferSlot })
    { cnode := tcbId, slot := TCB.faultHandlerSlot }
  exact ⟨c₄, (((h₁.with_cdt c₂).trans h₂ |>.with_cdt c₃).trans h₃ |>.with_cdt c₄).trans h₄⟩

/-- `detachTcbSlots` keeps every object up to derivation links, and the store
invariant. -/
theorem detachTcbSlots_agree {st : SystemState} (hInv : st.objects.invExt)
    (tcbId : SeLe4n.ObjId) :
    SystemState.objectsAgreeOffDerivationLinks (detachTcbSlots st tcbId) st ∧
      (detachTcbSlots st tcbId).objects.invExt := by
  obtain ⟨_, h⟩ := detachTcbSlots_shape st tcbId
  exact ⟨h.agree hInv, h.invExt hInv⟩

/-- `detachTcbSlots` preserves lifecycle metadata. -/
theorem detachTcbSlots_lifecycle_eq (st : SystemState) (tcbId : SeLe4n.ObjId) :
    (detachTcbSlots st tcbId).lifecycle = st.lifecycle := by
  obtain ⟨_, h⟩ := detachTcbSlots_shape st tcbId; rw [h.fields]

/-- `detachTcbSlots` preserves the scheduler. -/
theorem detachTcbSlots_scheduler_eq (st : SystemState) (tcbId : SeLe4n.ObjId) :
    (detachTcbSlots st tcbId).scheduler = st.scheduler := by
  obtain ⟨_, h⟩ := detachTcbSlots_shape st tcbId; rw [h.fields]

/-- `detachTcbSlots` preserves the machine. -/
theorem detachTcbSlots_machine_eq (st : SystemState) (tcbId : SeLe4n.ObjId) :
    (detachTcbSlots st tcbId).machine = st.machine := by
  obtain ⟨_, h⟩ := detachTcbSlots_shape st tcbId; rw [h.fields]

/-- `detachTcbSlots` preserves the TLB-shootdown state. -/
theorem detachTcbSlots_tlbShootdown_eq (st : SystemState) (tcbId : SeLe4n.ObjId) :
    (detachTcbSlots st tcbId).tlbShootdown = st.tlbShootdown := by
  obtain ⟨_, h⟩ := detachTcbSlots_shape st tcbId; rw [h.fields]

-- WS-SM SM6.D (PR #827 review #6): `replyIsStashed` (the server-first stash query —
-- "does any blocked receiver reserve `rid`?") moved down to
-- `SeLe4n.Model.SystemState` (a Model-level object-store fold), so the
-- `endpointReceiveDual` stash guard (`replyStashValid`, below Lifecycle in the
-- import DAG) can reuse it without an IPC→Lifecycle import cycle.  Call it here as
-- `st.replyIsStashed rid` via the `SystemState` namespace.

/-- WS-H2, R4-B.2 (M-13): Pre-retype cleanup combining TCB reference cleanup
    and CDT detach.
    - If the current object is a TCB: refuse a running thread, end its
      reservation the way the suspend's G3 does (`cancelDonationArmOnCore`,
      since `v0.35.164`), then clean up scheduler + IPC references and splice
      its four slots out of the derivation tree (`detachTcbSlots`).
    - If the current object is a CNode: refuse when a slot still records a
      frame mapping or names an installed page table, and otherwise take every
      slot out of the derivation tree as a delete does.  Retype destroys every
      slot the CNode holds, so it owes what `cspaceDeleteSlot` owes for one —
      see the arm for why the detach no longer depends on the replacement's
      shape. -/
def lifecyclePreRetypeCleanup (st : SystemState) (target : SeLe4n.ObjId)
    (currentObj _newObj : KernelObject) : Except KernelError SystemState :=
  -- Z7-P / AJ1-A (M-14): Return donated SchedContext before destroying TCB.
  -- Error propagated — failed cleanup would leave dangling SchedContext refs.
  match (match currentObj with
    | .tcb tcb =>
        -- WS-SM SM8.B (PR #861 review round 39): **refuse to destroy a running
        -- thread.**  The sweep below clears the current slot of whichever core
        -- runs the target — the executing core included, which is where the
        -- caller itself runs — and nothing schedules a successor there.  See
        -- `threadCurrentOnSomeCore`.  `.revocationRequired` is the error this
        -- path already uses for "clear this precondition first" (an in-use
        -- Reply, a TCB still holding a reply link), and reads correctly here as
        -- "suspend or switch away from this thread before destroying it".
        --
        -- Placed inside the arm that already cases on `currentObj`, and reading
        -- the **pre-state** `st`: every later `let` shadows `st` with the swept
        -- state, in which the slot this tests has already been cleared.
        --
        -- **WS-BP BP7.9**: nor a thread whose live FP/SIMD values a core still
        -- holds (`threadHeldOnSomeCore`): that core's release would write them
        -- into whatever TCB the retype creates under this id.
        if threadHeldOnSomeCore st tcb.tid then
          (.error .revocationRequired : Except KernelError SystemState)
        else
          -- **`v0.35.164`: end the reservation the way the suspend's G3 does.**
          -- `cancelDonationArmOnCore` is the suspend pipeline's donation arm,
          -- named: a `.bound` thread's context is unbound with its
          -- replenishment purged from the thread's home core (seL4's
          -- `finaliseCap` → `unbindFromSc`), a `.donated` holder's context is
          -- unbound the same way (seL4's `schedContext_unbindTCB`; it is never
          -- returned to its lender), an `.unbound` thread is left alone.  Until this
          -- version the arm was the bare `cleanupDonatedSchedContext` — a
          -- return that migrates nothing (register row 57's class, on the
          -- destroy path) — and a `.bound` thread had only its entry in the
          -- (since retired) context-to-threads index removed, leaving the SchedContext bound to a destroyed
          -- thread with its replenishment queued on that thread's home core:
          -- `schedContextBindingConsistent` and
          -- `replenishQueueAffinityConsistent_smp` were both false after a
          -- successful retype, and no theorem claimed either across it.
          cancelDonationArmOnCore st tcb.tid tcb
    | _ => .ok st) with
  | .error e => .error e
  | .ok st =>
  -- **WS-ZA ZA6.6: the yield link, at seL4-MCS's two places.**  The unbind
  -- above is `unbindFromSC`'s `schedContext_unbindTCB`, which then completes
  -- the yield the context records (`completeHeldYield`; the held context's code
  -- is read off the record the caller looked up before any write).  The
  -- reference sweep is the suspend's dequeue and IPC cancel, which `suspend`
  -- ends with the thread's own `schedContext_cancelYieldTo` (`cancelYieldTo`).
  -- A thread's four slots then leave the derivation tree as a deleted
  -- slot does (`detachTcbSlots`), as a CNode's slots do below.
  let st := match currentObj with
    | .tcb tcb => detachTcbSlots (cancelYieldTo
        (cleanupTcbReferences (completeHeldYield st tcb.scBindingScCode) tcb.tid) tcb.tid) target
    | _ => st
  match currentObj with
  | .cnode cn =>
    -- **Retype destroys every slot this CNode holds, so it owes what
    -- `cspaceDeleteSlot` owes — for all of them at once.**
    --
    -- Each slot leaves the derivation tree as a deleted one does: its node is
    -- spliced out and its children re-derived from its parent
    -- (`spliceDeletedCdtNode`), so a retype, like a delete, never depends on what
    -- was derived from the slots it destroys.
    --
    -- Both target shapes then detach, which is why this arm no longer reads
    -- `newObj`.  CNode → CNode used to skip the detach on the grounds that no
    -- CDT cleanup was needed; that is wrong, because retype replaces the object
    -- wholesale and the replacement CNode had no slot filled.
    -- No slot survives, so
    -- skipping left every mapping pointing into a CNode that no longer holds
    -- the capability it was minted for: a capability later placed at such a
    -- slot inherits a destroyed one's derivation node, and revoking *that*
    -- node's ancestor takes the unrelated newcomer with it.
    --
    -- **WS-BP BP7.1 (`v0.36.7`): a slot holding a capability that records a
    -- frame mapping cannot be destroyed here** — destroying it owes the
    -- unmapping of what it mapped (seL4's `finaliseCap`), which only the
    -- finalising delete performs (`cspaceDeleteSlotFinalising`); a retype that
    -- dropped it would leave its page mapped with no capability left to name
    -- the mapping.  Refused with the same error: delete those capabilities
    -- first.
    --
    -- WS-BP BP7.1 (`v0.36.12`): nor a capability naming an installed page
    -- table — destroying the last one owes taking the table out of its address
    -- space (`finaliseDestroyedCapabilities`), which only the finalising delete
    -- and revocation perform.
    if cn.holdsFrameMappingRecord || Architecture.cnodeHoldsInstalledPageTableCap st cn then
      .error .revocationRequired
    else
      .ok (detachCNodeSlots st target cn)
  | .reply r =>
    -- WS-SM SM6.D (PR #822 review): reject retyping/deleting a Reply object that
    -- is still in use.  Two in-use forms: (1) a caller is blocked awaiting its
    -- reply (`r.caller.isSome` — caller-first link); (2) a server-first receiver
    -- has stashed this Reply in its `pendingReceiveReply` awaiting its next Call
    -- (`replyIsStashed`, `r.caller` still `none`).  Either way, freeing it strands
    -- the caller / blocks the server (the later `.reply` / the folded server-first
    -- Call link `linkServerStashedReply` fails `.replyCapInvalid`).  Mirrors seL4's
    -- revoke/clear-before-destroy: the
    -- holder must first reply to (or cancel) the outstanding caller, or the server
    -- must re-`Recv`, clearing the link before the object is freed.
    -- PR #822 review: check stashes by the *target* ObjId's canonical ReplyId, not
    -- the reply's internal `r.replyId` field (which can be the `Reply.empty`
    -- sentinel on a freshly retyped object); a server-first receive stashes
    -- `pendingReceiveReply = some (ReplyId.ofNat target)`, so derive the id from
    -- `target` to avoid missing the stash and freeing a still-referenced Reply.
    --
    -- **WS-OD OD5.4 / `v0.35.4`: and a third in-use form — a reply-stack frame.**
    -- A Reply carrying a stack link in either direction (`prev` or `next`) is a
    -- frame of some scheduling context's donation stack, or a frame below a
    -- degenerate (severed) cut still carrying its stale upward link; freeing it
    -- would leave a context's `scReply` or a
    -- neighbour's link naming a slot the retype has replaced.  The one spelling
    -- of "this Reply may be linked or retyped" is `Reply.isFree` — no caller, no
    -- links — shared with `linkReply`, `replyStashValid` and the boot check.
    -- Under `donationChainWellFormed` a linked frame always has a blocked
    -- caller, and a frame whose caller is gone has already left its stack (the
    -- pop, the splice, `Reply.consumed`), so nothing is pinned by this guard
    -- that a cancellation cannot free: the `v0.35.4` finding was exactly a frame
    -- that stayed linked after its caller was consumed.
    if !r.isFree || st.replyStashedAt (⟨target.word⟩ : SeLe4n.ReplyId) r then
      .error .revocationRequired
    else .ok st
  | .tcb tcb =>
    -- WS-SM SM6.D (PR #822 review): reject retyping a caller TCB that still holds a
    -- reply link (`replyObject = some rid`, a `blockedOnReply` caller awaiting its
    -- reply).  Freeing the TCB would leave the Reply with `caller = some tid`
    -- pointing at the gone thread, so the later `.reply` resolves a stale caller and
    -- never consumes the Reply.  Mirrors the Reply reject + seL4 revoke-before-
    -- destroy: the outstanding reply must be replied-to / cancelled first.
    if tcb.replyObject.isSome then .error .revocationRequired
    else .ok st
  | .schedContext sc =>
    -- **WS-OD OD5.4: a scheduling context that heads a reply stack cannot be
    -- retyped.**
    --
    -- `donationChainWellFormed.donatedContextResolves` says every Reply naming a
    -- context resolves to a SchedContext object, so freeing one that frames
    -- still name breaks the invariant outright -- and its completeness clause
    -- makes `scReply = none` the exact `O(1)` test for "no frame names it": a
    -- context whose stack is empty holds the whole (empty) chain, so no Reply may
    -- carry its id.  The dual of the `.reply` guard above, and refused for the
    -- same reason: repairing would mean clearing every frame of a stack reachable
    -- only downward.
    -- **`v0.35.165`: and a context that is still BOUND loses its binding.**
    -- The head guard above refuses a context frames still name; it says nothing
    -- about the thread the context is bound to, so a retype used to leave that
    -- thread `.bound scId` (or `.donated scId owner`, the binding a donee holds)
    -- naming an object the slot no longer carries, with `scId`'s replenish entries queued on its home core
    -- under an id the slot's next occupant inherits.  seL4's `finaliseCap` runs
    -- `schedContext_unbindAllTCBs` on a scheduling-context capability;
    -- `releaseSchedContextBinding` is that, per core, composed from
    -- `schedContextUnbind`'s own primitives.
    --
    -- **WS-ZA ZA6.6: and the yield it records is completed**, seL4-MCS's
    -- `finaliseCap` ending `if (sc->scYieldFrom)
    -- schedContext_completeYieldTo(sc->scYieldFrom)`: the yielder is handed
    -- the context's consumed time and both ends of the link are cleared
    -- (`completeYieldFrom`).
    if sc.scReply.isSome then .error .revocationRequired
    else .ok (completeYieldFrom
      (releaseSchedContextBinding st (SeLe4n.SchedContextId.ofObjId target) sc)
      (SeLe4n.SchedContextId.ofObjId target))
  | .frame _ =>
    -- **WS-BP BP7.1: a frame cannot be retyped in place, and that is final.**
    -- A frame *is* a page of physical memory, and a VSpace mapping of it
    -- records that memory's address (`frame.base`), not the object's id.
    -- Replacing the object would leave every such mapping naming memory the
    -- kernel no longer accounts for — a mapping outliving the authority that
    -- created it.  Nor would an unmap here be the right repair: turning a page
    -- of an untyped's memory into a kernel object in place would leave that
    -- memory counted as carved by the untyped's capability and named by nothing.  Memory
    -- goes back where it came from, as in seL4: a frame is destroyed by the
    -- delete of its last capability, which removes the mapping it recorded and
    -- erases the frame, and its pages return to the untyped when the next carve
    -- resets the untyped's childless capability (`retypeFreeIndex`).
    -- `.revocationRequired` is the error this path uses for "clear this
    -- precondition first" — here, delete the frame's capabilities.
    .error .revocationRequired
  | .pageTable _ =>
    -- **WS-BP BP7.1 (`v0.36.12`): nor can a page table**, for the frame's reason
    -- and one more: a table is a page an address space's slot may name, so
    -- replacing it in place would leave that slot naming a kernel object that is
    -- not a table.  It returns to its untyped through the reset.
    .error .revocationRequired
  | .untyped _ =>
    -- **WS-BP BP7.1 slice 4 (`v0.36.8`): nor can an untyped, for the same
    -- reason one level up.**  An untyped *is* a region of physical memory, and
    -- the objects carved from it — frames, child untypeds and their own carves
    -- — are named by its child list, which the parent's reset refuses while it
    -- is non-empty.  Replacing it in place would orphan every carved object (a
    -- frame whose page no untyped accounts for any more) and, for a child
    -- untyped, leave its parent's child list naming a kernel object no delete
    -- can retire, so one holder of the child's capability could wedge the
    -- parent's reset for good.  seL4 has no in-place retype of an untyped at
    -- all; its memory returns through the untyped it was carved from (its last
    -- capability's delete, then the parent's reset), and a boot untyped is
    -- never destroyed.
    .error .revocationRequired
  | .vspaceRoot _ =>
    -- **`v0.36.35`: nor can a VSpace root — the fourth memory-backed kind, and
    -- the one this match had missed.**  `v0.36.9` refused *creating* a root in
    -- place and nothing refused *destroying*
    -- one: a root fell to the wildcard below, so an in-place retype freed its
    -- ASID and replaced the object while every page table installed under it
    -- kept its page — live leaf descriptors included — and its install record,
    -- which then read as stale (`pageTableInstallLive`).  `pageTableMap`
    -- then reinstalled a stale table without zeroing it (since WS-SX SX53.3
    -- part 1 it refuses a recorded table, as seL4's `capPTIsMapped` does),
    -- so a holder of a `.retype`
    -- right on a root could retype it, let the frames its tables still
    -- translate be reset and recarved to another thread, carve a new root and
    -- reinstall the old table: a hardware walk to that thread's page, writable,
    -- with nothing mapped in the model.  No ASID invalidation was recorded
    -- either, so the freed ASID's stale TLB entries met the next root carved
    -- under it.  The delete of a root's last capability is the path that
    -- retires it — the root leaves the store with its mappings and its ASID is
    -- released behind an acknowledged invalidation round (`retireMemoryObject`)
    -- — so a root goes back where it came from, as every other memory-backed
    -- kind does.
    .error .revocationRequired
  | .asidPool _ =>
    -- **WS-SX SX53.2 part 8: nor can an ASID pool**, now an object of its own:
    -- the pool table's slot names it, and every root bound through it reads
    -- its array, so replacing it in place would unbind those roots with no
    -- invalidation recorded.  A pool goes back where it came from, through its
    -- untyped, as every other memory-backed kind does.
    .error .revocationRequired
  | _ => .ok st

/-- **WS-OD OD5.4 / `v0.35.4`: a Reply that is a reply-stack frame cannot be
retyped.**

The guard, stated: a Reply that is not free — a caller still blocked on it, or a
stack link in either direction — is in use, so destroying it would strand that
caller or leave a stack naming a slot the retype has replaced.
`.revocationRequired` is the error this path already uses for "clear this
precondition first", and it reads correctly here as "let the outstanding call
chain unwind, or cancel it, before freeing the Reply". -/
theorem lifecyclePreRetypeCleanup_reply_refuses_live_stack_frame
    (st : SystemState) (target : SeLe4n.ObjId) (r : Reply) (newObj : KernelObject)
    (hNotFree : r.isFree = false) :
    lifecyclePreRetypeCleanup st target (.reply r) newObj = .error .revocationRequired := by
  unfold lifecyclePreRetypeCleanup
  simp only [hNotFree, Bool.not_false, Bool.true_or, ite_true]

/-- The linked forms of the guard: a `prev` link alone, or a `next` link alone,
each refuses the retype. -/
theorem lifecyclePreRetypeCleanup_reply_refuses_prev_link
    (st : SystemState) (target : SeLe4n.ObjId) (r : Reply) (newObj : KernelObject)
    (hPrev : r.prev.isSome = true) :
    lifecyclePreRetypeCleanup st target (.reply r) newObj = .error .revocationRequired :=
  lifecyclePreRetypeCleanup_reply_refuses_live_stack_frame st target r newObj (by
    unfold Reply.isFree
    cases hp : r.prev with
    | none => rw [hp] at hPrev; cases hPrev
    | some _ => simp)

theorem lifecyclePreRetypeCleanup_reply_refuses_next_link
    (st : SystemState) (target : SeLe4n.ObjId) (r : Reply) (newObj : KernelObject)
    (hNext : r.next.isSome = true) :
    lifecyclePreRetypeCleanup st target (.reply r) newObj = .error .revocationRequired :=
  lifecyclePreRetypeCleanup_reply_refuses_live_stack_frame st target r newObj (by
    unfold Reply.isFree
    cases hn : r.next with
    | none => rw [hn] at hNext; cases hNext
    | some _ => simp)

/-- **WS-OD OD5.4: a scheduling context that heads a reply stack cannot be
retyped either.**

The dual of the Reply guard: `donatedContextResolves` requires every Reply naming
a context to resolve, and `headHoldsWholeChain`'s completeness clause makes
`scReply = none` exactly "no Reply names this context".  So `scReply.isSome` is
the `O(1)` test for "frames still point here", and destroying such a context is
refused rather than repaired. -/
theorem lifecyclePreRetypeCleanup_schedContext_refuses_stack_head
    (st : SystemState) (target : SeLe4n.ObjId) (sc : SchedContext) (newObj : KernelObject)
    (hHead : sc.scReply.isSome = true) :
    lifecyclePreRetypeCleanup st target (.schedContext sc) newObj
      = .error .revocationRequired := by
  unfold lifecyclePreRetypeCleanup
  simp only [hHead, ite_true]

/-- AN4-G.2 (LIF-M02) — **named `lifecycleCleanupPipeline` wrapper** over
`lifecyclePreRetypeCleanup`. The companion `RetypeTarget` subtype
(AN4-F.4, defined in `Capability/Invariant/Defs.lean`) requires callers
to carry the `cleanupHookDischarged` witness; under WS-RC R4.B that
witness now demands a `ScrubToken` produced by a successful invocation
of this very pipeline (see `ScrubToken.fromCleanup`). External
discharge of the predicate by re-deriving observable post-state facts
alone is structurally impossible. The wrapper composes the three
per-step primitives:

1. `cancelDonationArmOnCore` (unbind the TCB's context before destroying it)
2. `cleanupTcbReferences` (scheduler + IPC reference scrub)
3. `detachCNodeSlots` (CDT slot-level detachment)

into a single named entry-point so consumers can reference the pipeline by
name rather than enumerating its steps. The per-step helpers remain public
because proof-chain callers (preservation theorems, cross-subsystem
bridge lemmas) reason about each step individually; the wrapper is a
**pure alias** for documentation consolidation. -/
noncomputable def lifecycleCleanupPipeline (st : SystemState) (target : SeLe4n.ObjId)
    (currentObj newObj : KernelObject) : Except KernelError SystemState :=
  lifecyclePreRetypeCleanup st target currentObj newObj

/-- AN4-G.2 (LIF-M02): The named wrapper is definitionally equal to
`lifecyclePreRetypeCleanup`. Use when proof contexts destructure the
wrapper by `unfold`. -/
@[simp] theorem lifecycleCleanupPipeline_eq
    (st : SystemState) (target : SeLe4n.ObjId) (currentObj newObj : KernelObject) :
    lifecycleCleanupPipeline st target currentObj newObj
      = lifecyclePreRetypeCleanup st target currentObj newObj := rfl

/-- Pre-retype cleanup only removes elements from the flat list, never adds. -/
theorem cleanupTcbReferences_flat_subset
    (st : SystemState) (tid x : SeLe4n.ThreadId)
    (h : x ∈ ((cleanupTcbReferences st tid).scheduler.runQueueOnCore bootCoreId).toList) :
    x ∈ (st.scheduler.runQueueOnCore bootCoreId).toList := by
  unfold cleanupTcbReferences at h
  rw [removeFromNotificationWaitQueue_scheduler_eq] at h
  rw [removeFromEndpointWaitQueue_scheduler_eq] at h
  exact removeRunnableFromAllCores_toList_subset st tid x bootCoreId h

/-- CDT cleanup preserves the scheduler. -/
theorem detachCNodeSlots_scheduler_eq
    (st : SystemState) (cnodeId : SeLe4n.ObjId) (cn : CNode) :
    (detachCNodeSlots st cnodeId cn).scheduler = st.scheduler := by
  obtain ⟨_, h⟩ := detachCNodeSlots_shape st cnodeId cn; rw [h.fields]

/-- WS-SM SM8.B.2: CDT cleanup writes no register bank. -/
theorem detachCNodeSlots_machine_eq
    (st : SystemState) (cnodeId : SeLe4n.ObjId) (cn : CNode) :
    (detachCNodeSlots st cnodeId cn).machine = st.machine := by
  obtain ⟨_, h⟩ := detachCNodeSlots_shape st cnodeId cn; rw [h.fields]

/-- WS-SM SM7.B: CDT cleanup is CDT-only — the TLB-shootdown state is
framed. -/
theorem detachCNodeSlots_tlbShootdown_eq
    (st : SystemState) (cnodeId : SeLe4n.ObjId) (cn : CNode) :
    (detachCNodeSlots st cnodeId cn).tlbShootdown = st.tlbShootdown := by
  obtain ⟨_, h⟩ := detachCNodeSlots_shape st cnodeId cn; rw [h.fields]

/-- Cleanup preserves the scheduler state. -/
theorem cleanupTcbReferences_scheduler_eq_removeRunnableFromAllCores
    (st : SystemState) (tid : SeLe4n.ThreadId) :
    (cleanupTcbReferences st tid).scheduler
      = (removeRunnableFromAllCores st tid).scheduler := by
  unfold cleanupTcbReferences
  rw [removeFromNotificationWaitQueue_scheduler_eq]
  exact removeFromEndpointWaitQueue_scheduler_eq (removeRunnableFromAllCores st tid) tid

/-- **WS-SM SM8.B (PR #861 review round 40): the destroyed-remote-current case
is unreachable.**

A separate finding asked for a `.reschedule` SGI when a retype destroys a TCB
that is current on a **remote** core: the sweep clears that core's slot, the
object then stops being a TCB, and `crossCoreSgiBody` — which opens by matching
the post-state object against a TCB — re-derives nothing, leaving the remote
processor running scrubbed storage.

The round-39 guard closes it by construction rather than by adding a rule: the
cleanup rejects a target current on **any** core, so no retype ever reaches a
state in which a remote core's current slot held the destroyed thread.  Stated
as a theorem because "unreachable" is exactly the kind of claim that rots — if
the guard is ever narrowed to the executing core, this stops compiling. -/
theorem lifecyclePreRetypeCleanup_rejects_current_anywhere
    (st : SystemState) (target : SeLe4n.ObjId) (tcb : TCB) (newObj : KernelObject)
    (c : SeLe4n.Kernel.Concurrency.CoreId)
    (hCur : st.scheduler.currentOnCore c = some tcb.tid) :
    lifecyclePreRetypeCleanup st target (.tcb tcb) newObj = .error .revocationRequired := by
  unfold lifecyclePreRetypeCleanup
  simp only []
  rw [ite_eq_left (by simp [threadHeldOnSomeCore, (threadCurrentOnSomeCore_iff st tcb.tid).mpr ⟨c, hCur⟩])]

/-- WS-SM SM8.B.2: the TCB reference scrub writes no register bank.

The `machine` companion of `cleanupTcbReferences_scheduler_eq_removeRunnableFromAllCores`.
Note the asymmetry, which is the whole point of the pair: the sweep *does* write
scheduler slots (on the cores the thread occupied) and writes `machine` on none,
so the retype's write set is bounded by the former while the latter contributes
nothing. -/
theorem cleanupTcbReferences_machine_eq
    (st : SystemState) (tid : SeLe4n.ThreadId) :
    (cleanupTcbReferences st tid).machine = st.machine := by
  unfold cleanupTcbReferences
  rw [removeFromNotificationWaitQueue_machine_eq,
      removeFromEndpointWaitQueue_machine_eq, removeRunnableFromAllCores_machine]

/-- Pre-retype cleanup flat list subset: any element in the post-cleanup flat
    list was in the pre-cleanup flat list. AJ1-A (M-14): conditional on `.ok`. -/
theorem lifecyclePreRetypeCleanup_flat_subset
    (st stClean : SystemState) (target : SeLe4n.ObjId)
    (currentObj newObj : KernelObject) (x : SeLe4n.ThreadId)
    (hOk : lifecyclePreRetypeCleanup st target currentObj newObj = .ok stClean)
    (h : x ∈ (stClean.scheduler.runQueueOnCore bootCoreId).toList) :
    x ∈ (st.scheduler.runQueueOnCore bootCoreId).toList := by
  cases currentObj with
  | tcb tcb =>
    -- Unfold with known currentObj = .tcb tcb
    simp only [lifecyclePreRetypeCleanup] at hOk
    -- Round 39: the running-target rejection is vacuous on the `.ok` path.
    rw [ite_eq_right (by
      intro hRun
      rw [ite_eq_left hRun] at hOk
      exact absurd hOk (by simp))] at hOk
    -- The inner match is the reservation arm; the outer match dispatches on
    -- its result.
    cases hArm : cancelDonationArmOnCore st tcb.tid tcb with
    | error e => rw [hArm] at hOk; contradiction
    | ok stArm =>
      rw [hArm] at hOk
      -- `v0.35.164`: the arm may purge or migrate a replenish queue, never a run
      -- queue (`cancelDonationArmOnCore_runQueue_current_eq`), which is all the
      -- boot-core flat list below reads.
      have hArmRQ : stArm.scheduler.runQueueOnCore bootCoreId
          = st.scheduler.runQueueOnCore bootCoreId :=
        (cancelDonationArmOnCore_runQueue_current_eq st stArm tcb.tid tcb bootCoreId hArm).1
      -- PR #822 review: with the reservation ended, the final `.tcb` arm rejects a
      -- TCB still holding a reply link (`.error`, vacuous on `.ok`); reduce the
      -- reject-`if` away on the `.ok` path and finish the cleanup-identity proof.
      simp only [] at hOk
      have hRO : tcb.replyObject.isSome = false := by
        cases hr : tcb.replyObject.isSome with
        | false => rfl
        | true => rw [ite_eq_left hr] at hOk; exact absurd hOk (by simp)
      rw [ite_eq_right (by simp only [hRO]; exact Bool.false_ne_true)] at hOk
      injection hOk with hOk; subst hOk
      rw [detachTcbSlots_scheduler_eq, SystemState.cancelYieldTo_scheduler,
        cleanupTcbReferences_scheduler_eq_removeRunnableFromAllCores] at h
      -- Take the sweep off first (it handles its own per-core guard), then
      -- collapse the run-queue-preserving prefix.
      have hSub := removeRunnableFromAllCores_toList_subset _ tcb.tid x bootCoreId h
      rw [SystemState.completeHeldYield_scheduler, hArmRQ] at hSub
      exact hSub
  | cnode cn =>
    simp only [lifecyclePreRetypeCleanup] at hOk
    -- The guard rejects (vacuous on the `.ok` path); past it the state is the
    -- detached one, whose scheduler is framed.
    split at hOk
    · exact absurd hOk (by simp)
    · injection hOk with hOk; subst hOk
      have hSched := detachCNodeSlots_scheduler_eq st target cn
      rw [show ((detachCNodeSlots st target cn).scheduler.runQueueOnCore bootCoreId).toList =
            (st.scheduler.runQueueOnCore bootCoreId).toList from by rw [hSched]] at h
      exact h
  | endpoint _ =>
    simp only [lifecyclePreRetypeCleanup] at hOk
    injection hOk with hOk; subst hOk; exact h
  | notification _ =>
    simp only [lifecyclePreRetypeCleanup] at hOk
    injection hOk with hOk; subst hOk; exact h
  | untyped _ | vspaceRoot _ =>
    -- `v0.36.35`: a VSpace root is refused too (vacuous on `.ok`).
    -- WS-BP BP7.1 slice 4: an untyped target is refused (vacuous on `.ok`).
    simp [lifecyclePreRetypeCleanup] at hOk
  | schedContext _ =>
    -- WS-OD OD5.4: a context that heads a reply stack errors (vacuous on `.ok`).
    -- `v0.35.165`: one that heads none releases the binding it still holds, and
    -- that step writes one TCB, one core's replenish queue and the index — no
    -- run queue on any core (`releaseSchedContextBinding_runQueueOnCore`).
    simp only [lifecyclePreRetypeCleanup] at hOk
    split at hOk
    · cases hOk
    · injection hOk with hOk; subst hOk
      rw [SystemState.completeYieldFrom_scheduler, releaseSchedContextBinding_runQueueOnCore] at h
      exact h
  | reply r =>
    -- WS-SM SM6.D (PR #822 review): an in-use reply errors (vacuous on `.ok`);
    -- a free reply is a scheduler-identity cleanup like the kinds above.
    simp only [lifecyclePreRetypeCleanup] at hOk
    split at hOk
    · cases hOk
    · injection hOk with hOk; subst hOk; exact h
  | frame _ | pageTable _ | asidPool _ =>
    -- WS-BP BP7.1: a frame target is refused (vacuous on `.ok`).
    simp [lifecyclePreRetypeCleanup] at hOk

/-- WS-SM SM7.B: the pre-retype cleanup pipeline never touches the
TLB-shootdown state — every step (the reservation arm: an unbind or a
migrating return, since `v0.35.164`; the TCB reference scrub, endpoint
service detachment, CDT slot detachment, reply/TCB in-use rejects) is an
objects/scheduler/CDT/registry-level mutation.  The `pendingBounded` bundle-carriage link for
the SM7.B.11 retype-with-shootdown wrapper; mirrors the case structure
of `lifecyclePreRetypeCleanup_flat_subset`. -/
theorem lifecyclePreRetypeCleanup_tlbShootdown_eq
    (st stClean : SystemState) (target : SeLe4n.ObjId)
    (currentObj newObj : KernelObject)
    (hOk : lifecyclePreRetypeCleanup st target currentObj newObj = .ok stClean) :
    stClean.tlbShootdown = st.tlbShootdown := by
  cases currentObj with
  | tcb tcb =>
    simp only [lifecyclePreRetypeCleanup] at hOk
    -- Round 39: the running-target rejection is vacuous on the `.ok` path.
    rw [ite_eq_right (by
      intro hRun
      rw [ite_eq_left hRun] at hOk
      exact absurd hOk (by simp))] at hOk
    cases hArm : cancelDonationArmOnCore st tcb.tid tcb with
    | error e => rw [hArm] at hOk; contradiction
    | ok stArm =>
      rw [hArm] at hOk
      have hArmShoot : stArm.tlbShootdown = st.tlbShootdown :=
        cancelDonationArmOnCore_tlbShootdown_eq st stArm tcb.tid tcb hArm
      simp only [] at hOk
      have hRO : tcb.replyObject.isSome = false := by
        cases hr : tcb.replyObject.isSome with
        | false => rfl
        | true => rw [ite_eq_left hr] at hOk; exact absurd hOk (by simp)
      rw [ite_eq_right (by simp only [hRO]; exact Bool.false_ne_true)] at hOk
      rw [← Except.ok.inj hOk, detachTcbSlots_tlbShootdown_eq,
        SystemState.cancelYieldTo_tlbShootdown, cleanupTcbReferences_tlbShootdown_eq,
        SystemState.completeHeldYield_tlbShootdown]
      exact hArmShoot
  | cnode cn =>
    simp only [lifecyclePreRetypeCleanup] at hOk
    -- Same shape as the scheduler frame: the guards' reject is vacuous here,
    -- and the detach frames the shootdown state.
    split at hOk
    · exact absurd hOk (by simp)
    · injection hOk with hOk; subst hOk
      exact detachCNodeSlots_tlbShootdown_eq st target cn
  | endpoint _ =>
    simp only [lifecyclePreRetypeCleanup] at hOk
    injection hOk with hOk; subst hOk; rfl
  | notification _ =>
    simp only [lifecyclePreRetypeCleanup] at hOk
    injection hOk with hOk; subst hOk; rfl
  | untyped _ | vspaceRoot _ =>
    -- `v0.36.35`: a VSpace root is refused too (vacuous on `.ok`).
    simp [lifecyclePreRetypeCleanup] at hOk
  | schedContext _ =>
    -- WS-OD OD5.4: the stack-head refusal is vacuous on `.ok`.  `v0.35.165`: the
    -- binding release is shootdown-silent (`releaseSchedContextBinding_tlbShootdown`).
    simp only [lifecyclePreRetypeCleanup] at hOk
    split at hOk
    · cases hOk
    · injection hOk with hOk; subst hOk
      rw [SystemState.completeYieldFrom_tlbShootdown]
      exact releaseSchedContextBinding_tlbShootdown _ _ _
  | reply r =>
    simp only [lifecyclePreRetypeCleanup] at hOk
    split at hOk
    · cases hOk
    · injection hOk with hOk; subst hOk; rfl
  | frame _ | pageTable _ | asidPool _ =>
    simp [lifecyclePreRetypeCleanup] at hOk

-- ============================================================================
-- WS-RR RR7.22 (residual)  The endpoint sweep, characterised per key
-- ============================================================================
--
-- `removeFromEndpointWaitQueue` is a fold over the *whole* object store, and
-- the fact its consumers need — "afterwards no endpoint still names the swept
-- thread at a queue boundary" — is not a fold invariant: it is false of the
-- accumulator at every key the fold has not reached.  It is a **pointwise**
-- fact, and `RHTable.fold_pointwise` is the lemma that establishes one.
--
-- Naming the fold body is what lets a proof quantify over it.  The equation
-- below is `rfl`, so the copy cannot drift: a change to the operation's body
-- that this one does not mirror fails to elaborate rather than silently
-- leaving the characterisation about a program the kernel no longer runs.

section EndpointSweep


-- The precise per-key readings of the two neighbour patches: what the splice
-- installs at each key it touches, and what it leaves at every key it does not.
-- These are what the queue-shape conjuncts read; the `tcbQueueLinkRewrite`
-- backward frame above is what every *other* conjunct reads.

end EndpointSweep

-- ============================================================================
-- WS-ZA ZA4.5: the donation arms as run-queue agreement stages
-- ============================================================================

/-- The replenishment migration writes two release queues and the contexts'
release fields: nothing the run-queue agreement reads. -/
theorem migrateSchedContextReplenishment_runQueueStage (st : SystemState)
    (scId : SeLe4n.SchedContextId) (fromCore toCore : SeLe4n.Kernel.Concurrency.CoreId) :
    SystemState.RunQueueStage st (migrateSchedContextReplenishment st scId fromCore toCore) :=
  .of_releaseOnlyWrite (migrateSchedContextReplenishment_releaseOnlyWrite st scId fromCore toCore)
    (migrateSchedContextReplenishment_agree st scId fromCore toCore)
    (migrateSchedContextReplenishment_preserves_objects_invExt st scId fromCore toCore)
    (fun _ h => migrateSchedContextReplenishment_refined h scId fromCore toCore)
    (fun _ _ h s => migrateSchedContextReplenishment_refillsSoundExcept h scId fromCore toCore s)

/-- The donation hand-back rebinds a context and two threads' bindings: no run
queue, no placement field.  WS-ZA ZA6.33: a frame off the returned context,
whose refill rule reads its holder. -/
theorem returnDonatedSchedContext_runQueueFrameStage {st st' : SystemState}
    {serverTid : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId}
    {originalOwner : SeLe4n.ThreadId} {newOwner? : Option SeLe4n.ThreadId}
    (h : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st') :
    SystemState.RunQueueFrameStage (· = scId) st st' :=
  have hS := returnDonatedSchedContext_scheduler_eq st st' serverTid scId originalOwner
    newOwner? h
  SystemState.RunQueueFrameStage.of_placement
    (fun hInv => returnDonatedSchedContext_preserves_objects_invExt st st' serverTid scId
      originalOwner hInv newOwner? h)
    (by rw [hS]) (by rw [hS])
    (fun hInv x => returnDonatedSchedContext_getTcb?_placement_eq st st' serverTid scId
      originalOwner hInv newOwner? h x)
    (fun hInv => SystemState.StateMono.of_stateFields
      (returnDonatedSchedContext_getTcb?_stateFields_eq st st' serverTid scId originalOwner
        hInv newOwner? h))
    (fun hInv => returnDonatedSchedContext_releaseStateAgree hInv h)
    (fun hInv => returnDonatedSchedContext_refillsKeptOff hInv h)
    (fun hInv => returnDonatedSchedContext_yieldLinksKept hInv h)
    (fun hInv => returnDonatedSchedContext_notificationLinksKept hInv h)
    (by rw [hS])
    (by rw [returnDonatedSchedContext_machine_eq st st' serverTid scId originalOwner newOwner? h])

/-- WS-ZA ZA6.33: the returned context before and after: bound to the server,
then to the original owner, its refills kept. -/
theorem returnDonatedSchedContext_rebinds {st st' : SystemState}
    {serverTid : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId}
    {originalOwner : SeLe4n.ThreadId} {newOwner? : Option SeLe4n.ThreadId}
    (hObjInv : st.objects.invExt)
    (h : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st') :
    ∃ b a, st.getSchedContext? scId = some b ∧ b.boundThread = some serverTid ∧
      st'.getSchedContext? scId = some a ∧ a.boundThread = some originalOwner ∧
      a.refillsView = b.refillsView := by
  obtain ⟨sc, head?, hSc, hSc'⟩ := returnDonatedSchedContext_post_getSchedContext? st st'
    serverTid scId originalOwner hObjInv newOwner? h
  obtain ⟨sc0, hSc0, hB⟩ := returnDonatedSchedContext_ok_implies_sc_bound st st' serverTid
    scId originalOwner newOwner? h
  rw [hSc] at hSc0; cases hSc0
  have hR := returnDonatedSchedContext_ok_recipient_not_reserved st st' serverTid scId
    originalOwner newOwner? h
  refine ⟨sc, _, hSc, hB, hSc', ?_, rfl⟩
  show SeLe4n.ThreadId.ofLinkCode (SeLe4n.ThreadId.linkCode (some originalOwner)) = some originalOwner
  exact SeLe4n.ThreadId.ofLinkCode_linkCode _ fun e => hR (by cases Option.some.inj e; rfl)

/-- The hand-back from a server that is not suspended is a stage: the context's
holder is not suspended after unless it was not before
(`refillsSoundExcept_rebind`).  seL4's reply from the running server. -/
theorem returnDonatedSchedContext_runQueueStage {st st' : SystemState}
    {serverTid : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId}
    {originalOwner : SeLe4n.ThreadId} {newOwner? : Option SeLe4n.ThreadId}
    (hA : st.activeAt serverTid)
    (h : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st') :
    SystemState.RunQueueStage st st' :=
  (returnDonatedSchedContext_runQueueFrameStage h).withRefills
    fun S _ hInv _ _ _ hQ' hSnd _ => by
      obtain ⟨b, a, hb, hbB, ha, haB, hv⟩ := returnDonatedSchedContext_rebinds hInv h
      refine SystemState.refillsSoundExcept_rebind (returnDonatedSchedContext_refillsKeptOff hInv h)
        hQ' (fun c => by
          unfold SchedulerState.replenishQueueOnCore
          rw [returnDonatedSchedContext_scheduler_eq st st' serverTid scId originalOwner
            newOwner? h]) ha hb hv (by rw [haB]; rfl) (fun _ => ?_) hSnd
      obtain ⟨x, hx, hX⟩ := hA
      unfold SystemState.holderActive
      rw [hbB]
      simp only [hx, Option.any_some, bne_iff_ne, ne_eq]
      exact hX

theorem returnDonatedSchedContextResolved_runQueueStage {st st' : SystemState}
    {serverTid : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId}
    {originalOwner : SeLe4n.ThreadId} (hA : st.activeAt serverTid)
    (h : returnDonatedSchedContextResolved st serverTid scId originalOwner = .ok st') :
    SystemState.RunQueueStage st st' :=
  let ⟨_, _, hPop⟩ := returnDonatedSchedContextResolved_ok_decompose h
  returnDonatedSchedContext_runQueueStage hA hPop

/-- **The donation-stack head pop is a run-queue stage**: at most two replies
stored over replies. -/
theorem storeDonationHeadPop_runQueueStage {st st' : SystemState} {scId : SeLe4n.SchedContextId}
    {head? : Option StackFrame}
    (h : storeDonationHeadPop scId head? st = .ok st') : SystemState.RunQueueStage st st' := by
  rcases storeDonationHeadPop_cases h with ⟨_, rfl⟩ | ⟨rid, rh, s1, _, hClear, hReHead⟩
  · exact .refl _
  · have f1 : SystemState.RunQueueStage st s1 := by
      rcases storeDonationHeadClear_cases hClear with rfl | ⟨rid0, r0, _, hRead, hS0⟩
      · exact .refl _
      · exact SystemState.RunQueueStage.storeObject_nonTcb hS0 hRead (fun _ e => by cases e)
          (fun _ e => by cases e)
    have f2 : SystemState.RunQueueStage s1 st' := by
      rcases storeReplyReHead_cases hReHead with rfl | ⟨below, b, _, hReadB, hS2⟩
      · exact .refl _
      · exact SystemState.RunQueueStage.storeObject_nonTcb hS2 hReadB (fun _ e => by cases e)
          (fun _ e => by cases e)
    exact f1.trans f2

/-- **The held pop is a run-queue stage**: the sever's two stores, then the
holder's binding codes, which no run-queue reading sees. -/
theorem keepDonatedSchedContext_runQueueStage {st st' : SystemState}
    {holder : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId} {newOwner? : Option SeLe4n.ThreadId}
    (h : keepDonatedSchedContext st holder scId newOwner? = .ok st') : SystemState.RunQueueStage st st' := by
  obtain ⟨_, _, ht, _, s2, hSc, -, -, -, hS1, hS2, hL, hS3⟩ := keepDonatedSchedContext_ok_storeChain h
  have hO2 : s2.objects[holder.toObjId]? = some (.tcb ht) := lookupTcb_some_objects s2 holder ht hL
  exact ((SystemState.RunQueueStage.storeObject_nonTcb hS1 hSc (fun _ e => by cases e)
    (fun _ e => by cases e)).trans (storeDonationHeadPop_runQueueStage hS2)).trans
    (SystemState.RunQueueStage.storeObject_tcb hS3 hO2 (fun _ => rfl))

/-- The resolved held pop is a run-queue stage. -/
theorem keepDonatedSchedContextResolved_runQueueStage {st st' : SystemState}
    {holder : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId}
    (h : keepDonatedSchedContextResolved st holder scId = .ok st') : SystemState.RunQueueStage st st' :=
  keepDonatedSchedContextResolved_lift h fun _ _ hP => keepDonatedSchedContext_runQueueStage hP

theorem returnDonatedSchedContextResolved_runQueueFrameStage {st st' : SystemState}
    {serverTid : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId}
    {originalOwner : SeLe4n.ThreadId}
    (h : returnDonatedSchedContextResolved st serverTid scId originalOwner = .ok st') :
    SystemState.RunQueueFrameStage (· = scId) st st' :=
  let ⟨_, _, hPop⟩ := returnDonatedSchedContextResolved_ok_decompose h
  returnDonatedSchedContext_runQueueFrameStage hPop

/-- WS-ZA ZA6.33: the returned context is well formed after the hand-back when
it was before: the hand-back keeps its refills. -/
theorem returnDonatedSchedContextResolved_wellFormed {st st' : SystemState}
    {serverTid : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId}
    {originalOwner : SeLe4n.ThreadId} {S : SeLe4n.SchedContextId → Prop}
    (hInv : st.objects.invExt)
    (h : returnDonatedSchedContextResolved st serverTid scId originalOwner = .ok st')
    (hs : ¬ S scId) (hS : st.refillsSoundExcept S) :
    ∀ a, st'.getSchedContext? scId = some a → schedContextWellFormed a := by
  intro a ha
  obtain ⟨_, _, hPop⟩ := returnDonatedSchedContextResolved_ok_decompose h
  obtain ⟨b, a', hb, _, ha', _, hv⟩ := returnDonatedSchedContext_rebinds hInv hPop
  rw [ha'] at ha; cases ha
  exact schedContextWellFormed_of_refillsView hv (hS.1 scId b hs hb)

/-- The in-place unbind: a context write, two scheduler-side writes the
agreement does not read, the binding clear, and the key flags. -/
theorem cancelBoundDonationOnCore_runQueueStage {st st' : SystemState}
    {tid : SeLe4n.ThreadId} {tcb : TCB}
    (h : cancelBoundDonationOnCore st tid tcb = .ok st') :
    SystemState.RunQueueStage st st' := by
  unfold cancelBoundDonationOnCore at h
  split at h
  · rename_i scId _
    cases h
    have key : ∀ X : SystemState, SystemState.RunQueueStage st X →
        SystemState.RunQueueStage st (markKeyChangeFrom st
          (X.updateTcb tid fun tcb' => { tcb' with scBindingScCode := 0, scBindingOwnerCode := 0 }) tid) :=
      fun X hX => hX.trans ((SystemState.RunQueueStage.updateTcb X tid
        (f := fun tcb' => { tcb' with scBindingScCode := 0, scBindingOwnerCode := 0 }) (fun _ _ => rfl)).trans
        (markKeyChangeFrom_runQueueStage st _ tid))
    apply key
    have hU := SystemState.updateSchedContext_scheduler st scId
      (fun sc => { sc with boundThreadCode := 0, isActive := false })
    cases hG : st.getSchedContext? scId with
    | none =>
      rw [SystemState.updateSchedContext_eq_self_of_none hG]
      exact SchedContextOps.purgeReplenishment_runQueueStage _ _ (by rw [hG]; rfl)
    | some sc =>
      refine SchedContextOps.schedContextUnbind_stage_close hG rfl ?_ (fun hI a ha => ?_)
      · apply SystemState.RunQueueFrameStage.of_placement
        · exact fun hInv => SystemState.updateSchedContext_preserves_objects_invExt _ _ _ hInv
        · show (st.updateSchedContext scId _).scheduler.runQueue = _
          rw [hU]
        · show (st.updateSchedContext scId _).scheduler.runQueueEnds = _
          rw [hU]
        · intro hInv x
          exact congrArg (Option.map TCB.placement)
            (SystemState.updateSchedContext_getTcb? st scId _ hInv x)
        · exact fun hInv => SystemState.StateMono.of_getTcb
            (SystemState.updateSchedContext_getTcb? st scId _ hInv)
        · exact fun hInv => .updateSchedContext st scId _ hInv (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
        · exact fun hInv => .updateSchedContext st scId _ hInv
        · exact fun hInv => Kernel.YieldLinksKept.updateSchedContext st scId _ hInv (fun _ => rfl)
        · exact fun hInv => Kernel.NotificationLinksKept.updateSchedContext st scId _ hInv
        · show (st.updateSchedContext scId _).scheduler.currentCode = _
          rw [hU]
        · exact congrArg MachineState.residentCode (SystemState.updateSchedContext_machine st scId _)
      · rw [SystemState.updateSchedContext_getSchedContext?_self _ _ _ hI, hG] at ha
        cases ha; rfl
  · cases h

/-- WS-SX SX8: the donation cancel of a destroyed or retyped holder is the
in-place unbind on the owner-cleared record. -/
theorem cancelDonatedDonationOnCore_runQueueStage {st st' : SystemState}
    {tid : SeLe4n.ThreadId} {tcb : TCB}
    (h : cancelDonatedDonationOnCore st tid tcb = .ok st') :
    SystemState.RunQueueStage st st' :=
  let ⟨_, _, _, _, hB⟩ := cancelDonatedDonationOnCore_ok_view h
  cancelBoundDonationOnCore_runQueueStage hB

/-- The retype's donation arm: the identity, or the in-place unbind on either
binding. -/
theorem cancelDonationArmOnCore_runQueueStage {st st' : SystemState}
    {tid : SeLe4n.ThreadId} {tcb : TCB}
    (h : cancelDonationArmOnCore st tid tcb = .ok st') :
    SystemState.RunQueueStage st st' := by
  unfold cancelDonationArmOnCore at h
  split at h
  · cases h; exact .refl st
  · exact cancelBoundDonationOnCore_runQueueStage h
  · exact cancelDonatedDonationOnCore_runQueueStage h

/-- The in-place donation cancel moves no thread's run-queue core: a context
write, the binding clear and the key flags. -/
theorem cancelBoundDonationOnCore_runCoresAgree {st st' : SystemState}
    {tid : SeLe4n.ThreadId} {tcb : TCB}
    (hInv : st.objects.invExt) (h : cancelBoundDonationOnCore st tid tcb = .ok st') :
    SystemState.RunCoresAgree st' st := by
  unfold cancelBoundDonationOnCore at h
  split at h
  · rename_i scId _
    cases h
    have hInv1 := SystemState.updateSchedContext_preserves_objects_invExt st scId
      (fun sc => { sc with boundThreadCode := 0, isActive := false }) hInv
    refine SystemState.RunCoresAgree.trans
      (SystemState.RunCoresAgree.of_objects (markKeyChangeFrom_objects _ _ _)) ?_
    refine SystemState.RunCoresAgree.trans
      (SystemState.updateTcb_runCoreCode _ tid _ (by intro _; rfl)
        (SchedContextOps.purgeReplenishment_objects_invExt _ _ hInv1)) ?_
    exact SystemState.RunCoresAgree.trans
      (s2 := st.updateSchedContext scId
          (fun sc => { sc with boundThreadCode := 0, isActive := false }))
      (fun y => by rw [SchedContextOps.purgeReplenishment_getTcb?])
      (fun y => by rw [SystemState.updateSchedContext_getTcb? _ _ _ hInv])
  · cases h

/-- WS-SX SX8: the donation cancel moves no thread's run-queue core, as the
in-place unbind it is. -/
theorem cancelDonatedDonationOnCore_runCoresAgree {st st' : SystemState}
    {tid : SeLe4n.ThreadId} {tcb : TCB} (hInv : st.objects.invExt)
    (h : cancelDonatedDonationOnCore st tid tcb = .ok st') : SystemState.RunCoresAgree st' st :=
  let ⟨_, _, _, _, hB⟩ := cancelDonatedDonationOnCore_ok_view h
  cancelBoundDonationOnCore_runCoresAgree hInv hB

/-- The reservation arm moves no thread's run-queue core. -/
theorem cancelDonationArmOnCore_runCoresAgree {st st' : SystemState}
    {tid : SeLe4n.ThreadId} {tcb : TCB} (hInv : st.objects.invExt)
    (h : cancelDonationArmOnCore st tid tcb = .ok st') : SystemState.RunCoresAgree st' st := by
  unfold cancelDonationArmOnCore at h
  split at h
  · cases h; exact SystemState.RunCoresAgree.refl _
  · exact cancelBoundDonationOnCore_runCoresAgree hInv h
  · exact cancelDonatedDonationOnCore_runCoresAgree hInv h

end SeLe4n.Kernel
