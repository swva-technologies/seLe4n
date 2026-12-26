-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.CrossCore.Fault
import SeLe4n.Kernel.Architecture.PageTeardownClears
import SeLe4n.Kernel.Architecture.AsidPoolAssign

/-!
# The records every kernel entry carries, and the frame that keeps them

WS-ZA ZA6.37.  Two invariants describe records the kernel keeps beside the
objects they relate, and each reads a small view of the store:

* the fault records (`SystemState.faultRecordParked`: a thread carrying a fault
  is fault-blocked or `.Inactive`) read every TCB's IPC state, thread state and
  whether it carries a fault;
* the address-space records (`teardownWellFormed`: the object and ASID tables
  well formed and the VSpace bundle) read the ASID table, the ASID pool objects
  and the VSpace roots;
* the physical-address width the machine reports stays within the 48-bit bound
  the VSpace bundle's address check assumes
  (`SystemState.physicalAddressWidthWithinBound`), so a map checked against the
  machine's own width keeps the bundle.

`SystemState.kernelRecordsSound` is the three together.  A step that keeps every
slot's record view (`recordViewOf`), the ASID table and the machine's
physical-address width keeps it
(`RecordsFrame.preserves`), whatever else it writes: a CNode, an endpoint, a
notification, a scheduling context, a register file, a run-queue link, the
scheduler record.  The steps that write a view — the IPC arms, the cancellations,
the suspend and resume, the fault delivery, the retype, the VSpace writes and the
teardown — keep it by their own theorems, and a kernel entry chains the two
kinds as a `RecordsStage`.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================
-- §1  The views
-- ============================================================================

/-- What the carried records read of one TCB: its IPC state, its
thread state, whether it carries a fault, and its four wait-ring links, which
the queue label facts read beside the IPC state (the links as their scalar
codes; one ring pair serves the endpoints and the notifications alike). -/
structure TcbRecordView where
  ipc : ThreadIpcState
  state : ThreadState
  faulted : Bool
  waitPrev : UInt64
  waitNext : UInt64
  runLeadPrev : UInt64
  runLeadNext : UInt64

/-- A TCB's record view. -/
noncomputable def _root_.SeLe4n.Model.TCB.recordView (t : TCB) : TcbRecordView :=
  ⟨t.ipcState, t.threadState, t.pendingFault.isSome, t.ringHeld.waitPrevCode,
    t.ringHeld.waitNextCode, t.runLeadPrevCode, t.runLeadNextCode⟩

/-- A TCB's record view is read off its IPC state, thread state, fault flag,
shared pair, run core and run-leader pair. -/
theorem _root_.SeLe4n.Model.TCB.recordView_eq_of_fields {t t' : TCB}
    (hI : t.ipcState = t'.ipcState) (hS : t.threadState = t'.threadState)
    (hF : t.pendingFault.isSome = t'.pendingFault.isSome) (hP : t.waitPrevWord = t'.waitPrevWord)
    (hN : t.waitNextWord = t'.waitNextWord) (hC : t.runCoreCode = t'.runCoreCode)
    (hLp : t.runLeadPrevWord = t'.runLeadPrevWord) (hLn : t.runLeadNextWord = t'.runLeadNextWord) :
    t.recordView = t'.recordView := by
  unfold TCB.recordView TCB.ringHeld
  simp only [TCB.waitPrevCode, TCB.waitNextCode, TCB.runLeadPrevCode, TCB.runLeadNextCode,
    hI, hS, hF, hP, hN, hC, hLp, hLn]

/-- Two TCBs equal under a rewrite of fields the record view does not read
have one record view. -/
theorem _root_.SeLe4n.Model.TCB.recordView_eq_of_erasure {t t' : TCB} (g : TCB → TCB)
    (h : g t = g t')
    (hg : ∀ u, (g u).ipcState = u.ipcState ∧ (g u).threadState = u.threadState ∧
      (g u).pendingFault = u.pendingFault ∧ (g u).waitPrevWord = u.waitPrevWord ∧
      (g u).waitNextWord = u.waitNextWord ∧ (g u).runCoreCode = u.runCoreCode ∧
      (g u).runLeadPrevWord = u.runLeadPrevWord ∧ (g u).runLeadNextWord = u.runLeadNextWord) :
    t.recordView = t'.recordView := by
  obtain ⟨i1, s1, f1, p1, n1, c1, l1, m1⟩ := hg t
  obtain ⟨i2, s2, f2, p2, n2, c2, l2, m2⟩ := hg t'
  refine TCB.recordView_eq_of_fields ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← i1, ← i2, h]
  · rw [← s1, ← s2, h]
  · rw [← f1, ← f2, h]
  · rw [← p1, ← p2, h]
  · rw [← n1, ← n2, h]
  · rw [← c1, ← c2, h]
  · rw [← l1, ← l2, h]
  · rw [← m1, ← m2, h]

/-- What the address-space records read of one VSpace root: its ASID, its
translations, its mapping epochs, whether it owns a table page and its
top-level entries (the root's half
of `KernelObject.mappingView`). -/
abbrev RootView :=
  SeLe4n.ASID × SeLe4n.GhostMap SeLe4n.VAddr (SeLe4n.PAddr × PagePermissions) ×
    SeLe4n.GhostMap SeLe4n.VAddr UInt64 × Bool × TableEntries

/-- A slot's address-space view: a root's `RootView`, nothing of any other object. -/
noncomputable def rootViewOf (o : Option KernelObject) : Option RootView :=
  o.bind fun x => x.mappingView.1

/-- What the carried records read of one notification: its bound thread and its
wait ring's head word, as their scalar codes (the fields notification label
coherence reads). -/
abbrev NtfnRecordView := UInt64 × UInt64

/-- A notification's record view. -/
noncomputable def _root_.SeLe4n.Model.Notification.recordView (n : Notification) : NtfnRecordView :=
  (n.boundTCBCode, n.waitHeadCode)

/-- What the carried records read of one endpoint: its first waiter's link word
(the queue end the endpoint queue's labels read). -/
abbrev EndpointRecordView := UInt64

/-- An endpoint's record view. -/
noncomputable def _root_.SeLe4n.Model.Endpoint.recordView (e : Endpoint) : EndpointRecordView :=
  e.waitHeadCode

/-- What the carried records read of one object slot, by its kind. -/
abbrev RecordView := TcbRecordView ⊕ RootView ⊕ NtfnRecordView ⊕ EndpointRecordView ⊕ AsidPool

/-- What the carried records read of one object slot: a TCB's record view, a
VSpace root's address-space view, a notification's record view, an
endpoint's, or an ASID pool object whole (WS-SX SX53.2 part 8: the lookup reads the pool's
entries); nothing of any other object. -/
noncomputable def recordViewOf : Option KernelObject → Option RecordView
  | some (.tcb t) => some (.inl t.recordView)
  | some (.vspaceRoot r) => some (.inr (.inl (r.asid, r.mappings, r.mappingEpochs, r.tableBased, r.topEntries)))
  | some (.notification n) => some (.inr (.inr (.inl n.recordView)))
  | some (.endpoint e) => some (.inr (.inr (.inr (.inl e.recordView))))
  | some (.asidPool p) => some (.inr (.inr (.inr (.inr p))))
  | _ => none

@[simp] theorem recordViewOf_tcb (t : TCB) :
    recordViewOf (some (.tcb t)) = some (.inl t.recordView) := rfl

@[simp] theorem recordViewOf_vspaceRoot (r : VSpaceRoot) :
    recordViewOf (some (.vspaceRoot r)) = some (.inr (.inl (r.asid, r.mappings, r.mappingEpochs, r.tableBased, r.topEntries))) :=
  rfl

@[simp] theorem recordViewOf_notification (n : Notification) :
    recordViewOf (some (.notification n)) = some (.inr (.inr (.inl n.recordView))) := rfl

@[simp] theorem recordViewOf_endpoint (e : Endpoint) :
    recordViewOf (some (.endpoint e)) = some (.inr (.inr (.inr (.inl e.recordView)))) := rfl

@[simp] theorem recordViewOf_asidPool (p : AsidPool) :
    recordViewOf (some (.asidPool p)) = some (.inr (.inr (.inr (.inr p)))) := rfl

/-- WS-SX SX53.2 part 8: **the pool object at a slot is read off its record
view**, so a step that keeps every record view keeps every pool object. -/
theorem asidPoolAt?_of_views {st st' : SystemState}
    (hV : ∀ k : SeLe4n.ObjId, recordViewOf st'.objects[k]? = recordViewOf st.objects[k]?)
    (oid : SeLe4n.ObjId) : st'.asidPoolAt? oid = st.asidPoolAt? oid := by
  have h := hV oid
  unfold SystemState.asidPoolAt?
  revert h
  cases st'.objects[oid]? with
  | none =>
    cases st.objects[oid]? with
    | none => intro _; rfl
    | some y => cases y <;> simp [recordViewOf]
  | some x =>
    cases st.objects[oid]? with
    | none => cases x <;> simp [recordViewOf]
    | some y => cases x <;> cases y <;> simp [recordViewOf]

/-- The address-space half of a record view. -/
noncomputable def recordRootView? : RecordView → Option RootView
  | .inr (.inl r) => some r
  | _ => none

/-- The address-space view is read off the record view. -/
theorem rootViewOf_eq_bind (o : Option KernelObject) :
    rootViewOf o = (recordViewOf o).bind recordRootView? := by
  cases o with
  | none => rfl
  | some x => cases x <;> rfl

/-- A slot whose address-space view is `v` holds a root with that view. -/
theorem root_of_rootViewOf {o : Option KernelObject} {v : RootView} (h : rootViewOf o = some v) :
    ∃ r, o = some (.vspaceRoot r) ∧ (r.asid, r.mappings, r.mappingEpochs, r.tableBased, r.topEntries) = v := by
  cases o with
  | none => cases h
  | some x =>
    cases x <;> simp only [rootViewOf, Option.bind_some, KernelObject.mappingView,
      reduceCtorEq, Option.some.injEq] at h
    exact ⟨_, rfl, h⟩

/-- **A root of one store is a root of the other**, with the same ASID,
translations and epochs, when the two stores' address-space views agree. -/
theorem root_of_rootViews {a b : SystemState}
    (hV : ∀ k : SeLe4n.ObjId, rootViewOf b.objects[k]? = rootViewOf a.objects[k]?)
    {k : SeLe4n.ObjId} {r : VSpaceRoot} (h : a.objects[k]? = some (.vspaceRoot r)) :
    ∃ q, b.objects[k]? = some (.vspaceRoot q) ∧ q.asid = r.asid ∧ q.mappings = r.mappings ∧
      q.mappingEpochs = r.mappingEpochs := by
  have hk := hV k
  rw [h] at hk
  obtain ⟨q, hq, he⟩ := root_of_rootViewOf hk
  simp only [Prod.mk.injEq] at he
  exact ⟨q, hq, he.1, he.2.1, he.2.2.1⟩

/-- WS-SX SX53.2 part 3: **...and the same top-level
entries.** -/
theorem root_topEntries_of_rootViews {a b : SystemState}
    (hV : ∀ k : SeLe4n.ObjId, rootViewOf b.objects[k]? = rootViewOf a.objects[k]?)
    {k : SeLe4n.ObjId} {r : VSpaceRoot} (h : a.objects[k]? = some (.vspaceRoot r)) :
    ∃ q, b.objects[k]? = some (.vspaceRoot q) ∧ q.asid = r.asid ∧ q.topEntries = r.topEntries := by
  have hk := hV k
  rw [h] at hk
  obtain ⟨q, hq, he⟩ := root_of_rootViewOf hk
  simp only [Prod.mk.injEq] at he
  exact ⟨q, hq, he.1, he.2.2.2.2⟩

/-- **A step that keeps every ASID's binding and every root's address-space
view keeps the state well formed**: the VSpace bundle reads a root's ASID,
translations, epochs and top-level entries only, and it reads the pool table through `asidLookup` alone, so a step may put
a pool, which binds nothing, in a free slot of the table (WS-SX SX53.2 part 6;
part 8, `RecordsStage.asidControlMakePool`). -/
theorem teardownWellFormed_of_rootViews_lookup {st st' : SystemState}
    (hInv : st'.objects.invExt) (hA : st'.asidLookup = st.asidLookup)
    (hV : ∀ k : SeLe4n.ObjId, rootViewOf st'.objects[k]? = rootViewOf st.objects[k]?)
    (h : teardownWellFormed st) : teardownWellFormed st' := by
  obtain ⟨-, h3⟩ := h
  refine ⟨hInv, ?_⟩
  unfold Architecture.vspaceInvariantBundle Architecture.vspaceAsidRootsUnique
    Architecture.vspaceRootNonOverlap Architecture.asidBindingsConsistent
    Architecture.wxExclusiveInvariant Architecture.boundedAddressTranslation
    Architecture.vspaceCrossAsidIsolation Architecture.canonicalAddressInvariant at h3 ⊢
  obtain ⟨-, c2, ⟨c3a, -, c3d⟩, c4, c5, -, c7⟩ := h3
  have B : ∀ {k : SeLe4n.ObjId} {r : VSpaceRoot}, st'.objects[k]? = some (KernelObject.vspaceRoot r) → ∃ q : VSpaceRoot,
      st.objects[k]? = some (KernelObject.vspaceRoot q) ∧ q.asid = r.asid ∧ q.mappings = r.mappings ∧
        q.mappingEpochs = r.mappingEpochs :=
    fun h => root_of_rootViews (fun k => (hV k).symm) h
  refine ⟨Architecture.vspaceAsidRootsUnique_holds _, ?_, ⟨?_, SystemState.asidLookup_invalid _, ?_⟩, ?_, ?_,
    Architecture.vspaceCrossAsidIsolation_holds _, ?_⟩
  · intro o r h
    obtain ⟨q, hq, -, hm, -⟩ := B h
    have := c2 o q hq
    unfold VSpaceRoot.noVirtualOverlap VSpaceRoot.lookup at this ⊢
    rw [← hm]; exact this
  · intro a o hT
    rw [hA] at hT
    obtain ⟨r, hr, ha⟩ := c3a a o hT
    obtain ⟨q, hq, hqa, -, -⟩ := root_of_rootViews hV hr
    exact ⟨q, hq, hqa.trans ha⟩
  · intro o r h hv
    obtain ⟨q, hq, ha, -, he⟩ := B h
    obtain ⟨q', hq', -, ht⟩ := root_topEntries_of_rootViews (fun k => (hV k).symm) h
    rw [hq] at hq'; cases hq'
    obtain ⟨hE, hT⟩ := c3d o q hq (ha ▸ hv)
    exact ⟨fun v => he ▸ hE v, fun j => ht ▸ hT j⟩
  · intro o r v p q h hm
    obtain ⟨x, hx, -, hmx, -⟩ := B h
    exact c4 o x v p q hx (hmx ▸ hm)
  · intro o r v p q h hm
    obtain ⟨x, hx, -, hmx, -⟩ := B h
    exact c5 o x v p q hx (hmx ▸ hm)
  · intro o r v p q h hm
    obtain ⟨x, hx, -, hmx, -⟩ := B h
    exact c7 o x v p q hx (hmx ▸ hm)

/-- **A step that keeps the ASID table, every pool object and every root's
address-space view keeps the state well formed**
(`teardownWellFormed_of_rootViews_lookup`). -/
theorem teardownWellFormed_of_rootViews {st st' : SystemState} (hInv : st'.objects.invExt)
    (hA : st'.asidPools = st.asidPools)
    (hP : ∀ oid : SeLe4n.ObjId, st'.asidPoolAt? oid = st.asidPoolAt? oid)
    (hV : ∀ k : SeLe4n.ObjId, rootViewOf st'.objects[k]? = rootViewOf st.objects[k]?)
    (h : teardownWellFormed st) : teardownWellFormed st' :=
  teardownWellFormed_of_rootViews_lookup hInv
    (SystemState.asidLookup_congr (SystemState.asidPoolView_congr hA hP)) hV h

/-- The machine's physical-address width is within the 48-bit bound the VSpace
bundle's address check assumes, the widest output address a page descriptor
holds (`Architecture.physicalAddressBound`).  The started boot
establishes it (the checked boot refuses a wider configuration). -/
def _root_.SeLe4n.Model.SystemState.physicalAddressWidthWithinBound (st : SystemState) : Prop :=
  st.machine.physicalAddressWidth ≤ 48

/-- **The records every kernel entry carries.** -/
def _root_.SeLe4n.Model.SystemState.kernelRecordsSound (st : SystemState) : Prop :=
  teardownWellFormed st ∧ st.faultRecordParked ∧
    st.physicalAddressWidthWithinBound

/-- An address below the machine's width is below the bundle's bound. -/
theorem _root_.SeLe4n.Model.SystemState.physicalAddressWidthWithinBound.lt_bound
    {st : SystemState} (h : st.physicalAddressWidthWithinBound) {n : Nat}
    (hn : n < 2 ^ st.machine.physicalAddressWidth) : n < Architecture.physicalAddressBound :=
  by unfold Architecture.physicalAddressBound; exact Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) h)

/-- A step that keeps the machine's width keeps the bound. -/
theorem _root_.SeLe4n.Model.SystemState.physicalAddressWidthWithinBound.of_eq
    {st st' : SystemState}
    (hW : st'.machine.physicalAddressWidth = st.machine.physicalAddressWidth)
    (h : st.physicalAddressWidthWithinBound) : st'.physicalAddressWidthWithinBound := by
  unfold SystemState.physicalAddressWidthWithinBound; rw [hW]; exact h

namespace KernelRecords

theorem objects_invExt {st : SystemState} (h : st.kernelRecordsSound) : st.objects.invExt :=
  h.1.1

/-- A slot whose view is a TCB's holds a TCB with that view. -/
theorem tcb_of_view {o : Option KernelObject} {v : TcbRecordView}
    (h : recordViewOf o = some (.inl v)) : ∃ t, o = some (.tcb t) ∧ t.recordView = v := by
  cases o with
  | none => cases h
  | some o =>
    cases o <;> simp only [recordViewOf, Option.some.injEq, reduceCtorEq, Sum.inl.injEq] at h
    exact ⟨_, rfl, h⟩

end KernelRecords

/-- The register writes keep the machine's physical-address width. -/
theorem _root_.SeLe4n.MachineState.modifyRegsOnCore_physicalAddressWidth (ms : MachineState)
    (c : Concurrency.CoreId) (f : RegisterFile → RegisterFile) :
    (ms.modifyRegsOnCore c f).physicalAddressWidth = ms.physicalAddressWidth := rfl

theorem _root_.SeLe4n.MachineState.setRegsOnCore_physicalAddressWidth (ms : MachineState)
    (c : Concurrency.CoreId) (r : RegisterFile) :
    (ms.setRegsOnCore c r).physicalAddressWidth = ms.physicalAddressWidth := rfl

-- ============================================================================
-- §2  The frame
-- ============================================================================

/-- **A step that keeps the records' reads**: every slot's record view, the
ASID table, the machine's physical-address width and the ASID pool table, with
the store's invariant. -/
structure RecordsFrame (st st' : SystemState) : Prop where
  views : ∀ k : SeLe4n.ObjId, recordViewOf st'.objects[k]? = recordViewOf st.objects[k]?
  asid : st'.asidPools = st.asidPools
  invExt : st'.objects.invExt
  width : st'.machine.physicalAddressWidth = st.machine.physicalAddressWidth

namespace RecordsFrame

theorem refl {st : SystemState} (hInv : st.objects.invExt) : RecordsFrame st st :=
  ⟨fun _ => rfl, rfl, hInv, rfl⟩

theorem trans {a b c : SystemState} (h₁ : RecordsFrame a b) (h₂ : RecordsFrame b c) :
    RecordsFrame a c :=
  ⟨fun k => (h₂.views k).trans (h₁.views k), h₂.asid.trans h₁.asid, h₂.invExt,
    h₂.width.trans h₁.width⟩

theorem of_objects_eq {st st' : SystemState} (hInv : st.objects.invExt)
    (hO : st'.objects = st.objects) (hA : st'.asidPools = st.asidPools)
    (hW : st'.machine.physicalAddressWidth = st.machine.physicalAddressWidth := by
      first | rfl | assumption) : RecordsFrame st st' :=
  ⟨fun k => by rw [hO], hA, hO ▸ hInv, hW⟩

theorem of_eq {st st' : SystemState} (hInv : st.objects.invExt) (h : st' = st) :
    RecordsFrame st st' := by subst h; exact refl hInv

/-- A state with another's objects, ASID table and pool table is in the same
frame. -/
theorem congr {st s s' : SystemState} (h : RecordsFrame st s) (hO : s'.objects = s.objects)
    (hA : s'.asidPools = s.asidPools)
    (hW : s'.machine.physicalAddressWidth = s.machine.physicalAddressWidth := by
      first | rfl | assumption) : RecordsFrame st s' :=
  ⟨fun k => by rw [hO]; exact h.views k, hA.trans h.asid, hO ▸ h.invExt, hW.trans h.width⟩

/-- The record views of every thread are the frame's. -/
theorem getTcb?_view {st st' : SystemState} (F : RecordsFrame st st') {t : SeLe4n.ThreadId}
    {tcb' : TCB} (h : st'.getTcb? t = some tcb') :
    ∃ tcb, st.getTcb? t = some tcb ∧ tcb.recordView = tcb'.recordView := by
  have hO := (SystemState.getTcb?_eq_some_iff _ _ _).mp h
  have hv := F.views t.toObjId
  rw [hO, recordViewOf_tcb] at hv
  obtain ⟨tcb, hT, hEq⟩ := KernelRecords.tcb_of_view hv.symm
  exact ⟨tcb, (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT, hEq⟩

theorem rootViews {st st' : SystemState} (F : RecordsFrame st st') (k : SeLe4n.ObjId) :
    rootViewOf st'.objects[k]? = rootViewOf st.objects[k]? := by
  rw [rootViewOf_eq_bind, rootViewOf_eq_bind, F.views k]

/-- The frame keeps every ASID pool object (its record view is the pool). -/
theorem pools {st st' : SystemState} (F : RecordsFrame st st') (oid : SeLe4n.ObjId) :
    st'.asidPoolAt? oid = st.asidPoolAt? oid :=
  asidPoolAt?_of_views F.views oid

/-- ...so it binds what it bound. -/
theorem bindingsSub {st st' : SystemState} (F : RecordsFrame st st') :
    SystemState.asidBindingsSub st st' :=
  .of_pools_eq F.asid (SystemState.asidPoolView_congr F.asid F.pools)

theorem faultRecordParked {st st' : SystemState} (F : RecordsFrame st st')
    (h : st.faultRecordParked) : st'.faultRecordParked := by
  intro t tcb' hT hF
  obtain ⟨tcb, hT0, hv⟩ := F.getTcb?_view hT
  simp only [TCB.recordView, TcbRecordView.mk.injEq] at hv
  obtain ⟨hIpc, hTs, hFl, -, -, -, -⟩ := hv
  rw [← hIpc, ← hTs]
  exact h t tcb hT0 (hFl ▸ hF)

/-- **A step that keeps the records' reads keeps the records.** -/
theorem preserves {st st' : SystemState} (F : RecordsFrame st st')
    (h : st.kernelRecordsSound) : st'.kernelRecordsSound :=
  ⟨teardownWellFormed_of_rootViews F.invExt F.asid F.pools F.rootViews h.1,
   F.faultRecordParked h.2.1, h.2.2.of_eq F.width⟩

end RecordsFrame

-- ============================================================================
-- §2b  The core frame: the records' reads without the queues
-- ============================================================================

/-- A TCB's record view without its wait-ring links. -/
noncomputable def TcbRecordView.core (v : TcbRecordView) : TcbRecordView :=
  { v with waitPrev := 0, waitNext := 0, runLeadPrev := 0, runLeadNext := 0 }

/-- A record view without the queues: a TCB's without its links, a
notification's and an endpoint's erased. -/
noncomputable def recordCoreView : RecordView → RecordView
  | .inl v => .inl v.core
  | .inr (.inl r) => .inr (.inl r)
  | .inr (.inr (.inl _)) => .inr (.inr (.inl (0, 0)))
  | .inr (.inr (.inr (.inl _))) => .inr (.inr (.inr (.inl 0)))
  | .inr (.inr (.inr (.inr p))) => .inr (.inr (.inr (.inr p)))

/-- **What kernel records read of one slot**: its record view without the
queues (the TCB's four ring links, the notification's bound thread and first
waiter, the endpoint's first waiter), which only the queue label facts read. -/
noncomputable def recordCoreViewOf (o : Option KernelObject) : Option RecordView :=
  (recordViewOf o).map recordCoreView

@[simp] theorem recordCoreViewOf_tcb (t : TCB) :
    recordCoreViewOf (some (.tcb t)) = some (.inl t.recordView.core) := rfl

@[simp] theorem recordCoreViewOf_notification (n : Notification) :
    recordCoreViewOf (some (.notification n)) = some (.inr (.inr (.inl (0, 0)))) := rfl

@[simp] theorem recordCoreViewOf_endpoint (e : Endpoint) :
    recordCoreViewOf (some (.endpoint e)) = some (.inr (.inr (.inr (.inl 0)))) := rfl

@[simp] theorem recordCoreViewOf_asidPool (p : AsidPool) :
    recordCoreViewOf (some (.asidPool p)) = some (.inr (.inr (.inr (.inr p)))) := rfl

/-- WS-SX SX53.2 part 8: **the pool object at a slot is read off its core
view**, so a step that keeps every core view keeps every pool object. -/
theorem asidPoolAt?_of_coreViews {st st' : SystemState}
    (hV : ∀ k : SeLe4n.ObjId, recordCoreViewOf st'.objects[k]? = recordCoreViewOf st.objects[k]?)
    (oid : SeLe4n.ObjId) : st'.asidPoolAt? oid = st.asidPoolAt? oid := by
  have h := hV oid
  unfold SystemState.asidPoolAt?
  revert h
  cases st'.objects[oid]? with
  | none =>
    cases st.objects[oid]? with
    | none => intro _; rfl
    | some y => cases y <;> simp [recordCoreViewOf, recordViewOf, recordCoreView]
  | some x =>
    cases st.objects[oid]? with
    | none => cases x <;> simp [recordCoreViewOf, recordViewOf, recordCoreView]
    | some y => cases x <;> cases y <;> simp [recordCoreViewOf, recordViewOf, recordCoreView]

theorem recordCoreViewOf_congr {a b : Option KernelObject} (h : recordViewOf a = recordViewOf b) :
    recordCoreViewOf a = recordCoreViewOf b := by
  unfold recordCoreViewOf; rw [h]

/-- The address-space view is read off the core view. -/
theorem rootViewOf_eq_core_bind (o : Option KernelObject) :
    rootViewOf o = (recordCoreViewOf o).bind recordRootView? := by
  cases o with
  | none => rfl
  | some x => cases x <;> rfl

/-- **A step that keeps the kernel records' reads**: every slot's core view,
the ASID table, the machine's physical-address width and the ASID pool table,
with the store's invariant.  The frame of a write to a notification queue, an endpoint queue or
a thread's queue links (`RecordsFrame` keeps those too). -/
structure RecordsCoreFrame (st st' : SystemState) : Prop where
  views : ∀ k : SeLe4n.ObjId, recordCoreViewOf st'.objects[k]? = recordCoreViewOf st.objects[k]?
  asid : st'.asidPools = st.asidPools
  invExt : st'.objects.invExt
  width : st'.machine.physicalAddressWidth = st.machine.physicalAddressWidth

/-- A frame keeps the core views. -/
theorem RecordsFrame.core {st st' : SystemState} (F : RecordsFrame st st') :
    RecordsCoreFrame st st' :=
  ⟨fun k => recordCoreViewOf_congr (F.views k), F.asid, F.invExt, F.width⟩

namespace RecordsCoreFrame

theorem trans {a b c : SystemState} (h₁ : RecordsCoreFrame a b) (h₂ : RecordsCoreFrame b c) :
    RecordsCoreFrame a c :=
  ⟨fun k => (h₂.views k).trans (h₁.views k), h₂.asid.trans h₁.asid, h₂.invExt,
    h₂.width.trans h₁.width⟩

/-- The core record views of every thread are the frame's. -/
theorem getTcb?_view {st st' : SystemState} (F : RecordsCoreFrame st st') {t : SeLe4n.ThreadId}
    {tcb' : TCB} (h : st'.getTcb? t = some tcb') :
    ∃ tcb, st.getTcb? t = some tcb ∧ tcb.recordView.core = tcb'.recordView.core := by
  have hO := (SystemState.getTcb?_eq_some_iff _ _ _).mp h
  have hv := F.views t.toObjId
  rw [hO, recordCoreViewOf_tcb] at hv
  cases hT : st.objects[t.toObjId]? with
  | none => rw [hT] at hv; cases hv
  | some o =>
    rw [hT] at hv
    cases o <;> simp [recordCoreViewOf, recordViewOf, recordCoreView] at hv
    exact ⟨_, (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT, hv.symm⟩

/-- The kernel records' reads of a thread are the core view's. -/
theorem _root_.SeLe4n.Kernel.TcbRecordView.core_eq {x y : TCB}
    (h : x.recordView.core = y.recordView.core) :
    x.ipcState = y.ipcState ∧ x.threadState = y.threadState ∧
      x.pendingFault.isSome = y.pendingFault.isSome := by
  simp only [TCB.recordView, TcbRecordView.core, TcbRecordView.mk.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem rootViews {st st' : SystemState} (F : RecordsCoreFrame st st') (k : SeLe4n.ObjId) :
    rootViewOf st'.objects[k]? = rootViewOf st.objects[k]? := by
  rw [rootViewOf_eq_core_bind, rootViewOf_eq_core_bind, F.views k]

/-- The core frame keeps every ASID pool object. -/
theorem pools {st st' : SystemState} (F : RecordsCoreFrame st st') (oid : SeLe4n.ObjId) :
    st'.asidPoolAt? oid = st.asidPoolAt? oid :=
  asidPoolAt?_of_coreViews F.views oid

/-- ...so it binds what it bound. -/
theorem bindingsSub {st st' : SystemState} (F : RecordsCoreFrame st st') :
    SystemState.asidBindingsSub st st' :=
  .of_pools_eq F.asid (SystemState.asidPoolView_congr F.asid F.pools)

theorem faultRecordParked {st st' : SystemState} (F : RecordsCoreFrame st st')
    (h : st.faultRecordParked) : st'.faultRecordParked := by
  intro t tcb' hT hF
  obtain ⟨tcb, hT0, hv⟩ := F.getTcb?_view hT
  obtain ⟨hIpc, hTs, hFl⟩ := TcbRecordView.core_eq hv
  rw [← hIpc, ← hTs]
  exact h t tcb hT0 (hFl ▸ hF)

/-- **A step that keeps the kernel records' reads keeps the records.** -/
theorem preserves {st st' : SystemState} (F : RecordsCoreFrame st st')
    (h : st.kernelRecordsSound) : st'.kernelRecordsSound :=
  ⟨teardownWellFormed_of_rootViews F.invExt F.asid F.pools F.rootViews h.1,
   F.faultRecordParked h.2.1, h.2.2.of_eq F.width⟩

end RecordsCoreFrame

-- ============================================================================
-- §3  The stage
-- ============================================================================

/-- **A step that carries the records**: the unit a kernel entry chains. -/
def RecordsStage (st st' : SystemState) : Prop :=
  st.kernelRecordsSound → st'.kernelRecordsSound

namespace RecordsStage

theorem refl (st : SystemState) : RecordsStage st st := id

theorem trans {a b c : SystemState} (h₁ : RecordsStage a b) (h₂ : RecordsStage b c) :
    RecordsStage a c := h₂ ∘ h₁

theorem of_frame {st st' : SystemState} (F : RecordsFrame st st') : RecordsStage st st' :=
  F.preserves

theorem of_coreFrame {st st' : SystemState} (F : RecordsCoreFrame st st') : RecordsStage st st' :=
  F.preserves

end RecordsStage

-- ============================================================================
-- §4  The primitive writes
-- ============================================================================

namespace RecordsFrame

/-- A raw insert whose object keeps its slot's view, over a slot that held no
root (the ASID table is untouched). -/
theorem insert {st : SystemState} {k : SeLe4n.ObjId} {o : KernelObject}
    (hInv : st.objects.invExt) (hV : recordViewOf (some o) = recordViewOf st.objects[k]?) :
    RecordsFrame st { st with objects := st.objects.insert k o } := by
  refine ⟨fun x => ?_, rfl, ObjectStore.invExt_insert _ _ _ hInv, rfl⟩
  show recordViewOf (st.objects.insert k o)[x]? = _
  by_cases hx : k = x
  · subst hx; rw [ObjectStore.getElem?_insert_self _ _ _ hInv]; exact hV
  · rw [ObjectStore.getElem?_insert_ne _ _ (Ne.symm hx) hInv]

/-- A store whose object keeps its slot's view and is no root. -/
theorem storeObject {st st' : SystemState} {k : SeLe4n.ObjId} {o : KernelObject}
    (hInv : st.objects.invExt) (h : storeObject k o st = .ok ((), st'))
    (hV : recordViewOf (some o) = recordViewOf st.objects[k]?) : RecordsFrame st st' := by
  refine ⟨fun x => ?_, storeObject_asidPools h, storeObject_preserves_objects_invExt st st' k o hInv h,
    by rw [storeObject_machine_eq st st' k o h]⟩
  · by_cases hx : x = k
    · subst hx; rw [storeObject_objects_eq st st' x o hInv h]; exact hV
    · rw [storeObject_objects_ne st st' k x o hx hInv h]

/-- A typed rewrite whose object keeps its slot's view. -/
theorem rewriteObject {st : SystemState} {k : SeLe4n.ObjId} {o : KernelObject}
    (hAdm : st.rewriteAdmissible k o) (hInv : st.objects.invExt)
    (hV : recordViewOf (some o) = recordViewOf st.objects[k]?) :
    RecordsFrame st (st.rewriteObject k o hAdm) :=
  insert hInv hV

/-- **A TCB write that keeps every record view.** -/
theorem updateTcb (st : SystemState) (t : SeLe4n.ThreadId) {f : TCB → TCB}
    (hInv : st.objects.invExt) (hf : ∀ x, (f x).recordView = x.recordView) :
    RecordsFrame st (st.updateTcb t f) := by
  cases hT : st.getTcb? t with
  | none => rw [SystemState.updateTcb_eq_self_of_none hT]; exact refl hInv
  | some x =>
    rw [SystemState.updateTcb_eq_of_some hT]
    exact insert hInv (by rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp hT]; simp [hf])

/-- The checked TCB write, when it keeps every record view. -/
theorem modifyTcb {st st' : SystemState} {t : SeLe4n.ThreadId} {f : TCB → TCB}
    (hInv : st.objects.invExt) (hf : ∀ x, (f x).recordView = x.recordView)
    (h : _root_.SeLe4n.Kernel.modifyTcb st t f = .ok st') : RecordsFrame st st' := by
  unfold _root_.SeLe4n.Kernel.modifyTcb at h
  split at h
  · cases h
  · rename_i tcb hL
    split at h
    · cases h
    · rename_i st1 hS
      cases h
      have hT : st.objects[t.toObjId]? = some (.tcb tcb) := lookupTcb_some_objects st t tcb hL
      exact storeObject hInv hS (by rw [hT]; simp [hf])

end RecordsFrame

namespace RecordsCoreFrame

/-- A store whose object keeps its slot's core view and is no root. -/
theorem storeObject {st st' : SystemState} {k : SeLe4n.ObjId} {o : KernelObject}
    (hInv : st.objects.invExt) (h : storeObject k o st = .ok ((), st'))
    (hV : recordCoreViewOf (some o) = recordCoreViewOf st.objects[k]?) : RecordsCoreFrame st st' := by
  refine ⟨fun x => ?_, storeObject_asidPools h, storeObject_preserves_objects_invExt st st' k o hInv h,
    by rw [storeObject_machine_eq st st' k o h]⟩
  · by_cases hx : x = k
    · subst hx; rw [storeObject_objects_eq st st' x o hInv h]; exact hV
    · rw [storeObject_objects_ne st st' k x o hx hInv h]

/-- A notification stored over a notification. -/
theorem storeNotification {st st' : SystemState} {nid : SeLe4n.ObjId} {n n' : Notification}
    (hInv : st.objects.invExt) (hObj : st.objects[nid]? = some (.notification n))
    (h : SeLe4n.Model.storeObject nid (.notification n') st = .ok ((), st')) :
    RecordsCoreFrame st st' :=
  storeObject hInv h (by rw [hObj]; rfl)

/-- **WS-WQ: an endpoint ring write keeps every core view**: it rewrites an
endpoint and ring links, and the core view reads neither. -/
theorem of_endpointRingWrite {st st' : SystemState} {e : SeLe4n.ObjId}
    (w : EndpointRingWrite st st' e) (hInv : st.objects.invExt) : RecordsCoreFrame st st' := by
  obtain ⟨hI', ⟨ep', hE'⟩, hOff⟩ := w.objects hInv
  refine ⟨fun k => ?_, by rw [w.rest], hI', by rw [w.machine_eq]⟩
  by_cases hk : k = e
  · subst hk; obtain ⟨ep, hE⟩ := w.ep; rw [hE, hE']; rfl
  · rcases hOff k hk with h | ⟨t0, t1, h0, h1, _, _, _, _, rfl⟩
    · rw [h]
    · rw [h0, h1]; rfl

/-- The endpoint ring's pop. -/
theorem endpointQueuePopHead {eid : SeLe4n.ObjId} {isRecv : Bool} {st st' : SystemState}
    {tid : SeLe4n.ThreadId} {tcb : TCB} (hInv : st.objects.invExt)
    (hStep : _root_.SeLe4n.Kernel.endpointQueuePopHead eid isRecv st = .ok (tid, tcb, st')) :
    RecordsCoreFrame st st' :=
  of_endpointRingWrite (endpointQueuePopHead_ringWrite hStep) hInv

/-- The endpoint ring's priority insert. -/
theorem endpointQueueEnqueue {eid : SeLe4n.ObjId} {isRecv : Bool} {tid : SeLe4n.ThreadId}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (hStep : _root_.SeLe4n.Kernel.endpointQueueEnqueue eid isRecv tid st = .ok st') :
    RecordsCoreFrame st st' :=
  of_endpointRingWrite (endpointQueueEnqueue_ringWrite hStep) hInv

/-- The endpoint ring's removal. -/
theorem endpointQueueRemove {eid : SeLe4n.ObjId} {isRecv : Bool} {tid : SeLe4n.ThreadId}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (hStep : _root_.SeLe4n.Kernel.endpointQueueRemove eid isRecv tid st = .ok st') :
    RecordsCoreFrame st st' :=
  of_endpointRingWrite (endpointQueueRemove_ringWrite hStep) hInv

/-- The endpoint ring's removal, as a kernel step. -/
theorem endpointQueueRemoveStep {eid : SeLe4n.ObjId} {isRecv : Bool} {tid : SeLe4n.ThreadId}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (hStep : _root_.SeLe4n.Kernel.endpointQueueRemoveStep eid isRecv tid st = .ok ((), st')) :
    RecordsCoreFrame st st' :=
  of_endpointRingWrite (endpointQueueRemoveStep_ringWrite hStep) hInv

end RecordsCoreFrame

-- ============================================================================
-- §4b  The link-keeping frame: a core frame that keeps the notification queues
-- ============================================================================

-- ============================================================================
-- §5  The erasure frames
-- ============================================================================

namespace RecordsFrame

/-- **Two stores equal modulo an erasure the record views ignore** have the same
views. -/
theorem views_of_erasure {E : KernelObject → KernelObject}
    (hE : ∀ o o', E o = E o' → recordViewOf (some o) = recordViewOf (some o'))
    {st st' : SystemState} (h : ∀ x : SeLe4n.ObjId,
      (st'.objects[x]?).map E = (st.objects[x]?).map E) :
    ∀ k : SeLe4n.ObjId, recordViewOf st'.objects[k]? = recordViewOf st.objects[k]? := by
  intro k
  have hk := h k
  cases ha : st'.objects[k]? <;> cases hb : st.objects[k]? <;> rw [ha, hb] at hk <;>
    simp only [Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hk
  all_goals first | rfl | exact hE _ _ hk

theorem erasure_taint (o o' : KernelObject) (h : o.eraseTaint = o'.eraseTaint) :
    recordViewOf (some o) = recordViewOf (some o') := by
  cases o <;> cases o' <;>
    simp only [KernelObject.eraseTaint, KernelObject.withTaintWords, reduceCtorEq,
      KernelObject.tcb.injEq, KernelObject.vspaceRoot.injEq,
      KernelObject.notification.injEq, KernelObject.endpoint.injEq, KernelObject.asidPool.injEq] at h ⊢ <;>
    first | rfl | (subst h; rfl) | skip
  · rename_i t t'
    show some (Sum.inl t.recordView) = some (Sum.inl t'.recordView)
    rw [TCB.recordView_eq_of_erasure (fun u => u.withTaintWords {}) h
      (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)]
  · rename_i n n'
    have := congrArg Notification.recordView h
    simpa [Notification.recordView, Notification.withTaintWords] using this

theorem erasure_yield (o o' : KernelObject) (h : o.withoutYield = o'.withoutYield) :
    recordViewOf (some o) = recordViewOf (some o') := by
  cases o <;> cases o' <;>
    simp only [KernelObject.withoutYield, reduceCtorEq, KernelObject.tcb.injEq,
      KernelObject.vspaceRoot.injEq, KernelObject.notification.injEq,
      KernelObject.endpoint.injEq, KernelObject.asidPool.injEq] at h ⊢ <;>
    first | rfl | (subst h; rfl) | skip
  rename_i t t'
  show some (Sum.inl t.recordView) = some (Sum.inl t'.recordView)
  rw [TCB.recordView_eq_of_erasure TCB.withoutYieldWrites h
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)]

theorem erasure_release (o o' : KernelObject) (h : o.withoutRelease = o'.withoutRelease) :
    recordViewOf (some o) = recordViewOf (some o') := by
  cases o <;> cases o' <;>
    simp only [KernelObject.withoutRelease, reduceCtorEq, KernelObject.tcb.injEq,
      KernelObject.vspaceRoot.injEq, KernelObject.notification.injEq,
      KernelObject.endpoint.injEq, KernelObject.asidPool.injEq] at h ⊢ <;>
    first | rfl | (subst h; rfl)

theorem of_agreeOffTaint {st st' : SystemState} (h : st.objectsAgreeOffTaint st')
    (hA : st'.asidPools = st.asidPools) (hInv : st'.objects.invExt)
    (hW : st'.machine.physicalAddressWidth = st.machine.physicalAddressWidth := by
      first | rfl | assumption) : RecordsFrame st st' :=
  ⟨views_of_erasure erasure_taint h, hA, hInv, hW⟩

theorem of_agreeOffYield {st st' : SystemState} (h : SystemState.objectsAgreeOffYield st' st)
    (hA : st'.asidPools = st.asidPools) (hInv : st'.objects.invExt)
    (hW : st'.machine.physicalAddressWidth = st.machine.physicalAddressWidth := by
      first | rfl | assumption) : RecordsFrame st st' :=
  ⟨views_of_erasure erasure_yield h, hA, hInv, hW⟩

theorem of_agreeOffReleaseLinks {st st' : SystemState}
    (h : SystemState.objectsAgreeOffReleaseLinks st' st)
    (hA : st'.asidPools = st.asidPools) (hInv : st'.objects.invExt)
    (hW : st'.machine.physicalAddressWidth = st.machine.physicalAddressWidth := by
      first | rfl | assumption) : RecordsFrame st st' :=
  ⟨views_of_erasure erasure_release h, hA, hInv, hW⟩

/-- Two slots agreeing off the run links, as a run write leaves them, have the
same record view: the shared pair is read only as a wait ring holds it
(`TCB.RunPairStep.ringHeld_codes`). -/
theorem view_of_runLinks {a b : Option KernelObject}
    (hw : a.map KernelObject.withoutRunLinks = b.map KernelObject.withoutRunLinks)
    (hS : ∀ tx ty, a = some (.tcb tx) → b = some (.tcb ty) → tx.RunPairStep ty) :
    recordViewOf a = recordViewOf b := by
  cases a <;> cases b <;>
    simp only [Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hw ⊢
  all_goals try rfl
  · rename_i o o'
    cases o <;> cases o' <;>
      simp only [KernelObject.withoutRunLinks, reduceCtorEq, KernelObject.tcb.injEq,
        KernelObject.vspaceRoot.injEq, KernelObject.notification.injEq,
        KernelObject.endpoint.injEq, KernelObject.asidPool.injEq] at hw ⊢ <;>
      first | rfl | (subst hw; rfl) | skip
    rename_i t t'
    show some (Sum.inl t.recordView) = some (Sum.inl t'.recordView)
    have hI := TCB.proj_eq_of_withoutRunLinks_eq TCB.ipcState hw
    obtain ⟨hp, hn⟩ := TCB.RunPairStep.ringHeld_codes (hS t t' rfl rfl) hI
    unfold TCB.recordView
    rw [hI, TCB.proj_eq_of_withoutRunLinks_eq TCB.threadState hw,
      TCB.proj_eq_of_withoutRunLinks_eq (fun x => x.pendingFault.isSome) hw, hp, hn,
      TCB.proj_eq_of_withoutRunLinks_eq TCB.runLeadPrevCode hw,
      TCB.proj_eq_of_withoutRunLinks_eq TCB.runLeadNextCode hw]

theorem of_agreeOffRunLinks {st st' : SystemState} (h : st'.objectsAgreeOffRunLinks st)
    (hS : st'.objectsRunStep st)
    (hA : st'.asidPools = st.asidPools) (hInv : st'.objects.invExt)
    (hW : st'.machine.physicalAddressWidth = st.machine.physicalAddressWidth := by
      first | rfl | assumption) : RecordsFrame st st' :=
  ⟨fun k => view_of_runLinks (h k) (fun tx ty hx hy => hS k tx ty hx hy), hA, hInv, hW⟩

end RecordsFrame

namespace RecordsCoreFrame

/-- Two slots agreeing off the run links have the same core view: the core
view reads no link at all. -/
theorem coreView_of_runLinks {a b : Option KernelObject}
    (hw : a.map KernelObject.withoutRunLinks = b.map KernelObject.withoutRunLinks) :
    recordCoreViewOf a = recordCoreViewOf b := by
  cases a <;> cases b <;>
    simp only [Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hw ⊢
  all_goals try rfl
  · rename_i o o'
    cases o <;> cases o' <;>
      simp only [KernelObject.withoutRunLinks, reduceCtorEq, KernelObject.tcb.injEq,
        KernelObject.vspaceRoot.injEq, KernelObject.notification.injEq,
        KernelObject.endpoint.injEq, KernelObject.asidPool.injEq] at hw ⊢ <;>
      first | rfl | (subst hw; rfl) | skip
    rename_i t t'
    show some (Sum.inl t.recordView.core) = some (Sum.inl t'.recordView.core)
    unfold TCB.recordView TcbRecordView.core
    rw [TCB.proj_eq_of_withoutRunLinks_eq TCB.ipcState hw,
      TCB.proj_eq_of_withoutRunLinks_eq TCB.threadState hw,
      TCB.proj_eq_of_withoutRunLinks_eq (fun x => x.pendingFault.isSome) hw]

/-- WS-WQ WQ3.3: **a write of run links alone keeps every core view**, with no
fact about the queues: the core view reads no link. -/
theorem of_agreeOffRunLinks {st st' : SystemState} (h : st'.objectsAgreeOffRunLinks st)
    (hA : st'.asidPools = st.asidPools) (hInv : st'.objects.invExt)
    (hW : st'.machine.physicalAddressWidth = st.machine.physicalAddressWidth := by
      first | rfl | assumption) : RecordsCoreFrame st st' :=
  ⟨fun k => coreView_of_runLinks (h k), hA, hInv, hW⟩

end RecordsCoreFrame

-- ============================================================================
-- §6  The step: a frame for the writes that move a fault record or a state
-- ============================================================================

/-- **An IPC state a fault record may sit on**: blocked on a call, or in a
reply. -/
def ipcParked (s : ThreadIpcState) : Prop :=
  (∃ e, s = .blockedOnCall e) ∨ (∃ e, s = .blockedOnReply e)

@[simp] theorem ipcParked_ready : ¬ ipcParked .ready := by
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h

@[simp] theorem ipcParked_blockedOnCall (e : SeLe4n.ObjId) : ipcParked (.blockedOnCall e) :=
  .inl ⟨e, rfl⟩

@[simp] theorem ipcParked_blockedOnReply (e : SeLe4n.ObjId) :
    ipcParked (.blockedOnReply e) :=
  .inr ⟨e, rfl⟩

@[simp] theorem ipcParked_blockedOnSend (e : SeLe4n.ObjId) : ¬ ipcParked (.blockedOnSend e) := by
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h

@[simp] theorem ipcParked_blockedOnReceive (e : SeLe4n.ObjId) :
    ¬ ipcParked (.blockedOnReceive e) := by
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h

@[simp] theorem ipcParked_blockedOnNotification (n : SeLe4n.ObjId) :
    ¬ ipcParked (.blockedOnNotification n) := by
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h

/-- **A thread a fault record may sit on**: `.Inactive`, or blocked on a call or
in a reply (`SystemState.faultRecordParked` reads it of every thread carrying a
fault). -/
def _root_.SeLe4n.Model.TCB.faultParked (t : TCB) : Prop :=
  t.threadState = .Inactive ∨ ipcParked t.ipcState

/-- **The step leaves every fault record parked that was**: a thread carrying a
fault after the step is parked, if the thread at its key before the step was
parked whenever it carried a fault.  A new thread, or one whose fault the step
retired, carries none; a thread whose fault the step records is parked by it;
a thread the step unparks carried no fault.  It composes, and it carries
`SystemState.faultRecordParked` (`FaultsStayParked.preserves`). -/
def FaultsStayParked (st st' : SystemState) : Prop :=
  ∀ t tcb', st'.getTcb? t = some tcb' → tcb'.pendingFault.isSome →
    (∀ tcb, st.getTcb? t = some tcb → tcb.pendingFault.isSome → tcb.faultParked) →
      tcb'.faultParked

namespace FaultsStayParked

theorem refl (st : SystemState) : FaultsStayParked st st := fun _ tcb h hF H => H tcb h hF

theorem trans {a b c : SystemState} (h₁ : FaultsStayParked a b) (h₂ : FaultsStayParked b c) :
    FaultsStayParked a c := fun t tcb h hF H =>
  h₂ t tcb h hF fun tb hb hFb => h₁ t tb hb hFb H

theorem preserves {st st' : SystemState} (F : FaultsStayParked st st')
    (h : st.faultRecordParked) : st'.faultRecordParked := fun t tcb hT hF =>
  F t tcb hT hF fun tcb0 hT0 hF0 => h t tcb0 hT0 hF0

/-- **A step that keeps every thread's fault flag, thread state and IPC state.** -/
theorem of_fields {st st' : SystemState}
    (h : ∀ t tcb', st'.getTcb? t = some tcb' → tcb'.pendingFault.isSome →
      ∃ tcb, st.getTcb? t = some tcb ∧ tcb.pendingFault.isSome = tcb'.pendingFault.isSome ∧
        tcb.threadState = tcb'.threadState ∧ tcb.ipcState = tcb'.ipcState) :
    FaultsStayParked st st' := fun t tcb' hT hF H => by
  obtain ⟨tcb, hT0, hf, hs, hi⟩ := h t tcb' hT hF
  have := H tcb hT0 (hf ▸ hF)
  unfold TCB.faultParked at this ⊢
  rw [← hs, ← hi]; exact this

theorem of_coreFrame {st st' : SystemState} (F : RecordsCoreFrame st st') :
    FaultsStayParked st st' :=
  of_fields fun _ _ hT _ => by
    obtain ⟨tcb, hT0, hv⟩ := F.getTcb?_view hT
    obtain ⟨hi, hs, hf⟩ := TcbRecordView.core_eq hv
    exact ⟨tcb, hT0, hf, hs, hi⟩

theorem of_frame {st st' : SystemState} (F : RecordsFrame st st') : FaultsStayParked st st' :=
  of_coreFrame F.core

end FaultsStayParked

/-- **A step that keeps the address-space records and leaves every fault record
parked**: the frame of a write that moves a thread's IPC state or fault record
(an IPC arm, a cancellation, the suspend, the resume).  It is a `RecordsStage`
(`RecordsStage.of_step`). -/
structure RecordsStep (st st' : SystemState) : Prop where
  rootViews : ∀ k : SeLe4n.ObjId, rootViewOf st'.objects[k]? = rootViewOf st.objects[k]?
  asid : st'.asidPools = st.asidPools
  pools : ∀ oid : SeLe4n.ObjId, st'.asidPoolAt? oid = st.asidPoolAt? oid
  invExt : st'.objects.invExt
  faults : FaultsStayParked st st'
  width : st'.machine.physicalAddressWidth = st.machine.physicalAddressWidth

namespace RecordsStep

theorem refl {st : SystemState} (hInv : st.objects.invExt) : RecordsStep st st :=
  ⟨fun _ => rfl, rfl, fun _ => rfl, hInv, FaultsStayParked.refl st, rfl⟩

theorem trans {a b c : SystemState} (h₁ : RecordsStep a b) (h₂ : RecordsStep b c) :
    RecordsStep a c :=
  ⟨fun k => (h₂.rootViews k).trans (h₁.rootViews k), h₂.asid.trans h₁.asid,
    fun k => (h₂.pools k).trans (h₁.pools k), h₂.invExt,
    h₁.faults.trans h₂.faults, h₂.width.trans h₁.width⟩

theorem of_coreFrame {st st' : SystemState} (F : RecordsCoreFrame st st') : RecordsStep st st' :=
  ⟨F.rootViews, F.asid, F.pools, F.invExt, FaultsStayParked.of_coreFrame F, F.width⟩

theorem of_frame {st st' : SystemState} (F : RecordsFrame st st') : RecordsStep st st' :=
  of_coreFrame F.core

/-- A kind-preserving write keeps every root's address-space view. -/
theorem rootViews_of_kindPreservingWrite {st st' : SystemState} (h : kindPreservingWrite st st') :
    ∀ k : SeLe4n.ObjId, rootViewOf st'.objects[k]? = rootViewOf st.objects[k]? := fun k => by
  rcases h k with e | ⟨pre, post, hp, hq, -, -, -, -, -, -, hm⟩
  · rw [e]
  · rw [hp, hq]; simp only [rootViewOf, Option.bind_some, hm]

/-- A write that keeps every object's mapping facts keeps every root's view. -/
theorem rootViews_of_mappingFactsKept {st st' : SystemState} (h : st.mappingFactsKept st') :
    ∀ k : SeLe4n.ObjId, rootViewOf st'.objects[k]? = rootViewOf st.objects[k]? := fun k => by
  rcases h k with e | ⟨pre, post, hp, hq, -, -, -, hm⟩
  · rw [e]
  · rw [hp, hq]; simp only [rootViewOf, Option.bind_some, hm]

/-- The records carried across the step. -/
theorem preserves {st st' : SystemState} (S : RecordsStep st st')
    (h : st.kernelRecordsSound) : st'.kernelRecordsSound :=
  ⟨teardownWellFormed_of_rootViews S.invExt S.asid S.pools S.rootViews h.1,
   S.faults.preserves h.2.1, h.2.2.of_eq S.width⟩

end RecordsStep

theorem RecordsStage.of_step {st st' : SystemState} (S : RecordsStep st st') :
    RecordsStage st st' :=
  S.preserves

end SeLe4n.Kernel
