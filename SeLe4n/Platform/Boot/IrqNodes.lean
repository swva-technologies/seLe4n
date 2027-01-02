-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Platform.Boot
import SeLe4n.Platform.Boot.CapabilityLinks

/-!
# WS-ZA ZA6.32 — the interrupt nodes the boot creates

seL4's boot creates `intStateIRQNode`, one capability slot per interrupt line,
before it hands out any capability (`init_irqs`).  Here each line `l` of the
board (`irqNodeLineCount`: the configuration's `interruptLineCount`, at most the
model's `InterruptLineSet.capacity`) gets its own CNode of one empty slot at its
reserved id (`irqNodeId l`), installed the way every boot object is
(`createBootObject`).  The boot refuses a configuration that places an object at
one of those ids (`irqNodeIdsReserved`, a `wellFormed` conjunct), so an
install never overwrites an object.

No capability names a node (`capTargetsReservedKernelObject_irqNode`): its slot
holds the notification capability its line is bound to, which only
`seL4_IRQHandler_SetNotification` writes and `seL4_IRQHandler_Clear` empties.
-/

namespace SeLe4n.Platform.Boot

open SeLe4n.Model

/-- An interrupt node at boot: a CNode of one slot (radix 0), empty. -/
def irqNodeCNode : CNode := CNode.ofList 0 []

/-- The boot object of line `line`'s interrupt node. -/
def irqNodeEntry (line : Nat) : ObjectEntry where
  id := irqNodeId line
  obj := .cnode irqNodeCNode
  hSlots := fun _ h => by cases h; exact CNode.slotsUnique_holds _
  hMappings := fun _ h => nomatch h

/-- **How many interrupt nodes a configuration's boot creates**: one per line of
the board, at most the model's line capacity (a line past it has no state). -/
def irqNodeLineCount (config : PlatformConfig) : Nat :=
  min config.machineConfig.interruptLineCount InterruptLineSet.capacity

/-- The boot objects of the first `n` lines' nodes. -/
def irqNodeEntries (n : Nat) : List ObjectEntry := (List.range n).map irqNodeEntry

/-- **Install the first `n` lines' interrupt nodes.** -/
def installIrqNodes (n : Nat) (ist : IntermediateState) : IntermediateState :=
  foldObjects (irqNodeEntries n) ist

/-- **No object holds one of the first `n` lines' node ids**: what the install
needs to only add (`installIrqNodes_objects_cases`). -/
noncomputable def irqNodesFresh (n : Nat) (st : SystemState) : Bool :=
  decide (n ≤ InterruptLineSet.capacity) && (List.range n).all fun l => (st.getObject? (irqNodeId l)).isNone

-- ============================================================================
-- The install's objects
-- ============================================================================

theorem mem_irqNodeEntries {n : Nat} {e : ObjectEntry} :
    e ∈ irqNodeEntries n ↔ ∃ l, l < n ∧ irqNodeEntry l = e := by
  unfold irqNodeEntries
  simp only [List.mem_map, List.mem_range]

theorem irqNodeEntries_pairwise {n : Nat} (hn : n ≤ InterruptLineSet.capacity) :
    (irqNodeEntries n).Pairwise (fun a b => a.id ≠ b.id) := by
  unfold irqNodeEntries
  rw [List.pairwise_map]
  have hc : InterruptLineSet.capacity < 2 ^ 31 := by decide
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro a b ha hb hNe hEq
  rw [List.mem_range] at ha hb
  exact hNe (irqNodeId_injective (by omega) (by omega) hEq)

/-- An id in the reserved range of the first `n` lines is a line's node. -/
theorem irqNodeId_of_isIrqNodeObjId {n : Nat} {k : SeLe4n.ObjId}
    (h : isIrqNodeObjId n k = true) :
    k.toNat - irqNodeIdBase < n ∧ irqNodeId (k.toNat - irqNodeIdBase) = k := by
  simp only [isIrqNodeObjId, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨by omega, ?_⟩
  have he : irqNodeIdBase + (k.val - irqNodeIdBase) = k.val := by
    unfold SeLe4n.ObjId.toNat at h; omega
  simp only [irqNodeId, SeLe4n.ObjId.toNat, he, show k.val < 2 ^ 32 from k.word.toNat_lt, ↓reduceIte,
    SeLe4n.ObjId.ofNat_val]

/-- **What the install stores**: every node of the first `n` lines, and the
state's own object everywhere else. -/
theorem installIrqNodes_objects {n : Nat} (hn : n ≤ InterruptLineSet.capacity)
    (ist : IntermediateState) (k : SeLe4n.ObjId) :
    (installIrqNodes n ist).state.objects[k]? =
      if isIrqNodeObjId n k then some (.cnode irqNodeCNode) else ist.state.objects[k]? := by
  unfold installIrqNodes
  split
  · next h =>
    obtain ⟨hl, hk⟩ := irqNodeId_of_isIrqNodeObjId h
    have hm := foldObjects_objects_of_mem _ ist (irqNodeEntries_pairwise hn) (irqNodeEntry _)
      (mem_irqNodeEntries.mpr ⟨_, hl, rfl⟩)
    simpa only [irqNodeEntry, hk] using hm
  · next h =>
    refine foldObjects_objects_ne _ _ _ fun e he hEq => ?_
    obtain ⟨l, hl, rfl⟩ := mem_irqNodeEntries.mp he
    have := isIrqNodeObjId_irqNodeId (count := n) hl (Nat.le_trans hn (by decide))
    exact h (hEq ▸ this)

/-- The freshness check bounds the lines by the model's capacity. -/
theorem irqNodesFresh_le {n : Nat} {st : SystemState} (h : irqNodesFresh n st = true) :
    n ≤ InterruptLineSet.capacity :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

/-- The freshness check, read per line. -/
theorem irqNodesFresh_spec {n : Nat} {st : SystemState} (h : irqNodesFresh n st = true)
    {l : Nat} (hl : l < n) : st.objects[irqNodeId l]? = none := by
  have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 l (List.mem_range.mpr hl)
  exact Option.isNone_iff_eq_none.mp (by simpa [SystemState.getObject?] using this)

/-- **Over a fresh state the install only adds**: each id holds the state's own
object, or held nothing and holds an empty node. -/
theorem installIrqNodes_objects_cases {n : Nat} {ist : IntermediateState}
    (hFresh : irqNodesFresh n ist.state = true) (k : SeLe4n.ObjId) :
    (installIrqNodes n ist).state.objects[k]? = ist.state.objects[k]? ∨
      (ist.state.objects[k]? = none ∧
        (installIrqNodes n ist).state.objects[k]? = some (.cnode irqNodeCNode)) := by
  rw [installIrqNodes_objects (irqNodesFresh_le hFresh)]
  split
  · next h =>
    obtain ⟨hl, hk⟩ := irqNodeId_of_isIrqNodeObjId h
    exact .inr ⟨hk ▸ irqNodesFresh_spec hFresh hl, rfl⟩
  · exact .inl rfl

/-- The install keeps every object the state holds. -/
theorem installIrqNodes_objects_of_some {n : Nat} {ist : IntermediateState}
    (hFresh : irqNodesFresh n ist.state = true) {k : SeLe4n.ObjId} {o : KernelObject}
    (h : ist.state.objects[k]? = some o) : (installIrqNodes n ist).state.objects[k]? = some o := by
  rcases installIrqNodes_objects_cases hFresh k with e | ⟨e0, -⟩
  · rw [e]; exact h
  · rw [e0] at h; cases h

/-- A reader that sees an empty node as nothing sees the install as nothing. -/
theorem installIrqNodes_reader {α : Type} (f : Option KernelObject → α)
    (hf : f (some (.cnode irqNodeCNode)) = f none) {n : Nat} {ist : IntermediateState}
    (hFresh : irqNodesFresh n ist.state = true) (k : SeLe4n.ObjId) :
    f (installIrqNodes n ist).state.objects[k]? = f ist.state.objects[k]? := by
  rcases installIrqNodes_objects_cases hFresh k with h | ⟨h0, h1⟩
  · rw [h]
  · rw [h0, h1, hf]

/-- **What the install writes**: each step is a boot object's install. -/
theorem installIrqNodes_induct (P : IntermediateState → Prop) (n : Nat)
    (hStep : ∀ ist e, e ∈ irqNodeEntries n → P ist → P (createBootObject ist e))
    (ist : IntermediateState) (h : P ist) : P (installIrqNodes n ist) := by
  unfold installIrqNodes foldObjects
  suffices hL : ∀ (L : List ObjectEntry), (∀ e ∈ L, e ∈ irqNodeEntries n) →
      ∀ i, P i → P (L.foldl createBootObject i) from
    hL _ (fun _ he => he) ist h
  intro L
  induction L with
  | nil => intro _ i hi; exact hi
  | cons e rest ih =>
    intro hSub i hi
    exact ih (fun e' he => hSub e' (List.mem_cons_of_mem _ he)) _
      (hStep i e (hSub e List.mem_cons_self) hi)

/-- A field every boot install keeps, the node install keeps. -/
theorem installIrqNodes_frame {α : Type} (proj : SystemState → α)
    (hStep : ∀ ist e, proj (createBootObject ist e).state = proj ist.state)
    (n : Nat) (ist : IntermediateState) :
    proj (installIrqNodes n ist).state = proj ist.state :=
  installIrqNodes_induct (fun i => proj i.state = proj ist.state) n
    (fun i e _ h => (hStep i e).trans h) ist rfl

@[simp] theorem installIrqNodes_machine (n : Nat) (ist : IntermediateState) :
    (installIrqNodes n ist).state.machine = ist.state.machine :=
  installIrqNodes_frame (·.machine) (fun _ _ => rfl) n ist

@[simp] theorem installIrqNodes_scheduler (n : Nat) (ist : IntermediateState) :
    (installIrqNodes n ist).state.scheduler = ist.state.scheduler :=
  installIrqNodes_frame (·.scheduler) (fun _ _ => rfl) n ist

@[simp] theorem installIrqNodes_cdt (n : Nat) (ist : IntermediateState) :
    (installIrqNodes n ist).state.cdt = ist.state.cdt :=
  installIrqNodes_frame (·.cdt) (fun _ _ => rfl) n ist

/-- A node registers no ASID, so the install keeps the ASID table. -/
@[simp] theorem installIrqNodes_asidPools (n : Nat) (ist : IntermediateState) :
    (installIrqNodes n ist).state.asidPools = ist.state.asidPools :=
  installIrqNodes_induct (fun i => i.state.asidPools = ist.state.asidPools) n
    (fun i e he h => by
      obtain ⟨l, -, rfl⟩ := mem_irqNodeEntries.mp he
      exact h) ist rfl

/-- WS-SX SX53.2 part 8: **the install keeps every ASID pool object**: it adds
nodes where nothing was. -/
theorem installIrqNodes_asidPoolAt? {n : Nat} {ist : IntermediateState}
    (hFresh : irqNodesFresh n ist.state = true) (oid : SeLe4n.ObjId) :
    (installIrqNodes n ist).state.asidPoolAt? oid = ist.state.asidPoolAt? oid := by
  unfold SystemState.asidPoolAt?
  rcases installIrqNodes_objects_cases hFresh oid with e | ⟨e0, e⟩
  · rw [e]
  · rw [e, e0]

/-- WS-SX SX53.2 part 8: **the install binds as before.** -/
theorem installIrqNodes_asidLookup {n : Nat} {ist : IntermediateState}
    (hFresh : irqNodesFresh n ist.state = true) :
    (installIrqNodes n ist).state.asidLookup = ist.state.asidLookup :=
  SystemState.asidLookup_congr (SystemState.asidPoolView_congr (installIrqNodes_asidPools n ist)
    (installIrqNodes_asidPoolAt? hFresh))

/-- The install keeps every thread record. -/
theorem installIrqNodes_getTcb? {n : Nat} {ist : IntermediateState}
    (hFresh : irqNodesFresh n ist.state = true) (t : SeLe4n.ThreadId) :
    (installIrqNodes n ist).state.getTcb? t = ist.state.getTcb? t := by
  unfold SystemState.getTcb?
  rcases installIrqNodes_objects_cases hFresh t.toObjId with h | ⟨h0, h1⟩
  · rw [h]
  · rw [h0, h1]

/-- …so every thread's run-queue reading. -/
theorem installIrqNodes_runnableOnSomeCore {n : Nat} {ist : IntermediateState}
    (hFresh : irqNodesFresh n ist.state = true) (t : SeLe4n.ThreadId) :
    SeLe4n.Kernel.runnableOnSomeCore (installIrqNodes n ist).state t =
      SeLe4n.Kernel.runnableOnSomeCore ist.state t := by
  unfold SeLe4n.Kernel.runnableOnSomeCore
  simp only [SystemState.queuedOn_of_getTcb? (installIrqNodes_getTcb? hFresh t)]

/-- The install keeps every started thread started. -/
theorem installIrqNodes_threadStarted {n : Nat} {ist : IntermediateState}
    (hFresh : irqNodesFresh n ist.state = true) {t : SeLe4n.ThreadId}
    (h : SeLe4n.Kernel.threadStarted ist.state t) :
    SeLe4n.Kernel.threadStarted (installIrqNodes n ist).state t :=
  ⟨(installIrqNodes_runnableOnSomeCore hFresh t).trans h.1,
    by rw [installIrqNodes_getTcb? hFresh]; exact h.2⟩

/-- The install keeps the thread-state classification: it stores no thread and
writes no scheduler field. -/
theorem installIrqNodes_threadStateConsistent {n : Nat} {ist : IntermediateState}
    (hFresh : irqNodesFresh n ist.state = true)
    (h : SeLe4n.Kernel.threadStateConsistent ist.state) :
    SeLe4n.Kernel.threadStateConsistent (installIrqNodes n ist).state := by
  intro oid tcb hO
  have hT : ist.state.objects[oid]? = some (.tcb tcb) := by
    rcases installIrqNodes_objects_cases hFresh oid with e | ⟨-, e⟩
    · rw [← e]; exact hO
    · rw [e] at hO; cases hO
  have hE : SeLe4n.Kernel.inferThreadState (installIrqNodes n ist).state ⟨oid.word⟩ tcb =
      SeLe4n.Kernel.inferThreadState ist.state ⟨oid.word⟩ tcb := by
    unfold SeLe4n.Kernel.inferThreadState SeLe4n.Kernel.threadQueuedOnSomeCore
      SeLe4n.Kernel.threadRunningOnSomeCore SeLe4n.Kernel.runningOnSomeCore
    rw [installIrqNodes_runnableOnSomeCore hFresh]
    simp only [installIrqNodes_scheduler]
  rw [hE]; exact h oid tcb hT

/-- The install keeps the labeling's declared witnesses installed. -/
theorem installIrqNodes_declaredWitnessesInstalled {n : Nat} {ist : IntermediateState}
    (hFresh : irqNodesFresh n ist.state = true) (ctx : SeLe4n.Kernel.LabelingContext) :
    declaredWitnessesInstalled (installIrqNodes n ist).state ctx =
      declaredWitnessesInstalled ist.state ctx := by
  unfold declaredWitnessesInstalled
  simp only [installIrqNodes_getTcb? hFresh]

/-- The install keeps every slot's capability: a node's slot is empty. -/
theorem installIrqNodes_slotCapAt {n : Nat} {ist : IntermediateState}
    (hFresh : irqNodesFresh n ist.state = true) :
    (installIrqNodes n ist).state.slotCapAt = ist.state.slotCapAt := by
  funext r
  rw [SystemState.slotCapAt_eq_bind, SystemState.slotCapAt_eq_bind]
  exact installIrqNodes_reader (·.bind (·.slotCap r.slot)) (by
    show irqNodeCNode.lookup r.slot = none
    simp only [irqNodeCNode, CNode.ofList, List.foldl_nil, CNode.mk', CNode.lookup,
      CNode.slots_ofSlots, slotListGet_nil, ite_self]) hFresh r.cnode

/-- The install keeps every untyped record: a node is no untyped. -/
theorem installIrqNodes_getUntyped? {n : Nat} {ist : IntermediateState}
    (hFresh : irqNodesFresh n ist.state = true) :
    (installIrqNodes n ist).state.getUntyped? = ist.state.getUntyped? := by
  funext u
  rw [SystemState.getUntyped?_eq_bind, SystemState.getUntyped?_eq_bind]
  exact installIrqNodes_reader (·.bind KernelObject.untyped?) rfl hFresh u

/-- The install keeps every object in the store, and its tree. -/
theorem installIrqNodes_objectPresent {n : Nat} {ist : IntermediateState}
    (hFresh : irqNodesFresh n ist.state = true) (o : SeLe4n.ObjId)
    (h : ist.state.objectPresent o) : (installIrqNodes n ist).state.objectPresent o := by
  refine ⟨?_, SystemState.irqNodeIssued_of_lines
    (SystemState.irqSignalLines_of_cdt (installIrqNodes_cdt n ist)) o h.2⟩
  rcases installIrqNodes_objects_cases hFresh o with e | ⟨e0, -⟩
  · rw [e]; exact h.1
  · exact absurd e0 h.1

/-- The install keeps every capability's target kind backed: it adds empty nodes
at ids that held nothing and keeps every object the state holds. -/
theorem installIrqNodes_capTargetKindBacked {n : Nat} {ist : IntermediateState}
    (hFresh : irqNodesFresh n ist.state = true) (h : SeLe4n.Kernel.capTargetKindBacked ist.state) :
    SeLe4n.Kernel.capTargetKindBacked (installIrqNodes n ist).state := by
  intro oid o slot c hO hc
  have hS : (installIrqNodes n ist).state.slotCapAt ⟨oid, slot⟩ = some c := by
    rw [SystemState.slotCapAt_of_object hO]; exact hc
  rw [installIrqNodes_slotCapAt hFresh] at hS
  refine SeLe4n.Kernel.capTargetKindBackedAt_mono (fun rid hR => ?_) _ (h.slotCapAt hS)
  unfold SystemState.getReply? at hR ⊢
  cases e : ist.state.objects[rid.toObjId]? with
  | none => rw [e] at hR; exact absurd rfl hR
  | some o0 => rw [installIrqNodes_objects_of_some hFresh e]; rw [e] at hR; exact hR

/-- **The install keeps every capability's CNode geometry**: its capabilities
are the ones the state held, and a node it adds sits where nothing was, so no
capability names it (`hLive`); every other CNode is where it was. -/
theorem installIrqNodes_cnodeCapGeometry {n : Nat} {ist : IntermediateState}
    (hFresh : irqNodesFresh n ist.state = true)
    (hLive : ∀ r o, SystemState.namesAt ist.state.slotCapAt r o → ist.state.objectPresent o)
    (h : SeLe4n.Kernel.cnodeCapGeometry ist.state) :
    SeLe4n.Kernel.cnodeCapGeometry (installIrqNodes n ist).state := by
  intro oid o slot c hO hc
  have hS : (installIrqNodes n ist).state.slotCapAt ⟨oid, slot⟩ = some c := by
    rw [SystemState.slotCapAt_of_object hO]; exact hc
  rw [installIrqNodes_slotCapAt hFresh] at hS
  have hG := h.slotCapAt hS
  refine ⟨hG.1, fun id cn hT hC => ?_⟩
  have hPres := (hLive ⟨oid, slot⟩ id ⟨c, hS, by
    unfold Capability.namedObject; rw [hT]⟩).1
  have hC' := (SystemState.getCNode?_eq_some_iff _ _ _).mp hC
  rcases installIrqNodes_objects_cases hFresh id with e | ⟨e0, -⟩
  · rw [e] at hC'
    exact hG.2 id cn hT ((SystemState.getCNode?_eq_some_iff _ _ _).mpr hC')
  · exact absurd e0 hPres

/-- An empty node has the boot shape. -/
theorem irqNodeCNode_bootObjectShape : bootObjectShape (.cnode irqNodeCNode) :=
  bootSafeObject_bootObjectShape (bootSafeObjectCheck_sound _ (by decide +kernel))
    (fun _ h => nomatch h)

/-- **The install keeps the boot shape**: it adds empty nodes where nothing was,
and writes no thread, queue, notification, untyped, ASID or tree. -/
theorem installIrqNodes_bootStartShape {n : Nat} {ist : IntermediateState}
    (hFresh : irqNodesFresh n ist.state = true) (h : bootStartShape ist) :
    bootStartShape (installIrqNodes n ist) := by
  obtain ⟨hShape, hFields, hAsidShape, hUnt, ⟨rq, re, rp, hSch⟩, hRun, ⟨hNodup, hQ⟩, hBind,
    hMaps, hSCB⟩ := h
  have hTcb := installIrqNodes_getTcb? hFresh
  have hRootB : ∀ (id : SeLe4n.ObjId) (r' : VSpaceRoot),
      (installIrqNodes n ist).state.objects[id]? = some (KernelObject.vspaceRoot r') →
      ist.state.objects[id]? = some (KernelObject.vspaceRoot r') := fun id r' h => by
    rcases installIrqNodes_objects_cases hFresh id with e | ⟨-, e⟩
    · rw [e] at h; exact h
    · rw [e] at h; cases h
  have hPtB : ∀ (id : SeLe4n.ObjId) (t' : PageTableObject),
      (installIrqNodes n ist).state.objects[id]? = some (KernelObject.pageTable t') →
      ist.state.objects[id]? = some (KernelObject.pageTable t') := fun id t' h => by
    rcases installIrqNodes_objects_cases hFresh id with e | ⟨-, e⟩
    · rw [e] at h; exact h
    · rw [e] at h; cases h
  have hOF : SeLe4n.Kernel.Architecture.objectsFall ist.state (installIrqNodes n ist).state :=
    ⟨fun id r' h => ⟨r', hRootB id r' h, SeLe4n.Kernel.Architecture.rootFalls.refl _⟩,
      fun id t' h => ⟨t', hPtB id t' h, SeLe4n.Kernel.Architecture.entriesFall.refl _⟩⟩
  refine ⟨fun oid obj hObj => ?_,
    installIrqNodes_induct (fun i => bootQuiescentFields i.state) n
      (fun i e _ hq => createBootObject_bootQuiescentFields i e hq) ist hFields,
    asidShape_of_rootsKept (installIrqNodes_asidLookup hFresh) (fun oid root hr => ?_)
      (fun oid root hR => ?_) hAsidShape,
    untypedRegionsDisjoint_of_untyped_subset hUnt (congrArg CapDerivationTree.carves
      ((installIrqNodes_induct (fun i => bootQuiescentFields i.state) n
        (fun i e _ hq => createBootObject_bootQuiescentFields i e hq) ist hFields).1.trans hFields.1.symm)) fun oid ut hO => ?_,
    ⟨rq, re, rp, (installIrqNodes_scheduler n ist).trans hSch⟩,
    SystemState.runQueueRefined_of_frame
      (fun c t => SystemState.runLinkOn_of_getTcb? (hTcb t) c)
      (congrArg SchedulerState.runQueue (installIrqNodes_scheduler n ist))
      (congrArg SchedulerState.runQueueEnds (installIrqNodes_scheduler n ist)) hRun,
    ⟨by rw [installIrqNodes_scheduler]; exact hNodup, fun tid hm => ?_⟩,
    fun k => ?_,
    SystemState.liveMappingsRecorded.of_shrink
      (fun rid r' hR => by
        rcases installIrqNodes_objects_cases hFresh rid with e | ⟨-, e⟩
        · exact ⟨r', e.symm.trans hR, rfl,
            SeLe4n.Kernel.Architecture.leafWordsFall_of_objectsFall hOF rid⟩
        · rw [e] at hR; cases hR)
      (SystemState.mappingRecordsKept.of_fwd
        (fun r cap hc _ => ⟨r, cap, by rw [installIrqNodes_slotCapAt hFresh]; exact hc, rfl, rfl⟩)
        (fun fid f hf => ⟨f, installIrqNodes_objects_of_some hFresh hf, rfl, FrameObject.modeLe_refl _⟩))
      (SystemState.threadSlotsDrawnFrom.of_tcbSlots fun k => by
        rcases installIrqNodes_objects_cases hFresh k with e | ⟨e0, e⟩
        · rw [e]
        · rw [e, e0]; rfl)
      (.of_pools_eq (installIrqNodes_asidPools n ist)
        (SystemState.asidPoolView_congr (installIrqNodes_asidPools n ist)
          (installIrqNodes_asidPoolAt? hFresh)))
      (fun hT => SeLe4n.Kernel.Architecture.tableRefsRecorded_of_objectsFall hT hOF
        fun _ pt hp => ⟨pt, installIrqNodes_objects_of_some hFresh hp, rfl⟩)
      (fun hC => SeLe4n.Kernel.Architecture.clearTablesInvalid_of_tablesKept hC hPtB) hMaps,
    schedContextBindingConsistent_of_bindingKept (fun k hk => ?_) (fun k o hO => ?_) hSCB⟩
  · rcases installIrqNodes_objects_cases hFresh oid with e | ⟨-, e⟩
    · rw [e] at hObj; exact hShape oid obj hObj
    · rw [e] at hObj; cases hObj; exact irqNodeCNode_bootObjectShape
  · rcases installIrqNodes_objects_cases hFresh oid with e | ⟨e0, -⟩
    · rw [e]; exact hr
    · rw [e0] at hr; cases hr
  · rcases installIrqNodes_objects_cases hFresh oid with e | ⟨-, e⟩
    · rw [e] at hR; exact hR
    · rw [e] at hR; cases hR
  · rcases installIrqNodes_objects_cases hFresh oid with e | ⟨-, e⟩
    · rw [e] at hO; exact hO
    · rw [e] at hO; cases hO
  · rw [installIrqNodes_scheduler] at hm
    obtain ⟨tcb, ht, rest⟩ := hQ tid hm
    refine ⟨tcb, ?_, by rw [installIrqNodes_scheduler]; exact rest⟩
    rcases installIrqNodes_objects_cases hFresh tid.toObjId with e | ⟨e0, -⟩
    · rw [e]; exact ht
    · rw [e0] at ht; cases ht
  · have hB := fun k => installIrqNodes_reader SeLe4n.Kernel.notificationBindingCodes rfl hFresh k
    simp only [hB]
    exact hBind k
  · rcases installIrqNodes_objects_cases hFresh k with e | ⟨-, e⟩
    · rw [e]; exact hk
    · rw [e]; simp
  · rcases installIrqNodes_objects_cases hFresh k with e | ⟨e0, e⟩
    · exact .inl (e ▸ hO)
    · rw [e] at hO; cases hO
      exact .inr (.inr ⟨fun _ e => (by cases e), fun _ e => (by cases e),
        fun o₀ h₀ => (by rw [e0] at h₀; cases h₀)⟩)

/-- **The install keeps what the linking reads of the slots**: every slot's
capability, every untyped record, and every named object's presence. -/
theorem installIrqNodes_linkInputs {n : Nat} {ist : IntermediateState}
    (hFresh : irqNodesFresh n ist.state = true) (rs : List SlotRef)
    (hListed : bootSlotsListed rs ist.state)
    (hLive : ∀ r o, SystemState.namesAt ist.state.slotCapAt r o → ist.state.objectPresent o)
    (hUnique : ∀ u r r', SystemState.untypedCapAt ist.state.slotCapAt ist.state.getUntyped? r u →
      SystemState.untypedCapAt ist.state.slotCapAt ist.state.getUntyped? r' u → r = r')
    (hNamedU : ∀ r u, SystemState.namesAt ist.state.slotCapAt r u → ist.state.getUntyped? u ≠ none →
      SystemState.untypedCapAt ist.state.slotCapAt ist.state.getUntyped? r u) :
    let st := (installIrqNodes n ist).state
    bootSlotsListed rs st ∧
    (∀ r o, SystemState.namesAt st.slotCapAt r o → st.objectPresent o) ∧
    (∀ u r r', SystemState.untypedCapAt st.slotCapAt st.getUntyped? r u →
      SystemState.untypedCapAt st.slotCapAt st.getUntyped? r' u → r = r') ∧
    (∀ r u, SystemState.namesAt st.slotCapAt r u → st.getUntyped? u ≠ none →
      SystemState.untypedCapAt st.slotCapAt st.getUntyped? r u) := by
  intro st
  have hC : st.slotCapAt = ist.state.slotCapAt := installIrqNodes_slotCapAt hFresh
  have hU : st.getUntyped? = ist.state.getUntyped? := installIrqNodes_getUntyped? hFresh
  refine ⟨fun r hr => hListed r (by rw [← hC]; exact hr), fun r o hn => ?_, ?_, ?_⟩
  · rw [hC] at hn; exact installIrqNodes_objectPresent hFresh o (hLive r o hn)
  · rw [hC, hU]; exact hUnique
  · rw [hC, hU]; exact hNamedU

-- ============================================================================
-- The configured objects leave the nodes' ids free
-- ============================================================================

/-- An idle thread's slot is no interrupt node's. -/
theorem idleThreadId_toObjId_ne_irqNodeId (c : SeLe4n.Kernel.Concurrency.CoreId) {l : Nat}
    (hl : l < InterruptLineSet.capacity) :
    (SeLe4n.Kernel.idleThreadId c).toObjId ≠ irqNodeId l := by
  intro h
  have hcap : InterruptLineSet.capacity < 2 ^ 31 := by decide
  have h1 : (SeLe4n.Kernel.idleThreadId c).val = (irqNodeId l).val := congrArg SeLe4n.ObjId.val h
  rw [SeLe4n.Kernel.idleThreadId_val] at h1
  have hlt : 28678 + l < 2 ^ 32 := by omega
  have hN : (irqNodeId l).val = irqNodeIdBase + l := by
    unfold irqNodeId; split
    · exact SeLe4n.ObjId.val_ofNat (by unfold irqNodeIdBase; omega)
    · exfalso; unfold irqNodeIdBase at *; omega
  rw [hN] at h1
  simp only [SeLe4n.Kernel.idleThreadIdBase, irqNodeIdBase] at h1
  have hl' : l < 320 := hl
  generalize c.val = k at h1
  omega

/-- **WS-SX SX60.2**: no idle context sits at an interrupt node's id. -/
theorem idleSchedContextId_toObjId_ne_irqNodeId (c : SeLe4n.Kernel.Concurrency.CoreId) {l : Nat}
    (hl : l < InterruptLineSet.capacity) :
    (SeLe4n.Kernel.idleSchedContextId c).toObjId ≠ irqNodeId l := by
  intro h
  have hcap : InterruptLineSet.capacity < 2 ^ 31 := by decide
  have h1 : (SeLe4n.Kernel.idleSchedContextId c).val = (irqNodeId l).val :=
    congrArg SeLe4n.ObjId.val h
  rw [SeLe4n.Kernel.idleSchedContextId_val] at h1
  have hN : (irqNodeId l).val = irqNodeIdBase + l := by
    unfold irqNodeId; split
    · exact SeLe4n.ObjId.val_ofNat (by unfold irqNodeIdBase; omega)
    · exfalso; unfold irqNodeIdBase at *; omega
  rw [hN] at h1
  simp only [SeLe4n.Kernel.idleThreadIdBase, irqNodeIdBase] at h1
  have hl' : l < 320 := hl
  have hM := SeLe4n.Kernel.Concurrency.numCores_le_max
  unfold SeLe4n.Kernel.Concurrency.maxCoreCount at hM
  generalize c.val = k at h1
  omega

/-- **The idle boot of a configuration that reserves the nodes' ids holds no
object at any of them.** -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_irqNode_none
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (base : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok base)
    {l : Nat} (hl : l < InterruptLineSet.capacity) :
    base.state.objects[irqNodeId l]? = none := by
  have hN := isIrqNodeObjId_irqNodeId (count := InterruptLineSet.capacity) hl (by decide)
  cases hChecked : bootFromPlatformChecked config with
  | error e =>
    rw [bootFromPlatformCheckedWithIdleThreadsFor_rejects_invalid cores config e hChecked] at h
    cases h
  | ok ist0 =>
    have hRes := config.wellFormed_irqNodeIdsReserved
      (bootFromPlatformChecked_ok_shape config ist0 hChecked).1
    simp only [irqNodeIdsReserved, Bool.and_eq_true] at hRes
    obtain ⟨hObjs, hRoot⟩ := hRes
    rw [List.all_eq_true] at hObjs
    have hNd := bootFromPlatformCheckedWithIdleThreadsFor_ok_nodup cores config base h
    rw [bootFromPlatformCheckedWithIdleThreadsFor_map_ok cores config ist0 hChecked
      (bootFromPlatformCheckedWithIdleThreadsFor_ok_affinitiesDeclared cores config base h)
      hNd] at h
    injection h with h
    subst h
    rw [foldl_storeIdleThread_objects_frame_of_not_idle _ _ _
      (fun c _ => idleThreadId_toObjId_ne_irqNodeId c hl)
      (fun c _ => idleSchedContextId_toObjId_ne_irqNodeId c hl)]
    obtain ⟨_, _, hShape⟩ := bootFromPlatformChecked_ok_shape config ist0 hChecked
    cases hO : ist0.state.objects[irqNodeId l]? with
    | none => rfl
    | some obj =>
      exfalso
      have hCfg : (bootFromPlatform config).state.objects[irqNodeId l]? = some obj → False :=
        fun hB => by
          obtain ⟨e, he, hid, -⟩ := bootFromPlatform_objects_of_config config _ obj hB
          have := hObjs e he
          rw [hid, hN] at this
          simp at this
      rcases hShape with ⟨_, rfl⟩ | ⟨entry, hE, rfl⟩
      · rw [bootEnableInterruptsOp_objects_eq] at hO; exact hCfg hO
      · rw [bootEnableInterruptsOp_objects_eq] at hO
        by_cases hEq : entry.id = irqNodeId l
        · rw [hE] at hRoot
          simp [Option.all, hEq, hN] at hRoot
        · rw [installBootVSpaceRoot_objects_ne _ _ _ _ hEq] at hO; exact hCfg hO

end SeLe4n.Platform.Boot
