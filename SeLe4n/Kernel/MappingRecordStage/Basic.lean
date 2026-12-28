-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.MappingRecordPreservation
import SeLe4n.Kernel.Lifecycle.Invariant.PagesBelowFreeIndex

/-! # A step that keeps the live mappings recorded

`SystemState.liveMappingsRecorded` (`Model/MappingRecords.lean`) reads the
objects alone: every root's ASID, translations and epochs, every frame's base and
every slot's capability.  A `MappingStage` is a step that, from a state whose
object store keeps its table invariant, reaches one that keeps it too, keeps
the mappings recorded and keeps the bookkeeping ghosts in agreement with the
objects (`SystemState.bookkeepingAgrees`, WS-UC UC2).  Stages compose
(`MappingStage.trans`), so a kernel entry's proof is the composition of its
steps' stages.

Most steps keep every object's kind and mapping facts and every thread's slots,
write no CNode and move no ghost (`kindPreservingWrite`); their stage is
`MappingStage.of_kindPreservingWrite`.  A step that writes no object states
that it moves no ghost (`ghostsKept`, closed by `ghosts_kept` for a record
update that leaves the three fields alone).  The steps that write a slot or a mapping
are proven in `Kernel/MappingRecordPreservation.lean` and
`Capability/Invariant/Preservation/MappingRecords.lean`.
-/

namespace SeLe4n.Model.SystemState

/-- WS-SX SX53.2 part 8: closes a `ghostsKept` goal under a hypothesis that the
step keeps every ASID pool object, for a stage that derives that hypothesis
itself (`MappingStage.insert`): the six other ghosts as `ghosts_kept` closes
them, the pool objects from the hypothesis. -/
macro "ghosts_kept_given_pools" : tactic => `(tactic| (intro hP; first
  | ghosts_kept
  | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hP⟩ <;> ghost_field_kept)
  | (subst_vars; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hP⟩ <;> ghost_field_kept)))

/-- Closes a goal that a step leaves the physical writes owed as they were: a
record update that leaves the ledger alone, or a hypothesis in context. -/
macro "pending_kept" : tactic => `(tactic| first
  | rfl
  | assumption
  | (subst_vars; rfl)
  | exact (SeLe4n.Model.storeObject_pendingPhysicalWrites_eq _ _ _ _ (by assumption))
  | (simp only [SeLe4n.Model.SystemState.pendingPhysicalWrites]; done))

/-- **WS-UC UC8.2: what a step owes the hardware's cleared bytes, under `H`**:
from a state whose owned pages lie below every free index
(`Kernel.pagesBelowFreeIndex`), it reaches one whose do too, and it owes
`HwStepKeepsCleared` over the writes it appends (`Kernel.ClearedStage`).  `H`
is what the retype's carve and reset need of the state they start from (the
retype's premises, WS-PK's carry); every other step owes this without it, and a
stage read with `H := False` (`MappingStage.preserves` and its siblings) asks
nothing. -/
def PageStep (H : Prop) (st st' : SystemState) : Prop :=
  H → SeLe4n.Kernel.pagesBelowFreeIndex st →
    SeLe4n.Kernel.pagesBelowFreeIndex st' ∧ SeLe4n.Kernel.ClearedStage st st'

namespace PageStep

variable {H : Prop} {st st' st'' : SystemState}

/-- A step owes nothing under a false premise. -/
theorem ofFalse : PageStep False st st' := fun h => h.elim

theorem refl (st : SystemState) : PageStep H st st := fun _ hP =>
  ⟨hP, SeLe4n.Kernel.ClearedStage.of_pending_eq rfl (SeLe4n.Kernel.requiredFrom.refl st)⟩

theorem trans (h1 : PageStep H st st') (h2 : PageStep H st' st'') : PageStep H st st'' :=
  fun hH hP =>
    let ⟨hP', c1⟩ := h1 hH hP
    let ⟨hP'', c2⟩ := h2 hH hP'
    ⟨hP'', c1.trans c2⟩

/-- **A step that records nothing, requires no new byte and owns no new page.** -/
theorem of_kept (hR : SeLe4n.Kernel.requiredFrom st st') (hPg : SeLe4n.Kernel.pagesFrom st st')
    (hW : st'.pendingPhysicalWrites = st.pendingPhysicalWrites) : PageStep H st st' :=
  fun _ hP => ⟨hP.of_from hR hPg, SeLe4n.Kernel.ClearedStage.of_pending_eq hW hR⟩

/-- A step that records nothing and keeps every object's mapping facts. -/
theorem of_mappingFactsKept (hK : st.mappingFactsKept st')
    (hW : st'.pendingPhysicalWrites = st.pendingPhysicalWrites) : PageStep H st st' :=
  of_kept (SeLe4n.Kernel.requiredFrom_of_mappingFactsKept hK)
    (SeLe4n.Kernel.pagesFrom_of_mappingFactsKept hK) hW

/-- A step that records nothing and keeps the objects. -/
theorem of_objects_eq (hO : st'.objects = st.objects)
    (hW : st'.pendingPhysicalWrites = st.pendingPhysicalWrites) : PageStep H st st' :=
  of_kept (SeLe4n.Kernel.requiredFrom_of_objects_eq hO) (SeLe4n.Kernel.pagesFrom_of_objects_eq hO) hW

/-- **A step that keeps the objects and records writes storing no byte**: a
controller write such as an interrupt mask. -/
theorem of_objects_eq_noStores {ws : List SeLe4n.Kernel.Architecture.PhysicalWrite}
    (hO : st'.objects = st.objects)
    (hW : st'.pendingPhysicalWrites = st.pendingPhysicalWrites ++ ws)
    (hNS : ∀ w ∈ ws, ∀ a, ¬ w.stores a) : PageStep H st st' :=
  fun _ hP => ⟨hP.of_from (SeLe4n.Kernel.requiredFrom_of_objects_eq hO)
      (SeLe4n.Kernel.pagesFrom_of_objects_eq hO),
    SeLe4n.Kernel.ClearedStage.of_noStores hW hNS
      fun a h => .inl (SeLe4n.Kernel.requiredFrom_of_objects_eq hO a h)⟩

/-- A step from a state with the same objects and the same owed writes is a step
from this one. -/
theorem of_objects_eq_left {st0 : SystemState} (hO : st0.objects = st.objects)
    (hW : st0.pendingPhysicalWrites = st.pendingPhysicalWrites) (h : PageStep H st0 st') :
    PageStep H st st' :=
  (of_objects_eq hO hW).trans h

/-- **A step whose recorded stores land in pages its start owns**: it requires no
new byte, owns no new page, and every byte a write it appends stores into lies
in a page `st` owns, so below every free index of `st`. -/
theorem of_stores {ws : List SeLe4n.Kernel.Architecture.PhysicalWrite} (hR : SeLe4n.Kernel.requiredFrom st st')
    (hPg : SeLe4n.Kernel.pagesFrom st st')
    (hW : st'.pendingPhysicalWrites = st.pendingPhysicalWrites ++ ws)
    (hC : ∀ w ∈ ws, ∀ a, w.stores a → st.objectPage a) : PageStep H st st' :=
  fun _ hP => ⟨hP.of_from hR hPg,
    SeLe4n.Kernel.ClearedStage.of_confined hW hR fun w hw a hs => hP a (hC w hw a hs)⟩

end PageStep

/-- **A step that keeps the live mappings recorded**: from a state whose object
store keeps its table invariant, it reaches one that keeps it too, the mappings
stay recorded, the bookkeeping stays in agreement with the objects, and, under
`H`, it owes the hardware's cleared bytes their step (`PageStep`). -/
def MappingStage (H : Prop) (st st' : SystemState) : Prop :=
  st.objects.invExt → st'.objects.invExt ∧ (st.liveMappingsRecorded → st'.liveMappingsRecorded) ∧
    (st.bookkeepingAgrees → st'.bookkeepingAgrees) ∧ PageStep H st st'

namespace MappingStage

variable {H : Prop} {st st' st'' : SystemState}

theorem refl (st : SystemState) : MappingStage H st st := fun h => ⟨h, id, id, .refl st⟩

theorem trans (h1 : MappingStage H st st') (h2 : MappingStage H st' st'') :
    MappingStage H st st'' :=
  fun hI =>
    let ⟨hI', hL', hB', hP'⟩ := h1 hI
    let ⟨hI'', hL'', hB'', hP''⟩ := h2 hI'
    ⟨hI'', hL'' ∘ hL', hB'' ∘ hB', hP'.trans hP''⟩

/-- **WS-UC UC8.2: a stage owes the hardware's cleared bytes their step**, from
a state whose store keeps its table invariant. -/
theorem pageStep (h : MappingStage H st st') (hI : st.objects.invExt) : PageStep H st st' :=
  (h hI).2.2.2

/-- **A stage keeps the mappings recorded.** -/
theorem preserves (h : MappingStage H st st') (hI : st.objects.invExt)
    (hL : st.liveMappingsRecorded) : st'.liveMappingsRecorded :=
  (h hI).2.1 hL

/-- WS-UC UC2: **a stage keeps the bookkeeping in agreement with the objects.** -/
theorem bookkeeping (h : MappingStage H st st') (hI : st.objects.invExt)
    (hB : st.bookkeepingAgrees) : st'.bookkeepingAgrees :=
  (h hI).2.2.1 hB

/-- A stage keeps the store's table invariant. -/
theorem invExt (h : MappingStage H st st') (hI : st.objects.invExt) : st'.objects.invExt :=
  (h hI).1

/-- A step that keeps the store's table invariant and every object's kind and
mapping facts, and moves no bookkeeping ghost. -/
theorem of_kindPreservingWrite_page (hI : st.objects.invExt → st'.objects.invExt)
    (hK : st.objects.invExt → kindPreservingWrite st st')
    (hP : st.objects.invExt → PageStep H st st') :
    MappingStage H st st' :=
  fun h => ⟨hI h, fun hL => liveMappingsRecorded.of_kindPreservingWrite (hK h) h hL,
    fun hB => hB.of_kept (.of_kindPreserving (hK h)), hP h⟩

/-- A step that keeps the store's table invariant and every object's kind and
mapping facts, moves no bookkeeping ghost and records nothing. -/
theorem of_kindPreservingWrite (hI : st.objects.invExt → st'.objects.invExt)
    (hK : st.objects.invExt → kindPreservingWrite st st')
    (hW : st'.pendingPhysicalWrites = st.pendingPhysicalWrites := by pending_kept) :
    MappingStage H st st' :=
  of_kindPreservingWrite_page hI hK fun h => .of_mappingFactsKept (hK h).mappingFactsKept hW

/-- A step that writes no object, and none of the bookkeeping ghosts. -/
theorem of_objects_eq_page (hO : st'.objects = st.objects)
    (hG : ghostsKept st' st) (hP : PageStep H st st') :
    MappingStage H st st' :=
  fun h => ⟨hO ▸ h, fun hL => hL.of_objects_eq hO (.of_objects_eq hG.asidPools hO),
    fun hB => hB.of_kept (.of_objects_eq hO hG.index hG.indexSet hG.types hG.pools), hP⟩

/-- A step that writes no object, none of the bookkeeping ghosts, and records
nothing. -/
theorem of_objects_eq (hO : st'.objects = st.objects)
    (hG : ghostsKept st' st := by ghosts_kept)
    (hW : st'.pendingPhysicalWrites = st.pendingPhysicalWrites := by pending_kept) :
    MappingStage H st st' :=
  of_objects_eq_page hO hG (.of_objects_eq hO hW)

/-- A stage from a state with the same objects and ghosts is a stage from this
one: the relation reads the objects and the ghosts alone. -/
theorem of_objects_eq_left {st0 : SystemState} (hO : st0.objects = st.objects)
    (h : MappingStage H st0 st') (hG : ghostsKept st0 st := by ghosts_kept)
    (hW : st0.pendingPhysicalWrites = st.pendingPhysicalWrites := by pending_kept) :
    MappingStage H st st' :=
  fun hI => let ⟨hI', hL, hB, hP⟩ := h (hO ▸ hI)
    ⟨hI', fun hL0 => hL (hL0.of_objects_eq hO (.of_objects_eq hG.asidPools hO)),
      fun hB0 => hB (hB0.of_kept (.of_objects_eq hO hG.index hG.indexSet hG.types
        hG.pools)), .of_objects_eq_left hO hW hP⟩

/-- A step whose objects agree with the pre-state's off the threads' run-queue
links. -/
theorem of_objectsAgreeOffRunLinks (hI : st.objects.invExt → st'.objects.invExt)
    (hA : objectsAgreeOffRunLinks st' st) (hG : ghostsKept st' st := by ghosts_kept)
    (hW : st'.pendingPhysicalWrites = st.pendingPhysicalWrites := by pending_kept) :
    MappingStage H st st' :=
  of_kindPreservingWrite hI (fun _ => hA.kindPreserving hG) hW

/-- A step whose objects agree with the pre-state's off the scheduler links —
the run-queue links and the contexts' release-queue fields. -/
theorem of_objectsAgreeOffSchedulerLinks (hI : st.objects.invExt → st'.objects.invExt)
    (hA : objectsAgreeOffSchedulerLinks st' st) (hG : ghostsKept st' st := by ghosts_kept)
    (hW : st'.pendingPhysicalWrites = st.pendingPhysicalWrites := by pending_kept) :
    MappingStage H st st' :=
  of_kindPreservingWrite hI (fun _ => hA.kindPreserving hG) hW

/-- A step that keeps the store's table invariant and every object's mapping
facts (`SystemState.mappingFactsKept`), and moves no bookkeeping ghost: a write
that may also move binding codes, untyped records or table back-links. -/
theorem of_mappingFactsKept_page (hI : st.objects.invExt → st'.objects.invExt)
    (hK : st.objects.invExt → st.mappingFactsKept st')
    (hG : ghostsKept st' st) (hP : st.objects.invExt → PageStep H st st') :
    MappingStage H st st' :=
  fun h => ⟨hI h, fun hL => hL.of_mappingFactsKept (hK h)
      (.of_pools_eq hG.asidPools (hG.asidPoolView h)),
    fun hB => hB.of_kept
    ⟨hG.index, hG.indexSet, hG.types, fun x => by
      rcases hK h x with e | ⟨pre, post, hp, hq, ht, -⟩
      · rw [e]
      · rw [hp, hq]; simp [ht], hG.objectsCapacity, hG.pools⟩, hP h⟩

/-- A step that keeps the store's table invariant and every object's mapping
facts, moves no bookkeeping ghost and records nothing. -/
theorem of_mappingFactsKept (hI : st.objects.invExt → st'.objects.invExt)
    (hK : st.objects.invExt → st.mappingFactsKept st')
    (hG : ghostsKept st' st := by ghosts_kept)
    (hW : st'.pendingPhysicalWrites = st.pendingPhysicalWrites := by pending_kept) :
    MappingStage H st st' :=
  of_mappingFactsKept_page hI hK hG fun h => .of_mappingFactsKept (hK h) hW

/-- WS-ZA ZA5.11: a step whose store agrees with the pre-state's off the taint
words — the taint step. -/
theorem of_objectsAgreeOffTaint (hI : st.objects.invExt → st'.objects.invExt)
    (hA : st.objectsAgreeOffTaint st') (hG : ghostsKept st' st := by ghosts_kept)
    (hW : st'.pendingPhysicalWrites = st.pendingPhysicalWrites := by pending_kept) :
    MappingStage H st st' :=
  of_mappingFactsKept hI (fun _ => .of_objectsAgreeOffTaint hA) hG hW

/-- One store of an object of the kind it replaces, not a CNode, with the
replaced object's thread slots and mapping facts. -/
theorem storeObject {k : SeLe4n.ObjId} {obj pre : KernelObject}
    (hS : SeLe4n.Model.storeObject k obj st = .ok ((), st')) (hPre : st.objects[k]? = some pre)
    (hKind : obj.objectType = pre.objectType)
    (hNotCnode : obj.objectType ≠ KernelObjectType.cnode)
    (hSlots : obj.tcbSlots = pre.tcbSlots := by rfl)
    (hMapping : obj.mappingView = pre.mappingView := by rfl)
    (hNotPool : obj.objectType ≠ KernelObjectType.asidPool := by not_asid_pool) :
    MappingStage H st st' :=
  of_mappingFactsKept (fun h => storeObject_preserves_objects_invExt _ _ _ _ h hS)
    (fun h => mappingFactsKept_storeObject h hS hPre hKind hNotCnode hSlots hMapping)
    (.storeObject_sameKind hS hPre hKind.symm hNotPool)
    (SeLe4n.Model.storeObject_pendingPhysicalWrites_eq _ _ _ _ hS)

/-- One raw insert of an object of the kind it replaces, not a CNode, with the
replaced object's thread slots and mapping facts. -/
theorem insert {k : SeLe4n.ObjId} {obj pre : KernelObject}
    (hO : st'.objects = st.objects.insert k obj) (hPre : st.objects[k]? = some pre)
    (hKind : obj.objectType = pre.objectType)
    (hNotCnode : obj.objectType ≠ KernelObjectType.cnode)
    (hSlots : obj.tcbSlots = pre.tcbSlots := by rfl)
    (hMapping : obj.mappingView = pre.mappingView := by rfl)
    (hNotPool : obj.objectType ≠ KernelObjectType.asidPool := by not_asid_pool)
    (hG : poolsKeptFrom st' st → ghostsKept st' st := by ghosts_kept_given_pools)
    (hW : st'.pendingPhysicalWrites = st.pendingPhysicalWrites := by pending_kept) :
    MappingStage H st st' := by
  have hInv : st.objects.invExt → st'.objects.invExt :=
    fun h => hO ▸ ObjectStore.invExt_insert st.objects k obj h
  have hP : poolsKeptFrom st' st := fun h => ⟨hInv h, fun oid => by
    have hAt : st'.objects[k]? = some obj := by
      rw [hO]
      exact ObjectStore.getElem?_insert_self st.objects k obj h
    refine SystemState.asidPoolAt?_of_pointwise hPre hAt (fun j hj => ?_) (hKind ▸ hNotPool) hNotPool oid
    rw [hO]
    exact ObjectStore.getElem?_insert_ne st.objects obj hj h⟩
  exact of_mappingFactsKept hInv
    (fun h j => by
      rw [hO]
      by_cases hj : k = j
      · subst hj
        refine .inr ⟨pre, obj, ?_, ObjectStore.getElem?_insert_self st.objects k obj h,
          hKind, hNotCnode, hSlots, hMapping⟩
        exact hPre
      · exact .inl (ObjectStore.getElem?_insert_ne st.objects obj (Ne.symm hj) h)) (hG hP) hW

/-- A witnessed in-place rewrite (`rewriteObject`: same kind, never a CNode)
keeping the object's thread slots and mapping facts. -/
theorem rewriteObject (id : SeLe4n.ObjId) (new : KernelObject) (hA : st.rewriteAdmissible id new)
    (hSlots : ∀ old, st.objects[id]? = some old → new.tcbSlots = old.tcbSlots)
    (hMapping : ∀ old, st.objects[id]? = some old →
      new.mappingView = old.mappingView := by intro old _; cases old <;> rfl) :
    MappingStage H st (st.rewriteObject id new hA) := by
  have hG : ghostsKept (st.rewriteObject id new hA) st :=
    ⟨rfl, rfl, rfl, by unfold SystemState.rewriteObject; capacity_kept, ⟨rfl, rfl⟩, rfl,
      .rewriteObject st id new hA⟩
  obtain ⟨pre, hPre, hKind, hNeutral⟩ := hA
  refine insert (pre := pre) rfl hPre hKind.symm ?_ (hSlots pre hPre) (hMapping pre hPre) ?_
    (fun _ => hG)
  · intro hCn
    rw [hCn] at hNeutral
    exact absurd hNeutral (by simp [KernelObjectType.rewriteNeutral])
  · intro hPl
    rw [hPl] at hNeutral
    exact absurd hNeutral (by simp [KernelObjectType.rewriteNeutral])

/-- A thread rewritten in place, keeping its space slots. -/
theorem rewriteObject_tcb {tid : SeLe4n.ThreadId} {t : TCB} (h : st.getTcb? tid = some t)
    (t' : TCB) (hS : t'.spaceCells = t.spaceCells ∧ t'.spaceLinks = t.spaceLinks := by exact ⟨rfl, rfl⟩)
    (hA : st.rewriteAdmissible tid.toObjId (.tcb t') := rewriteAdmissible_tcb h t') :
    MappingStage H st (st.rewriteObject tid.toObjId (.tcb t') hA) :=
  rewriteObject _ _ hA (fun old hOld => by
    rw [(getTcb?_eq_some_iff st tid t).mp h] at hOld; cases hOld
    simp only [KernelObject.tcbSlots, hS.1, hS.2]) fun old hOld => by
    rw [(getTcb?_eq_some_iff st tid t).mp h] at hOld; cases hOld; rfl

/-- A stage that holds from a pre-state whose store keeps its table invariant. -/
theorem of_invExt (h : st.objects.invExt → MappingStage H st st') : MappingStage H st st' :=
  fun hI => h hI hI

theorem of_eq (h : st' = st) : MappingStage H st st' := by subst h; exact refl _

/-- A stage to a pair's state is a stage to whatever state the pair is matched
against. -/
theorem of_fst_eq {α : Type} {p : SystemState × α} {r : α} (s : MappingStage H st p.1)
    (h : p = (st', r)) : MappingStage H st st' := by
  subst h; exact s

/-- A step keeping the store's table invariant whose preservation holds on such
a state. -/
theorem of_preserves (hI : st.objects.invExt → st'.objects.invExt)
    (h : st.objects.invExt → st.liveMappingsRecorded → st'.liveMappingsRecorded)
    (hB : st.objects.invExt → st.bookkeepingAgrees → st'.bookkeepingAgrees)
    (hP : st.objects.invExt → PageStep H st st') :
    MappingStage H st st' :=
  fun hI0 => ⟨hI hI0, h hI0, hB hI0, hP hI0⟩

end MappingStage

end SeLe4n.Model.SystemState

