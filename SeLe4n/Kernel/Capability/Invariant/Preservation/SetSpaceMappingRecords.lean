-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Capability.Invariant.Preservation.ThreadSpaceCopy
import SeLe4n.Kernel.Capability.Invariant.Preservation.MappingRecords

/-! # The thread-space set keeps every live mapping recorded

seL4's `TCB_SetSpace` deletes a thread's old CSpace and VSpace root capabilities
and inserts derived copies of the new ones.  Here each slot set
(`threadSlotCopied`) clears the slot and writes the copy without unmapping what
the old capability records.  That loses no record of a live mapping because no
thread's space slot holds one (`SystemState.threadSlotsRecordNoMapping`, the
second half of `SystemState.liveMappingsRecorded`): the copy carries none
(`TCB.spaceCopyOf`, as seL4's `deriveCap` clears a frame capability's mapped
address), so the slot keeps holding none.

The retire that follows each slot set (`threadSlotSet`) erases the object the
old capability was the last capability to, which no slot names after the copy
(`threadSlotCopied_retireTargetUnnamed`); a frame witnessing a live mapping is
named by its witness, so it is not that object
(`retireFinalObject_preserves_liveMappingsRecorded`).  The zombie loop's passes
before the set are finalising deletes and finalisations, which keep the records
on a state whose capability invariants and teardown well-formedness hold
(`mappingRecordsCarried`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- The capability a space slot is set from records no mapping. -/
@[simp] theorem TCB.spaceCopyOf_mapping (cap : Capability) (rights : AccessRightSet)
    (data : UInt64) :
    (TCB.spaceCopyOf cap rights data).mapping = none := rfl

/-- **The retire keeps every page table but its target**: it erases only its
target among the objects that are neither untyped nor ASID pools. -/
theorem retireFinalObject_keeps_pageTable (ec : Concurrency.CoreId) (target recorder : UInt64)
    (st : SystemState) (hInv : st.objects.invExt) {x : SeLe4n.ObjId} {pt : PageTableObject}
    (hp : st.objects[x]? = some (.pageTable pt)) :
    (retireFinalObject ec target recorder st).objects[x]? = some (.pageTable pt) ∨
      (target ≠ 0 ∧ x = (⟨target⟩ : SeLe4n.ObjId)) := by
  by_cases h0 : target = 0
  · subst h0; rw [retireFinalObject_zero]; exact .inl hp
  rcases (retireFinalObject_frame ec target recorder st hInv).2.2.2.2 x with
    e | ⟨hx, -, -⟩ | ⟨U, U', -, hU, -⟩ | ⟨_, _, _, -, -, -, hP, -, -⟩
  · rw [e]; exact .inl hp
  · exact .inr ⟨h0, hx⟩
  · rw [hp] at hU; cases hU
  · rw [hp] at hP; cases hP

/-- **The retire keeps the mappings recorded when no slot names its target and
its target is no page table**: it keeps every slot's capability, every root it
does not erase and every page table, so every root's leaf words and every
table's slot; and it erases only its target among the frames, which a frame
witnessing a live mapping is not, its witness naming it.  A thread slot's set
retires no page table (`threadSlotRetireTarget_not_pageTable`): a page table's
retire needs its detach first, which only the finalising delete runs. -/
theorem retireFinalObject_preserves_liveMappingsRecorded (ec : Concurrency.CoreId)
    (target recorder : UInt64) (st : SystemState) (hInv : st.objects.invExt)
    (hNamed : target ≠ 0 →
      ∀ r, ¬ SystemState.namesAt st.slotCapAt r (⟨target⟩ : SeLe4n.ObjId))
    (hPT : target ≠ 0 → ∀ pt : PageTableObject,
      st.objects[(⟨target⟩ : SeLe4n.ObjId)]? ≠ some (.pageTable pt))
    (hL : st.liveMappingsRecorded) :
    (retireFinalObject ec target recorder st).liveMappingsRecorded := by
  have hRoot : ∀ (oid : SeLe4n.ObjId) (R : VSpaceRoot),
      (retireFinalObject ec target recorder st).objects[oid]? = some (.vspaceRoot R) →
      st.objects[oid]? = some (.vspaceRoot R) := fun oid R h =>
    retireFinalObject_back ec target recorder st hInv h (fun _ e => KernelObject.noConfusion e)
  have hPtB : ∀ (oid : SeLe4n.ObjId) (pt : PageTableObject),
      (retireFinalObject ec target recorder st).objects[oid]? = some (.pageTable pt) →
      st.objects[oid]? = some (.pageTable pt) := fun oid pt h =>
    retireFinalObject_back ec target recorder st hInv h (fun _ e => KernelObject.noConfusion e)
  have hPtF : ∀ (oid : SeLe4n.ObjId) (pt : PageTableObject),
      st.objects[oid]? = some (.pageTable pt) →
      (retireFinalObject ec target recorder st).objects[oid]? = some (.pageTable pt) := by
    intro oid pt hp
    rcases retireFinalObject_keeps_pageTable ec target recorder st hInv hp with h | ⟨h0, hx⟩
    · exact h
    · subst hx; exact absurd hp (hPT h0 pt)
  have hFall : SeLe4n.Kernel.Architecture.objectsFall st (retireFinalObject ec target recorder st) :=
    ⟨fun id r' h => ⟨r', hRoot id r' h, SeLe4n.Kernel.Architecture.rootFalls.refl r'⟩,
      fun id t' h => ⟨t', hPtB id t' h, SeLe4n.Kernel.Architecture.entriesFall.refl _⟩⟩
  refine ⟨fun rid r' v p perms e hR hB hM hE => ?_,
    hL.2.1.of_drawnFrom (retireFinalObject_threadSlotsDrawnFrom ec target recorder st hInv),
    SeLe4n.Kernel.Architecture.tableRefsRecorded_of_objectsFall hL.2.2.1 hFall
      (fun id pt hp => ⟨pt, hPtF id pt hp, rfl⟩),
    SeLe4n.Kernel.Architecture.clearTablesInvalid_of_tablesKept hL.2.2.2 hPtB⟩
  obtain ⟨s, cap, fid, f, hc, ht, hf, hb, hq, hmap⟩ := hL.1 rid r' v p perms e (hRoot rid r' hR)
    (retireFinalObject_asidLookup_sub ec target recorder st hInv _ _ hB)
    (SeLe4n.Kernel.Architecture.leafTranslationAt?_of_fall
      (SeLe4n.Kernel.Architecture.leafWordsFall_of_objectsFall hFall rid) hM)
    (SeLe4n.Kernel.Architecture.leafEntryLive_of_fall
      (SeLe4n.Kernel.Architecture.leafWordsFall_of_objectsFall hFall rid) hE)
  refine ⟨s, cap, fid, f, ?_, ht, ?_, hb, hq, hmap⟩
  · rw [retireFinalObject_slotCapAt ec target recorder st hInv]; exact hc
  · rcases retireFinalObject_keeps_frame ec target recorder st hInv hf with hk | ⟨hT, hx⟩
    · exact hk
    · exact absurd ⟨cap, hc, by rw [← hx]; simp [Capability.namedObject, ht]⟩ (hNamed hT s)

/-- **A slot copy draws every thread slot from the pre-state**: every other
object agrees off its derivation links, and the thread's slot holds the copy,
which records nothing, or nothing. -/
theorem threadSlotCopied_threadSlotsDrawnFrom {st : SystemState} {tid : SeLe4n.ThreadId}
    {t : TCB} (hObjInv : st.objects.invExt) (hT : st.getTcb? tid = some t) (slot : SeLe4n.Slot)
    (srcCNode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (rights : AccessRightSet) (data : UInt64) :
    SystemState.threadSlotsDrawnFrom st (threadSlotCopied st tid slot srcCNode srcSlot rights data) := by
  obtain ⟨hFar, t', hT', hW⟩ := threadSlotCopied_frame hObjInv hT slot srcCNode srcSlot rights data
  have hPre := (SystemState.getTcb?_eq_some_iff st tid t).mp hT
  intro k t2 s c hT2 hc
  by_cases hk : k = tid.toObjId
  · subst hk
    rw [(SystemState.getTcb?_eq_some_iff _ tid t').mp hT'] at hT2
    cases hT2
    rw [← TCB.spaceSlotCap_withoutLinks, hW, TCB.spaceSlotCap_withoutLinks] at hc
    split at hc
    · exact .inr ⟨t, hPre, TCB.spaceSlotCap_removeSpaceCap_back hc⟩
    · rcases TCB.spaceSlotCap_insertSpaceCap_back hc with rfl | hc'
      · exact .inl (TCB.spaceCopyOf_mapping _ _ _)
      · exact .inr ⟨t, hPre, TCB.spaceSlotCap_removeSpaceCap_back hc'⟩
  · rcases hFar k hk with e | ⟨cn, cn', h1, h2, hw⟩ | ⟨t0, t0', h1, h2, hw⟩
    · exact .inr ⟨t2, e ▸ hT2, hc⟩
    · rw [hT2] at h2; cases h2
    · rw [hT2] at h2; cases h2
      exact .inr ⟨t0, h1, by
        rw [← TCB.spaceSlotCap_withoutLinks, ← hw, TCB.spaceSlotCap_withoutLinks]; exact hc⟩

/-- WS-SX SX53.2 part 8: **a slot copy binds what it bound**, through the same
pool objects. -/
theorem threadSlotCopied_asidBindingsSub {st : SystemState} {tid : SeLe4n.ThreadId} {t : TCB}
    (hObjInv : st.objects.invExt) (hT : st.getTcb? tid = some t) (slot : SeLe4n.Slot)
    (srcCNode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (rights : AccessRightSet) (data : UInt64) :
    SystemState.asidBindingsSub st (threadSlotCopied st tid slot srcCNode srcSlot rights data) :=
  .of_pools_eq (threadSlotCopied_asidPools st tid slot srcCNode srcSlot rights data)
    (SystemState.asidPoolView_congr (threadSlotCopied_asidPools st tid slot srcCNode srcSlot rights data)
      (threadSlotCopied_asidPoolAt? hObjInv hT slot srcCNode srcSlot rights data))

/-- **An object a slot copy leaves that is neither a CNode nor a thread is the
object the pre-state held there**: the copy writes the thread and derivation
links alone. -/
theorem threadSlotCopied_objects_back {st : SystemState} {tid : SeLe4n.ThreadId} {t : TCB}
    (hObjInv : st.objects.invExt) (hT : st.getTcb? tid = some t) (slot : SeLe4n.Slot)
    (srcCNode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (rights : AccessRightSet) (data : UInt64)
    {k : SeLe4n.ObjId} {o : KernelObject}
    (hk : (threadSlotCopied st tid slot srcCNode srcSlot rights data).objects[k]? = some o)
    (hCn : ∀ cn, o ≠ .cnode cn) (hTcb : ∀ t0, o ≠ .tcb t0) : st.objects[k]? = some o := by
  obtain ⟨hFar, t', hT', -⟩ := threadSlotCopied_frame hObjInv hT slot srcCNode srcSlot rights data
  have hne : k ≠ tid.toObjId := by
    intro e; subst e
    rw [(SystemState.getTcb?_eq_some_iff _ tid t').mp hT'] at hk
    cases hk; exact hTcb t' rfl
  rcases hFar k hne with e | ⟨cn, cn', h1, h2, hw⟩ | ⟨t0, t0', h1, h2, hw⟩
  · rw [← e]; exact hk
  · rw [hk] at h2; cases h2; exact absurd rfl (hCn cn')
  · rw [hk] at h2; cases h2; exact absurd rfl (hTcb t0')

/-- **A slot copy keeps every page table**: a page table's key is no thread's,
and the copy writes nothing else there. -/
theorem threadSlotCopied_objects_pageTable {st : SystemState} {tid : SeLe4n.ThreadId} {t : TCB}
    (hObjInv : st.objects.invExt) (hT : st.getTcb? tid = some t) (slot : SeLe4n.Slot)
    (srcCNode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (rights : AccessRightSet) (data : UInt64)
    {k : SeLe4n.ObjId} {pt : PageTableObject} (hk : st.objects[k]? = some (.pageTable pt)) :
    (threadSlotCopied st tid slot srcCNode srcSlot rights data).objects[k]? =
      some (.pageTable pt) := by
  obtain ⟨hFar, -⟩ := threadSlotCopied_frame hObjInv hT slot srcCNode srcSlot rights data
  have hPre := (SystemState.getTcb?_eq_some_iff st tid t).mp hT
  have hne : k ≠ tid.toObjId := by intro e; rw [e, hPre] at hk; cases hk
  rcases hFar k hne with e | ⟨cn, cn', h1, h2, hw⟩ | ⟨t0, t0', h1, h2, hw⟩
  · rw [e]; exact hk
  · rw [hk] at h1; cases h1
  · rw [hk] at h1; cases h1

/-- **A slot copy keeps the mappings recorded.**  It writes the thread's slot
and derivation links alone: every root, every page table and every frame keeps
its key, and every other slot its capability.  The capability the slot held
before records no mapping (`threadSlotsRecordNoMapping`), so the record it loses
witnessed nothing, and the copy it writes records none. -/
theorem threadSlotCopied_preserves_liveMappingsRecorded {st : SystemState}
    {tid : SeLe4n.ThreadId} {t : TCB} (hObjInv : st.objects.invExt) (hT : st.getTcb? tid = some t)
    {slot : SeLe4n.Slot} (hs : slot.toNat < 4) (srcCNode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (rights : AccessRightSet) (data : UInt64) (hL : st.liveMappingsRecorded) :
    (threadSlotCopied st tid slot srcCNode srcSlot rights data).liveMappingsRecorded := by
  obtain ⟨hFar, -⟩ := threadSlotCopied_frame hObjInv hT slot srcCNode srcSlot rights data
  have hPre := (SystemState.getTcb?_eq_some_iff st tid t).mp hT
  have hBack := fun {k : SeLe4n.ObjId} {o : KernelObject} hk hCn hTcb =>
    threadSlotCopied_objects_back (k := k) (o := o) hObjInv hT slot srcCNode srcSlot rights data
      hk hCn hTcb
  have hRoot : ∀ (rid : SeLe4n.ObjId) (r' : VSpaceRoot),
      (threadSlotCopied st tid slot srcCNode srcSlot rights data).objects[rid]? =
        some (.vspaceRoot r') → st.objects[rid]? = some (.vspaceRoot r') :=
    fun _ _ hR => hBack hR (fun _ h => by cases h) (fun _ h => by cases h)
  have hFall : SeLe4n.Kernel.Architecture.objectsFall st
      (threadSlotCopied st tid slot srcCNode srcSlot rights data) :=
    ⟨fun id r' h => ⟨r', hRoot id r' h, SeLe4n.Kernel.Architecture.rootFalls.refl r'⟩,
      fun id t' h => ⟨t', hBack h (fun _ h => by cases h) (fun _ h => by cases h),
        SeLe4n.Kernel.Architecture.entriesFall.refl _⟩⟩
  refine SystemState.liveMappingsRecorded.of_shrink (fun rid r' hR => ?_)
    (SystemState.mappingRecordsKept.of_fwd (fun r cap hc hm => ?_) (fun fid f hf => ?_))
    (threadSlotCopied_threadSlotsDrawnFrom hObjInv hT slot srcCNode srcSlot rights data)
    (threadSlotCopied_asidBindingsSub hObjInv hT slot srcCNode srcSlot rights data)
    (fun hTR => SeLe4n.Kernel.Architecture.tableRefsRecorded_of_objectsFall hTR hFall
      (fun _ pt hp => ⟨pt, threadSlotCopied_objects_pageTable hObjInv hT slot srcCNode srcSlot
        rights data hp, rfl⟩))
    (fun hC => SeLe4n.Kernel.Architecture.clearTablesInvalid_of_tablesKept hC
      (fun _ _ hp => hBack hp (fun _ h => by cases h) (fun _ h => by cases h))) hL
  · exact ⟨r', hRoot rid r' hR, rfl,
      SeLe4n.Kernel.Architecture.leafWordsFall_of_objectsFall hFall rid⟩
  · refine ⟨r, cap, ?_, rfl, rfl⟩
    rw [threadSlotCopied_slotCapAt hObjInv hT hs, if_neg]
    · exact hc
    · rintro ⟨hk, hsl⟩
      have hNone := hL.2.1 r.cnode t r.slot cap (hk ▸ hPre) (by
        rw [SystemState.slotCapAt_eq_bind, hk, hPre] at hc; exact hc)
      unfold Capability.mapping at hNone
      rw [if_pos hm] at hNone; cases hNone
  · have hne : fid ≠ tid.toObjId := by intro e; rw [e, hPre] at hf; cases hf
    rcases hFar fid hne with e | ⟨cn, cn', h1, h2, hw⟩ | ⟨t0, t0', h1, h2, hw⟩
    · exact ⟨f, e.trans hf, rfl, FrameObject.modeLe_refl _⟩
    · rw [hf] at h1; cases h1
    · rw [hf] at h1; cases h1

/-- **A thread space slot's set keeps the mappings recorded**: the copy keeps
them (`threadSlotCopied_preserves_liveMappingsRecorded`), and the retire of what
the old capability was the last capability to keeps them, no slot naming that
object after the copy (`threadSlotCopied_retireTargetUnnamed`). -/
theorem threadSlotSet_preserves_liveMappingsRecorded (ec : Concurrency.CoreId)
    {st : SystemState} {tid : SeLe4n.ThreadId} {t : TCB} {slot : SeLe4n.Slot}
    (hInv : capabilityInvariantBundle st) (hT : st.getTcb? tid = some t)
    (hs : slot.toNat < 4) (srcCNode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (rights : AccessRightSet) (data : UInt64) (hL : st.liveMappingsRecorded) :
    (threadSlotSet ec st tid slot srcCNode srcSlot rights data).liveMappingsRecorded := by
  have hObjInv := objects_invExt_of_capabilityInvariantBundle st hInv
  unfold threadSlotSet
  dsimp only
  exact retireFinalObject_preserves_liveMappingsRecorded ec _ _ _
    (threadSlotCopied_tcb hObjInv hT slot srcCNode srcSlot rights data).2
    (threadSlotCopied_retireTargetUnnamed hInv hT hs srcCNode srcSlot rights data)
    (fun h0 pt hp => threadSlotRetireTarget_not_pageTable h0 pt
      (threadSlotCopied_objects_back hObjInv hT slot srcCNode srcSlot rights data hp
        (fun _ h => by cases h) (fun _ h => by cases h)))
    (threadSlotCopied_preserves_liveMappingsRecorded hObjInv hT hs srcCNode srcSlot rights data hL)

/-- **Setting a thread's space keeps the mappings recorded**: each of its three
slot sets does (`threadSlotSet_preserves_liveMappingsRecorded`), each after the
first from the capability bundle the ones before it keep
(`cspaceRootSet_preserves_capabilityInvariantBundle`,
`rootSets_preserves_capabilityInvariantBundle`). -/
theorem copyThreadSpaces_preserves_liveMappingsRecorded (ec : Concurrency.CoreId)
    {st st' : SystemState} {vtid : SeLe4n.ValidThreadId} {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64}
    {fhSrc : CSpaceAddr}
    (hInv : capabilityInvariantBundle st) (hL : st.liveMappingsRecorded)
    (hStep : copyThreadSpaces ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') :
    st'.liveMappingsRecorded := by
  obtain ⟨tcb, hT, -, -, hCn, hVr, -, rfl⟩ := copyThreadSpaces_ok hStep
  have hObjInv := objects_invExt_of_capabilityInvariantBundle st hInv
  have hL1 := threadSlotSet_preserves_liveMappingsRecorded ec hInv hT (by decide) cnSrc.cnode
    cnSrc.slot TCB.cspaceRootRights cnData (slot := TCB.cspaceRootSlot) hL
  obtain ⟨t1, hT1⟩ := cspaceRootSet_getTcb? ec hObjInv hT hCn
  have hL2 := threadSlotSet_preserves_liveMappingsRecorded ec
    (cspaceRootSet_preserves_capabilityInvariantBundle ec hInv hT hCn) hT1
    (slot := TCB.vspaceRootSlot) (by decide) vrSrc.cnode vrSrc.slot TCB.vspaceRootRights 0 hL1
  obtain ⟨t2, hT2⟩ := rootSets_getTcb? ec (vrSrc := vrSrc) hObjInv hT hCn
  exact threadSlotSet_preserves_liveMappingsRecorded ec
    (rootSets_preserves_capabilityInvariantBundle ec hInv hT hCn hVr) hT2
    (slot := TCB.faultHandlerSlot) (by decide) fhSrc.cnode fhSrc.slot TCB.faultHandlerRights 0 hL2

/-- **Setting a thread's space through the zombie delete keeps the mappings
recorded**: the loop's passes are finalising deletes and finalisations, which
keep them with the capability bundle and the teardown's well-formedness
(`mappingRecordsCarried`), and the plain space change after them keeps them
(`copyThreadSpaces_preserves_liveMappingsRecorded`).  seL4's `TCB_SetSpace`
deletes the old roots by `cteDelete`, the zombie loop, before it inserts the new
ones. -/
theorem copyThreadSpacesZombie_preserves_liveMappingsRecorded (ec : Concurrency.CoreId)
    (hK : DeleteKeepsTableRefs ec)
    {st st' : SystemState} {vtid : SeLe4n.ValidThreadId} {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64}
    (hInv : capabilityInvariantBundle st) (hW : teardownWellFormed st)
    (hL : st.liveMappingsRecorded) {fhSrc : CSpaceAddr}
    (hStep : copyThreadSpacesZombie ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') :
    st'.liveMappingsRecorded := by
  rcases copyThreadSpacesZombie_cases hStep with h1 | ⟨s, hR, rfl | h2⟩
  · exact copyThreadSpaces_preserves_liveMappingsRecorded ec hInv hL h1
  · exact (hR.closed mappingRecordsCarried
      (cspaceDeleteSlotFinalising_preserves_mappingRecordsCarried ec hK)
      finaliseFinalObject_preserves_mappingRecordsCarried
      exchangeSlots_preserves_mappingRecordsCarried ⟨hInv, hW, hL⟩).2.2
  · have hC := hR.closed mappingRecordsCarried
      (cspaceDeleteSlotFinalising_preserves_mappingRecordsCarried ec hK)
      finaliseFinalObject_preserves_mappingRecordsCarried
      exchangeSlots_preserves_mappingRecordsCarried ⟨hInv, hW, hL⟩
    exact copyThreadSpaces_preserves_liveMappingsRecorded ec hC.1 hC.2.2 h2

end SeLe4n.Kernel
