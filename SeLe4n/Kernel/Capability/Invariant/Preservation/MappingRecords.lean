-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Model.MappingRecords
import SeLe4n.Kernel.Capability.Invariant.Preservation.Revoke

/-! # The final delete keeps every live mapping recorded

The finalising delete destroys one capability, and with it the record that
capability held (`Capability.mapping`).  It also unmaps the page that record
names (`cspaceDeleteSlotFinalising_ok_unmapped`), so the mapping the record
witnessed is gone with it: a mapping still live afterwards was witnessed by a
capability in another slot, which the delete keeps.  The retire then erases the
object the destroyed capability was final to; a frame witnessing a live mapping
is named by that other slot too, so it is not that object.

So the delete keeps `SystemState.liveMappingsRecorded` on a state whose
capability invariants and teardown well-formedness hold
(`cspaceDeleteSlotFinalising_preserves_liveMappingsRecorded`), and so do the
revocation and the zombie delete, chains of such deletes.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- A frame is no object a finalisation writes. -/
theorem not_finaliseWritableAny_frame (f : FrameObject) :
    ¬ finaliseWritableAny (.frame f) := by
  simp [finaliseWritableAny, finaliseWritable, KernelObject.objectType]

/-- **The roots' mapping half of `vspaceRootsShrink`.** -/
theorem vspaceRootsShrink.mappingRoots {st st' : SystemState} (h : vspaceRootsShrink st st') :
    SystemState.mappingRootsShrink st st' := fun rid r' hR => by
  obtain ⟨r, hr, ha, -, he, -⟩ := h rid r' hR
  exact ⟨r, hr, ha, he⟩

-- ============================================================================
-- Steps that put no record in a thread's space slot
-- ============================================================================

/-- **A store of an object that is no thread draws every thread slot from the
pre-state**: it writes one key, which then holds no thread. -/
theorem storeObject_threadSlotsDrawnFrom {st st' : SystemState} {k : SeLe4n.ObjId}
    {obj : KernelObject} (hInv : st.objects.invExt) (hS : storeObject k obj st = .ok ((), st'))
    (hNotTcb : ∀ t, obj ≠ .tcb t) : SystemState.threadSlotsDrawnFrom st st' :=
  SystemState.threadSlotsDrawnFrom.of_key k (fun j hj => storeObject_objects_ne _ _ _ j _ hj hInv hS)
    fun t' hT => by
      rw [storeObject_objects_eq _ _ _ _ hInv hS] at hT
      cases hT; exact absurd rfl (hNotTcb t')

/-- **The core delete draws every thread slot from the pre-state**: it empties
one slot of a CNode or a thread. -/
theorem cspaceDeleteSlotCore_threadSlotsDrawnFrom {addr : CSpaceAddr} {st st' : SystemState}
    (hInv : st.objects.invExt) (h : cspaceDeleteSlotCore addr st = .ok ((), st')) :
    SystemState.threadSlotsDrawnFrom st st' := by
  obtain ⟨o, hO, -, hS⟩ := cspaceDeleteSlotCore_ok h
  refine SystemState.threadSlotsDrawnFrom.of_key addr.cnode
    (fun j hj => storeObject_objects_ne _ _ _ j _ hj hInv hS) fun t' hT s cap hc => ?_
  rw [storeObject_objects_eq _ _ _ _ hInv hS] at hT
  cases o with
  | tcb t =>
    cases hT
    exact .inr ⟨t, hO, TCB.spaceSlotCap_removeSpaceCap_back hc⟩
  | _ => cases hT

/-- **The slot delete draws every thread slot from the pre-state**: the core
delete, then the splice, which writes links. -/
theorem cspaceDeleteSlot_threadSlotsDrawnFrom {addr : CSpaceAddr} {st st' : SystemState}
    (hInv : st.objects.invExt) (h : cspaceDeleteSlot addr st = .ok ((), st')) :
    SystemState.threadSlotsDrawnFrom st st' := by
  obtain ⟨stC, hC, rfl⟩ := cspaceDeleteSlot_ok_decompose addr st st' h
  obtain ⟨o, -, -, hS⟩ := cspaceDeleteSlotCore_ok hC
  have hIC : stC.objects.invExt := storeObject_preserves_objects_invExt _ _ _ _ hInv hS
  exact (cspaceDeleteSlotCore_threadSlotsDrawnFrom hInv hC).trans
    (SystemState.threadSlotsDrawnFrom.of_agreeOffLinks
      (spliceLostCdtNode_agree hIC (st.slotFinalObject addr.cnode addr.slot) addr).1)

/-- **A teardown of address translation objects alone draws every thread slot
from the pre-state.** -/
theorem vspaceObjectOnlyWrite.threadSlotsDrawnFrom {st st' : SystemState}
    (h : vspaceObjectOnlyWrite st st') : SystemState.threadSlotsDrawnFrom st st' :=
  fun tid t' s cap hT hC => by
    rcases h tid with e | ⟨-, ⟨r', hr'⟩⟩ | ⟨_, _, -, hr', -⟩
    · exact .inr ⟨t', e ▸ hT, hC⟩
    · rw [hT] at hr'; cases hr'
    · rw [hT] at hr'; cases hr'

/-- **The finalisation draws every thread slot from the pre-state**: it keeps
every key's thread slots (`FinaliseFrameAny.kind`). -/
theorem FinaliseFrameAny.threadSlotsDrawnFrom {st st' : SystemState} (h : FinaliseFrameAny st st') :
    SystemState.threadSlotsDrawnFrom st st' :=
  SystemState.threadSlotsDrawnFrom.of_tcbSlots h.kind.tcbSlots

/-- **The retire draws every thread slot from the pre-state**: every key holds
what it held, or nothing, or an ASID
pool. -/
theorem retireFinalObject_threadSlotsDrawnFrom (ec : Concurrency.CoreId) (target finalWord : UInt32)
    (st : SystemState) (hInv : st.objects.invExt) :
    SystemState.threadSlotsDrawnFrom st (retireFinalObject ec target finalWord st) :=
  fun tid t' s cap hT hC => by
    rcases retireFinalObject_key ec target finalWord st hInv tid with
      e | ⟨-, -, hn | ⟨p, hP⟩⟩
    · exact .inr ⟨t', e ▸ hT, hC⟩
    · rw [hT] at hn; cases hn
    · rw [hT] at hP; cases hP

/-- **The finalising delete draws every thread slot from the pre-state**: the
slot delete, the teardown of roots, the finalisation and the retire each do. -/
theorem cspaceDeleteSlotFinalising_threadSlotsDrawnFrom (ec : Concurrency.CoreId)
    {addr : CSpaceAddr} {st st' : SystemState} (hInv : st.objects.invExt)
    (h : cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) :
    SystemState.threadSlotsDrawnFrom st st' := by
  obtain ⟨st1, st2, hD, hF, rfl⟩ := cspaceDeleteSlotFinalising_ok ec addr st st' h
  have hI1 : st1.objects.invExt := by
    obtain ⟨stC, hC, rfl⟩ := cspaceDeleteSlot_ok_decompose addr st st1 hD
    obtain ⟨o, -, -, hS⟩ := cspaceDeleteSlotCore_ok hC
    have hIC : stC.objects.invExt := storeObject_preserves_objects_invExt _ _ _ _ hInv hS
    exact (spliceLostCdtNode_agree hIC (st.slotFinalObject addr.cnode addr.slot) addr).2
  obtain ⟨hI2, -, -, -, hV2⟩ := finaliseDestroyedCapabilities_slots ec _ _ st1 st2 hI1 hF
  have hFr := finaliseFinalObject_frame (slotRetireTarget st addr.cnode addr.slot) st2 hI2
  have h2 := (cspaceDeleteSlot_threadSlotsDrawnFrom hInv hD).trans hV2.threadSlotsDrawnFrom
  rcases retireFinalisedObject_cases ec (slotRetireTarget st addr.cnode addr.slot)
      (st.slotFinalObject addr.cnode addr.slot) st2 with ⟨-, hR⟩ | ⟨-, hR⟩
  · rw [hR]
    exact h2.trans fun _ t _ _ hT hC => .inr ⟨t, by rwa [retireIrqNode_objects] at hT, hC⟩
  · rw [hR]
    exact (h2.trans hFr.threadSlotsDrawnFrom).trans
      (retireFinalObject_threadSlotsDrawnFrom ec _ _ _ hFr.invExt)

/-- **The finalisation keeps the mappings recorded**: it keeps every root, every
frame and every slot's capability (`FinaliseFrameAny`). -/
theorem FinaliseFrameAny.liveMappingsRecorded {st st' : SystemState} (h : FinaliseFrameAny st st')
    (hL : st.liveMappingsRecorded) : st'.liveMappingsRecorded :=
  SystemState.liveMappingsRecorded.of_shrink
    (fun rid r' hR => ⟨r', (h.write.roots_iff rid r').1 hR, rfl,
      Architecture.leafWordsFall_of_objectsFall h.write.objectsFall rid⟩)
    (SystemState.mappingRecordsKept.of_fwd
      (fun r cap hc _ => ⟨r, cap, (h.slotCapAt r).trans hc, rfl, rfl⟩)
      (fun _ f hf => ⟨f, h.write.keeps hf (not_finaliseWritableAny_frame f), rfl,
        FrameObject.modeLe_refl _⟩))
    h.threadSlotsDrawnFrom (.of_pools_eq h.asidPools h.asidPoolView)
    (fun hT => Architecture.tableRefsRecorded_of_objectsFall hT h.write.objectsFall
      (fun _ pt hp => ⟨pt, h.write.keeps hp (fun hw => finaliseWritableAny.not_pageTable hw rfl), rfl⟩))
    (fun hC => Architecture.clearTablesInvalid_of_tablesKept hC
      (fun _ _ hp => h.write.keeps' hp (fun hw => finaliseWritableAny.not_pageTable hw rfl))) hL

theorem finaliseFinalObject_preserves_liveMappingsRecorded (target : UInt32) (st : SystemState)
    (hInv : st.objects.invExt) (hL : st.liveMappingsRecorded) :
    (finaliseFinalObject target st).liveMappingsRecorded :=
  (finaliseFinalObject_frame target st hInv).liveMappingsRecorded hL

/-- **The delete keeps every frame**: it writes a CNode or a thread where one
stands, then derivation links. -/
theorem cspaceDeleteSlot_keeps_frame {addr : CSpaceAddr} {st st' : SystemState}
    (hObjInv : st.objects.invExt) (h : cspaceDeleteSlot addr st = .ok ((), st'))
    {fid : SeLe4n.ObjId} {f : FrameObject} (hf : st.objects[fid]? = some (.frame f)) :
    st'.objects[fid]? = some (.frame f) := by
  obtain ⟨stC, hC, rfl⟩ := cspaceDeleteSlot_ok_decompose addr st st' h
  obtain ⟨o, hO, hH, hS⟩ := cspaceDeleteSlotCore_ok hC
  have hfC : stC.objects[fid]? = some (.frame f) := by
    by_cases hK : fid = addr.cnode
    · subst hK; rw [hO] at hf; cases hf; simp [KernelObject.holdsSlots] at hH
    · rwa [storeObject_objects_ne st _ _ fid _ hK hObjInv hS]
  have hInvC := storeObject_preserves_objects_invExt st _ _ _ hObjInv hS
  rcases (spliceLostCdtNode_agree hInvC (st.slotFinalObject addr.cnode addr.slot) addr).1 fid with
    hE | ⟨cn, cn', h1, h2, -⟩ | ⟨t, t', h1, h2, -⟩
  · rw [hE]; exact hfC
  all_goals first | (rw [h1] at hfC; cases hfC) | (rw [h2] at hfC; cases hfC)

/-- **The teardown keeps every frame**: it writes roots and tables only. -/
theorem vspaceObjectOnlyWrite.keeps_frame {st st' : SystemState} (h : vspaceObjectOnlyWrite st st')
    {fid : SeLe4n.ObjId} {f : FrameObject} (hf : st.objects[fid]? = some (.frame f)) :
    st'.objects[fid]? = some (.frame f) := by
  rcases h fid with e | ⟨⟨r, hr⟩, -⟩ | ⟨_, _, hr, -, -⟩
  · rw [e]; exact hf
  · rw [hf] at hr; cases hr
  · rw [hf] at hr; cases hr

/-- **The retire keeps every frame but its target.** -/
theorem retireFinalObject_keeps_frame (ec : Concurrency.CoreId) (target finalWord : UInt32)
    (st : SystemState) (hInv : st.objects.invExt) {fid : SeLe4n.ObjId} {f : FrameObject}
    (hf : st.objects[fid]? = some (.frame f)) :
    (retireFinalObject ec target finalWord st).objects[fid]? = some (.frame f) ∨
      (target ≠ 0 ∧ fid = (⟨target⟩ : SeLe4n.ObjId)) := by
  by_cases h0 : target = 0
  · subst h0; rw [retireFinalObject_zero_objects]; exact .inl hf
  rcases (retireFinalObject_frame ec target finalWord st hInv).2.2.2.2 fid with
    e | ⟨hx, -, -⟩ | ⟨_, _, _, -, -, -, hP, -, -⟩
  · rw [e]; exact .inl hf
  · exact .inr ⟨h0, hx⟩
  · rw [hf] at hP; cases hP

/-- **The finalising delete keeps every table named by one slot**, as a
premise: `cspaceDeleteSlotFinalising_preserves_coverage` proves it
(`deleteKeepsTableRefs`), downstream of this module, so the delete's record
proofs take it as an argument.  It also keeps every table installed nowhere
clear: the one table finalisation detaches is cleared as it is detached
(`PageTableObject.uninstalled`). -/
def DeleteKeepsTableRefs (ec : Concurrency.CoreId) : Prop :=
  ∀ (addr : CSpaceAddr) (st st' : SystemState), teardownWellFormed st →
    Architecture.tableRefsRecorded st → Architecture.clearTablesInvalid st →
    cspaceDeleteSlotFinalising ec addr st = .ok ((), st') →
    Architecture.tableRefsRecorded st' ∧ Architecture.clearTablesInvalid st'

/-- **The finalising delete keeps every live mapping recorded.**  A mapping
live after the delete was live before it (the delete only shrinks roots), so a
slot recorded it.  That slot is not the one deleted: the delete unmapped the
page the deleted capability recorded (`cspaceDeleteSlotFinalising_ok_unmapped`),
and on the well-formed post-state the mapping's own root is the one its ASID
resolves to, where the mapping is still live.  So the recording slot keeps its
capability, and the frame it names is kept: the retire erases only the object
the deleted capability was final to, which no other slot names
(`slotRetireTarget_spec`). -/
theorem cspaceDeleteSlotFinalising_preserves_liveMappingsRecorded (ec : Concurrency.CoreId)
    (addr : CSpaceAddr) (st st' : SystemState) (hInv : capabilityInvariantBundle st)
    (hW : teardownWellFormed st) (hL : st.liveMappingsRecorded)
    (hK : DeleteKeepsTableRefs ec)
    (h : cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) :
    st'.liveMappingsRecorded := by
  have hW' := cspaceDeleteSlotFinalising_preserves_teardownWellFormed ec hW h
  have hS := cspaceDeleteSlotFinalising_shrinks ec hW h
  have hUnmapped := cspaceDeleteSlotFinalising_ok_unmapped ec addr st st' hW h
  obtain ⟨st1, st2, hD, hF, hEq⟩ := cspaceDeleteSlotFinalising_ok ec addr st st' h
  obtain ⟨-, hC1, -⟩ := cspaceDeleteSlot_slots hW.1 hD
  have hInv1 := cspaceDeleteSlot_preserves_capabilityInvariantBundle st st1 addr hInv hD
  obtain ⟨hI2, -, hC2, -, hV2⟩ :=
    finaliseDestroyedCapabilities_slots ec _ _ st1 st2 hInv1.2.2.2.2.1 hF
  have hFr := finaliseFinalObject_frame (slotRetireTarget st addr.cnode addr.slot) st2 hI2
  refine ⟨fun rid r' v p perms e hR hB hM hE => ?_,
    hL.2.1.of_drawnFrom (cspaceDeleteSlotFinalising_threadSlotsDrawnFrom ec hW.1 h),
    hK addr st st' hW hL.2.2.1 hL.2.2.2 h⟩
  obtain ⟨r, hr, ha, hm, he, -, hBk⟩ := hS rid r' hR
  obtain ⟨s, cap, fid, f, hc, ht, hf, hb, hq, hmap⟩ :=
    hL.1 rid r v p perms e hr (hBk hB) (Architecture.leafTranslationAt?_of_fall he hM)
      (Architecture.leafEntryLive_of_fall he hE)
  by_cases hs : s = addr
  · subst hs
    exfalso
    have hP : capabilityMappedPage st cap = some ⟨r.asid, v, p, true, e⟩ := by
      have hG : st.getFrame? fid = some f := (SystemState.getFrame?_eq_some_iff st fid f).2 hf
      simp [capabilityMappedPage, hmap, ht, hG, hb]
    have hNot := hUnmapped cap hc _ hP
    have hRes := resolveAsidRoot_of_root hW' hR hB
    rw [ha] at hRes
    unfold mappedPageLive at hNot
    simp only [hRes, Architecture.leafMapsTo_of_translation hM, hE] at hNot
    simp at hNot
  · refine ⟨s, cap, fid, f, ?_, ht, ?_, hb, hq, ha ▸ hmap⟩
    · rw [hEq]
      rcases retireFinalisedObject_cases ec (slotRetireTarget st addr.cnode addr.slot)
          (st.slotFinalObject addr.cnode addr.slot) st2 with ⟨-, hR⟩ | ⟨-, hR⟩
      · rw [hR, retireIrqNode_slotCapAt, hC2, hC1 s hs]
        exact hc
      rw [hR, retireFinalObject_slotCapAt _ _ _ _ hFr.invExt, hFr.slotCapAt, hC2, hC1 s hs]
      exact hc
    · have hf2 := hV2.keeps_frame (cspaceDeleteSlot_keeps_frame hW.1 hD hf)
      have hf3 := hFr.write.keeps hf2 (not_finaliseWritableAny_frame f)
      rw [hEq]
      rcases retireFinalisedObject_cases ec (slotRetireTarget st addr.cnode addr.slot)
          (st.slotFinalObject addr.cnode addr.slot) st2 with ⟨-, hR⟩ | ⟨-, hR⟩
      · rw [hR, retireIrqNode_objects]; exact hf2
      rw [hR]
      rcases retireFinalObject_keeps_frame ec _ (st.slotFinalObject addr.cnode addr.slot) _
          hFr.invExt hf3 with hk | ⟨hT, hx⟩
      · exact hk
      · exfalso
        obtain ⟨c, hc0, hn, hFin⟩ := slotRetireTarget_spec hInv hT
        have hAddr : SystemState.namesAt st.slotCapAt ⟨addr.cnode, addr.slot⟩
            (⟨slotRetireTarget st addr.cnode addr.slot⟩ : SeLe4n.ObjId) := ⟨c, hc0, hn⟩
        exact hFin _ hAddr s hs ⟨cap, hc, by rw [← hx]; simp [Capability.namedObject, ht]⟩

-- ============================================================================
-- Capability writes that keep every record
-- ============================================================================

/-- A store at a key holding no mapping facts, of an object holding none, is a
slot write's object half. -/
theorem storeObject_slotWriteObjects {st st' : SystemState} {k : SeLe4n.ObjId}
    {pre post : KernelObject} (hInv : st.objects.invExt)
    (hS : storeObject k post st = .ok ((), st')) (hPre : st.objects[k]? = some pre)
    (hp : pre.mappingView = (none, none, none, (none, none))) (hq : post.mappingView = (none, none, none, (none, none))) :
    ∀ j : SeLe4n.ObjId, st'.objects[j]? = st.objects[j]? ∨
      ∃ pre post : KernelObject, st.objects[j]? = some pre ∧ st'.objects[j]? = some post ∧
        pre.mappingView = (none, none, none, (none, none)) ∧ post.mappingView = (none, none, none, (none, none)) := fun j => by
  by_cases hj : j = k
  · subst hj; exact .inr ⟨pre, post, hPre, storeObject_objects_eq _ _ _ _ hInv hS, hp, hq⟩
  · exact .inl (storeObject_objects_ne _ _ _ _ _ hj hInv hS)

/-- **An insert into an empty slot keeps the mappings recorded**, whatever the
capability inserted: every capability already held keeps its slot. -/
theorem cspaceInsertSlot_preserves_liveMappingsRecorded {addr : CSpaceAddr} {cap : Capability}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (h : cspaceInsertSlot addr cap st = .ok ((), st')) (hL : st.liveMappingsRecorded) :
    st'.liveMappingsRecorded := by
  obtain ⟨cn, hGet, -, hNone, hStore⟩ := cspaceInsertSlot_ok_decompose st st' addr cap h
  have hPre := (SystemState.getCNode?_eq_some_iff st addr.cnode cn).mp hGet
  refine hL.of_slotWrite (storeObject_slotWriteObjects hInv hStore hPre rfl rfl)
    (fun r c hc _ => ⟨r, c, ?_, rfl, rfl⟩)
    (storeObject_threadSlotsDrawnFrom hInv hStore fun _ h => by cases h)
    (.of_pools_eq (storeObject_asidPools hStore)
      (storeObject_asidPoolView hStore hInv (SystemState.asidPoolAt?_of_kind hPre)))
  by_cases hr : r = addr
  · subst hr
    rw [SystemState.slotCapAt_of_object hPre] at hc
    change cn.lookup r.slot = some c at hc
    rw [hNone] at hc; cases hc
  · rw [cspaceInsertSlot_slotCapAt_ne hInv h r hr]; exact hc

/-- **A teardown of address translation objects alone keeps every slot's
capability**: a root or a table holds no slot, so a key it rewrites read no slot
before or after. -/
theorem vspaceObjectOnlyWrite.slotCapAt {st st' : SystemState} (h : vspaceObjectOnlyWrite st st')
    (r : SlotRef) : st'.slotCapAt r = st.slotCapAt r := by
  rw [SystemState.slotCapAt_eq_bind, SystemState.slotCapAt_eq_bind]
  rcases h r.cnode with e | ⟨⟨r1, h1⟩, ⟨r2, h2⟩⟩ | ⟨_, _, h1, h2, -⟩
  · rw [e]
  · rw [h1, h2]; rfl
  · rw [h1, h2]; rfl

/-- **Dropping a record that witnessed nothing keeps the mappings recorded**:
the clear rewrites one CNode slot's capability, keeping every other slot, every
root and every frame, and the record it drops witnessed no live mapping. -/
theorem cspaceClearFrameMapping_preserves_liveMappingsRecorded {addr : CSpaceAddr}
    {st st' : SystemState} (hInv : st.objects.invExt) (hS : st.slotWitnessesNoMapping addr)
    (hL : st.liveMappingsRecorded) (h : cspaceClearFrameMapping addr st = .ok ((), st')) :
    st'.liveMappingsRecorded := by
  obtain ⟨cn, cap, hCn, -, hStore⟩ := cspaceClearFrameMapping_ok_decompose addr st st' h
  have hO := (SystemState.getCNode?_eq_some_iff _ _ _).1 hCn
  have hObj := storeObject_slotWriteObjects hInv hStore hO rfl rfl
  refine ⟨fun rid r v p perms e hR hB hM hE => ?_,
    hL.2.1.of_drawnFrom (storeObject_threadSlotsDrawnFrom hInv hStore fun _ h => by cases h),
    SystemState.tableRefsRecorded_of_slotWriteObjects hObj hL.2.2.1,
    Architecture.clearTablesInvalid_of_tablesKept hL.2.2.2 fun id t' ht' => by
      rcases hObj id with e | ⟨pre, post, -, hq, -, hv⟩
      · rw [← e]; exact ht'
      · rw [ht'] at hq; cases hq; simp [KernelObject.mappingView] at hv⟩
  have hFall := Architecture.leafWordsFall_of_objectsFall
    (SystemState.objectsFall_of_slotWriteObjects hObj) rid
  have hE0 := Architecture.leafEntryLive_of_fall hFall hE
  have hM0 := Architecture.leafTranslationAt?_of_fall hFall hM
  have hR0 : st.objects[rid]? = some (.vspaceRoot r) := by
    rcases hObj rid with e | ⟨pre, post, -, hq, -, hv⟩
    · rw [← e]; exact hR
    · rw [hR] at hq; cases hq; cases hv
  have hB0 : st.asidLookup r.asid = some rid := by
    rw [storeObject_asidLookup hStore hInv (SystemState.asidPoolAt?_of_kind hO)] at hB; exact hB
  obtain ⟨w, c, fid, f, hc, ht, hf, hb, hq, hmap⟩ := hL.1 rid r v p perms e hR0 hB0 hM0 hE0
  by_cases hw : w = addr
  · subst hw; subst hb
    exact absurd hmap (hS c fid f rid r v perms e hc ht hf hR0 hB0 hM0 hE0)
  · refine ⟨w, c, fid, f, ?_, ht, ?_, hb, hq, hmap⟩
    · exact (SystemState.slotCapAt_storeObject_ne hInv hO hStore
        (fun s' hs => CNode.lookup_insert_ne cn addr.slot s' _ (Ne.symm hs)
          (CNode.slotsUnique_holds _)) w hw).trans hc
    · rcases hObj fid with e | ⟨pre, post, hp, -, hv, -⟩
      · exact e.trans hf
      · rw [hf] at hp; cases hp; cases hv

/-- **A teardown under which the objects only fall keeps every table
recorded**: a table a walk finds after it, the walk found before, and that table
is still one with the same install record (the teardown rewrites a table's
entries alone). -/
theorem tableRefsRecorded_of_teardown {st st' : SystemState} (hF : Architecture.objectsFall st st')
    (hV : vspaceObjectOnlyWrite st st') (h : Architecture.tableRefsRecorded st) :
    Architecture.tableRefsRecorded st' := by
  refine Architecture.tableRefsRecorded_of_objectsFall h hF fun id pt hp => ?_
  rcases hV id with e | ⟨⟨r, hr⟩, -⟩ | ⟨t, t', ht, ht', hq⟩
  · exact ⟨pt, e.trans hp, rfl⟩
  · rw [hp] at hr; cases hr
  · rw [hp] at ht; cases ht
    exact ⟨t', ht', by rw [← hq]; rfl⟩

/-- **One page's unmap keeps every table installed nowhere cleared**: it stores
the root and writes the leaf entry invalid. -/
theorem unmapPageState_clearTablesInvalid (ec : Concurrency.CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) {st : SystemState} (hInv : st.objects.invExt)
    (h : Architecture.clearTablesInvalid st) :
    Architecture.clearTablesInvalid (unmapPageState ec asid vaddr st) := by
  cases hR : Architecture.resolveAsidRoot st asid with
  | none => unfold unmapPageState; rw [hR]; exact h
  | some p =>
  obtain ⟨rid, r⟩ := p
  cases hT : (vaddr.pageOffset != 0 || Architecture.leafDescriptorAt st rid vaddr == 0) with
  | true => unfold unmapPageState; rw [hR]; simp only [hT, ↓reduceIte]; exact h
  | false =>
  obtain ⟨hO, -⟩ := unmapPageState_tables (ec := ec) hR hT
  refine Architecture.clearTablesInvalid_of_objects_eq hO ?_
  have hInv0 : (Architecture.recordPhysicalWrites st
      (Architecture.descriptorStore? st rid vaddr 0).toList).objects.invExt := by
    rw [Architecture.recordPhysicalWrites_objects]; exact hInv
  have hS := storeObject_eq_storeObjectState rid (.vspaceRoot (r.unmapPage vaddr))
    (Architecture.recordPhysicalWrites st
      (Architecture.descriptorStore? st rid vaddr 0).toList)
  exact Architecture.clearTablesInvalid_writeSlotEntry_zero
    (storeObject_preserves_objects_invExt _ _ _ _ hInv0 hS)
    (Architecture.clearTablesInvalid_storeRoot hInv0 hS
      (Architecture.clearTablesInvalid_of_objects_eq (Architecture.recordPhysicalWrites_objects _ _) h))
    (Architecture.writeSlotEntry_eq_state _ _ _ _ _ _)

/-- **The live pages' unmap keeps every table installed nowhere cleared.** -/
theorem unmapLivePagesState_clearTablesInvalid (ec : Concurrency.CoreId) :
    ∀ (ps : List MappedPage) (st : SystemState), teardownWellFormed st →
      Architecture.clearTablesInvalid st →
      Architecture.clearTablesInvalid (unmapLivePagesState ec ps st)
  | [], _, _, h => h
  | p :: rest, st, hW, h => by
    unfold unmapLivePagesState
    split
    · next hL =>
      obtain ⟨rid, r, hR, hT⟩ := mappedPageLive_unmapPage hL
      obtain ⟨hW1, -, -⟩ := unmapPageState_wellFormed (ec := ec) hW hR hT
      exact unmapLivePagesState_clearTablesInvalid ec rest _ hW1
        (unmapPageState_clearTablesInvalid ec p.asid p.vaddr hW.1 h)
    · exact unmapLivePagesState_clearTablesInvalid ec rest st hW h

/-- **`Page_Unmap` keeps every live mapping recorded.**  The teardown only
shrinks roots and keeps every slot and frame; the page the capability records
is no longer live after it (`unmapLivePagesState_clears`), so on the
well-formed post-teardown state its record witnesses no mapping
(`slotWitnessesNoMapping`), and dropping it loses no witness. -/
theorem vspaceUnmapFrameCap_preserves_liveMappingsRecorded (ec : Concurrency.CoreId)
    (addr : CSpaceAddr) (st st' : SystemState) (hW : teardownWellFormed st)
    (hL : st.liveMappingsRecorded) (h : vspaceUnmapFrameCap ec addr st = .ok ((), st')) :
    st'.liveMappingsRecorded := by
  obtain ⟨st1, hU, hC⟩ := vspaceUnmapFrameCap_cases h
  obtain ⟨-, hVR, -⟩ := unmapLivePages_ok_frame ec _ st st1 hW.1 hU
  have hV := hVR
  have hEq : st1 = unmapLivePagesState ec (slotMappedPages st addr) st := by
    rw [unmapLivePages_eq_ok_state] at hU; cases hU; rfl
  obtain ⟨hW1, hSh, hClr⟩ := unmapLivePagesState_clears ec (slotMappedPages st addr) st hW
  rw [← hEq] at hW1 hSh hClr
  have hT1 : st1.asidPools = st.asidPools := by
    rw [hEq]; exact unmapLivePagesState_asidPools ec _ _
  have hV1 : st1.asidPoolView = st.asidPoolView := by
    rw [hEq]
    exact SystemState.poolsKeptFrom.asidPoolView (unmapLivePagesState_poolsKeptFrom ec _ _)
      (unmapLivePagesState_asidPools ec _ _) hW.1
  have hL1 : st1.liveMappingsRecorded := SystemState.liveMappingsRecorded.of_shrink
    hSh.mappingRoots
    (SystemState.mappingRecordsKept.of_fwd
      (fun r cap hc _ => ⟨r, cap, (hV.slotCapAt r).trans hc, rfl, rfl⟩)
      (fun _ f hf => ⟨f, hV.keeps_frame hf, rfl, FrameObject.modeLe_refl _⟩))
    hV.threadSlotsDrawnFrom
    (.of_pools_eq hT1 hV1) (tableRefsRecorded_of_teardown
      (hEq ▸ unmapLivePagesState_objectsFall ec _ st hW) hV)
    (fun hC => by rw [hEq]; exact unmapLivePagesState_clearTablesInvalid ec _ st hW hC) hL
  refine cspaceClearFrameMapping_preserves_liveMappingsRecorded hW1.1 ?_ hL1 hC
  intro cap fid f rid root v perms e hc ht hf hr hB hm he hmap
  have hc0 : st.slotCapAt addr = some cap := (hV.slotCapAt addr).symm.trans hc
  have hf0 : st.objects[fid]? = some (.frame f) := by
    rw [← hV.eq_of_not_translation' (fun r h => by rw [hf] at h; cases h)
      (fun t h => by rw [hf] at h; cases h)]; exact hf
  have hG : st.getFrame? fid = some f := (SystemState.getFrame?_eq_some_iff st fid f).2 hf0
  have hP : capabilityMappedPage st cap = some ⟨root.asid, v, f.base, true, e⟩ := by
    simp [capabilityMappedPage, hmap, ht, hG]
  have hNot := hClr ⟨root.asid, v, f.base, true, e⟩ (by simp [slotMappedPages, hc0, hP])
  have hRes := resolveAsidRoot_of_root hW1 hr hB
  unfold mappedPageLive at hNot
  simp only [hRes, Architecture.leafMapsTo_of_translation hm, he] at hNot
  simp at hNot

/-- **A free-index write keeps the mappings recorded**: it rewrites one slot's
free index, keeping the capability's target and record. -/
theorem setCapFreeIndex_preserves_liveMappingsRecorded {st : SystemState} {addr : CSpaceAddr}
    {idx : Nat} (hInv : st.objects.invExt) (hL : st.liveMappingsRecorded) :
    (setCapFreeIndex st addr idx).liveMappingsRecorded := by
  cases hO : st.objects[addr.cnode]? with
  | none => unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hO]; exact hL
  | some o =>
    cases o with
    | cnode cn =>
      have hS := setCapFreeIndex_eq_storeObject (idx := idx) hO
      have hObj := storeObject_slotWriteObjects hInv hS hO rfl rfl
      cases hLk : cn.lookup addr.slot with
      | none =>
        have hEq : cn.setFreeIndex addr.slot idx = cn := by unfold CNode.setFreeIndex; rw [hLk]
        rw [hEq] at hS
        refine hL.of_slotWrite hObj (fun r c hc _ => ⟨r, c, ?_, rfl, rfl⟩)
          (storeObject_threadSlotsDrawnFrom hInv hS fun _ h => by cases h)
          (.of_pools_eq (storeObject_asidPools hS)
            (storeObject_asidPoolView hS hInv (SystemState.asidPoolAt?_of_kind hO)))
        rw [SystemState.slotCapAt_eq_bind] at hc ⊢
        by_cases hr : r.cnode = addr.cnode
        · rw [hr, storeObject_objects_eq _ _ _ _ hInv hS]; rw [hr, hO] at hc; exact hc
        · rw [storeObject_objects_ne _ _ _ _ _ hr hInv hS]; exact hc
      | some c0 =>
        rw [CNode.setFreeIndex_of_lookup hLk] at hS
        refine hL.of_slotWrite hObj (fun r c hc _ => ?_)
          (storeObject_threadSlotsDrawnFrom hInv hS fun _ h => by cases h)
          (.of_pools_eq (storeObject_asidPools hS)
            (storeObject_asidPoolView hS hInv (SystemState.asidPoolAt?_of_kind hO)))
        by_cases e : r = addr
        · subst e
          have h0 : st.slotCapAt r = some c0 := (SystemState.slotCapAt_of_object hO).trans hLk
          rw [h0] at hc; cases hc
          refine ⟨r, c0.withFreeIndex idx, ?_, Capability.withFreeIndex_target _ _, rfl⟩
          rw [SystemState.slotCapAt_of_object (storeObject_objects_eq _ _ _ _ hInv hS)]
          exact CNode.lookup_insert_eq cn r.slot _ (CNode.slotsUnique_holds _)
            (CNode.slotAddressable_of_lookup _ _ _ hLk)
        · exact ⟨r, c, (SystemState.slotCapAt_storeObject_ne hInv hO hS
            (fun s' hs => CNode.lookup_insert_ne cn addr.slot s' _ (Ne.symm hs)
              (CNode.slotsUnique_holds _)) r e).trans hc, rfl, rfl⟩
    | _ => unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hO]; exact hL

/-- **Setting a derivation's source full keeps the mappings recorded.** -/
theorem untypedSourceSetFull_preserves_liveMappingsRecorded {st : SystemState} {src : CSpaceAddr}
    {cap : Capability} (hInv : st.objects.invExt) (hL : st.liveMappingsRecorded) :
    (untypedSourceSetFull st src cap).liveMappingsRecorded :=
  untypedSourceSetFull_of (P := SystemState.liveMappingsRecorded) hL
    fun _ => setCapFreeIndex_preserves_liveMappingsRecorded hInv hL

/-- **A derivation edge keeps the mappings recorded**: it writes link words. -/
theorem cdtAddChild_preserves_liveMappingsRecorded {st : SystemState} {p c : SlotRef}
    {op : DerivationOp} (hInv : st.objects.invExt) (hL : st.liveMappingsRecorded) :
    (st.cdtAddChild p c op).liveMappingsRecorded :=
  SystemState.liveMappingsRecorded.of_linkReach (SystemState.cdtAddChild_reach st p c op) hInv
    (SystemState.liveMappingsRecorded.of_objects_eq (st := st) rfl (.of_pools_eq rfl rfl) hL)

/-- **A derivation-node move keeps the mappings recorded**: it writes link words. -/
theorem cdtMove_preserves_liveMappingsRecorded {st : SystemState} {old new : SlotRef}
    (hInv : st.objects.invExt) (hL : st.liveMappingsRecorded) :
    (st.cdtMove old new).liveMappingsRecorded :=
  SystemState.liveMappingsRecorded.of_linkReach (SystemState.cdtMove_reach st old new) hInv
    (SystemState.liveMappingsRecorded.of_objects_eq (st := st) rfl (.of_pools_eq rfl rfl) hL)

/-- **The core delete of a slot whose record another slot also holds keeps the
mappings recorded**: every other slot keeps its capability, and a record the
deleted slot held is still held by a slot it names. -/
theorem cspaceDeleteSlotCore_preserves_liveMappingsRecorded {addr : CSpaceAddr}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (h : cspaceDeleteSlotCore addr st = .ok ((), st'))
    (hDup : ∀ cap, st.slotCapAt addr = some cap → cap.mapped = true →
      ∃ r, r ≠ addr ∧ st.slotCapAt r = some cap)
    (hL : st.liveMappingsRecorded) : st'.liveMappingsRecorded := by
  obtain ⟨o, hO, hH, hS⟩ := cspaceDeleteSlotCore_ok h
  have hp : o.mappingView = (none, none, none, (none, none)) := by
    cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.mappingView]
  have hq : (o.removeSlotCap addr.slot).mappingView = (none, none, none, (none, none)) := by
    cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.mappingView,
      KernelObject.removeSlotCap]
  obtain ⟨-, hOther⟩ := cspaceDeleteSlotCore_slotCapAt hInv h
  refine hL.of_slotWrite (storeObject_slotWriteObjects hInv hS hO hp hq) (fun r c hc hm => ?_)
    (cspaceDeleteSlotCore_threadSlotsDrawnFrom hInv h)
    (.of_pools_eq (storeObject_asidPools hS)
      (storeObject_asidPoolView hS hInv
        (SystemState.asidPoolAt?_of_kind hO (by cases o <;> simp_all [KernelObject.holdsSlots,
          KernelObject.objectType]))
        (by cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.objectType,
          KernelObject.removeSlotCap])))
  by_cases hr : r = addr
  · subst hr
    obtain ⟨r', hr', hc'⟩ := hDup c hc hm
    exact ⟨r', c, (hOther r' hr').trans hc', rfl, rfl⟩
  · exact ⟨r, c, (hOther r hr).trans hc, rfl, rfl⟩

theorem cspaceInsertSlot_objects_invExt {addr : CSpaceAddr} {cap : Capability}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (h : cspaceInsertSlot addr cap st = .ok ((), st')) : st'.objects.invExt := by
  obtain ⟨cn, -, -, -, hStore⟩ := cspaceInsertSlot_ok_decompose st st' addr cap h
  exact storeObject_preserves_objects_invExt _ _ _ _ hInv hStore

/-- **The copy keeps the mappings recorded**: it inserts a capability carrying
no record into an empty slot, adds a derivation edge and may set the source
full. -/
theorem cspaceCopy_preserves_liveMappingsRecorded {src dst : CSpaceAddr} {mask : AccessRightSet} {st st' : SystemState}
    (hInv : st.objects.invExt) (hL : st.liveMappingsRecorded)
    (h : cspaceCopy src dst mask st = .ok ((), st')) : st'.liveMappingsRecorded := by
  obtain ⟨cap, st2, -, -, hIns, -, rfl⟩ := cspaceCopy_ok_decompose h
  have hI2 := cspaceInsertSlot_objects_invExt hInv hIns
  exact untypedSourceSetFull_preserves_liveMappingsRecorded
    ((SystemState.cdtAddChild_reach st2 src dst .copy).invExt hI2)
    (cdtAddChild_preserves_liveMappingsRecorded hI2
      (cspaceInsertSlot_preserves_liveMappingsRecorded hInv hIns hL))

/-- **The mint keeps the mappings recorded**: an insert into an empty slot. -/
theorem cspaceMint_preserves_liveMappingsRecorded {src dst : CSpaceAddr}
    {rights : AccessRightSet} {badge : Option SeLe4n.Badge} {st st' : SystemState}
    (hInv : st.objects.invExt) (hL : st.liveMappingsRecorded)
    (h : cspaceMint src dst rights badge st = .ok ((), st')) : st'.liveMappingsRecorded := by
  obtain ⟨-, child, -, hIns, -⟩ := cspaceMint_ok_decompose src dst rights badge st st' h
  exact cspaceInsertSlot_preserves_liveMappingsRecorded hInv hIns hL

/-- **The `.cspaceMint` arm keeps the mappings recorded**: the mint, a
derivation edge, and the source set full. -/
theorem cspaceMintWithCdt_preserves_liveMappingsRecorded {src dst : CSpaceAddr}
    {rights : AccessRightSet} {badge : Option SeLe4n.Badge} {st st' : SystemState}
    (hInv : st.objects.invExt) (hL : st.liveMappingsRecorded)
    (h : cspaceMintWithCdt src dst rights badge st = .ok ((), st')) :
    st'.liveMappingsRecorded := by
  unfold cspaceMintWithCdt at h
  cases hM : cspaceMint src dst rights badge st with
  | error e => rw [hM] at h; cases h
  | ok pr =>
    obtain ⟨⟨⟩, st1⟩ := pr
    rw [hM] at h
    obtain ⟨-, child, -, hIns, -⟩ := cspaceMint_ok_decompose src dst rights badge st st1 hM
    have hI1 := cspaceInsertSlot_objects_invExt hInv hIns
    have hL1 := cspaceMint_preserves_liveMappingsRecorded hInv hL hM
    simp only at h
    split at h
    · split at h
      · cases h
      · cases h
        exact untypedSourceSetFull_preserves_liveMappingsRecorded
          ((SystemState.cdtAddChild_reach st1 src dst .mint).invExt hI1)
          (cdtAddChild_preserves_liveMappingsRecorded hI1 hL1)
    · cases h
      exact cdtAddChild_preserves_liveMappingsRecorded hI1 hL1

/-- **The move keeps the mappings recorded**: the capability, with its record,
is inserted into the empty destination before the source is emptied, so the
record is held throughout, and the derivation node then moves with it. -/
theorem cspaceMove_preserves_liveMappingsRecorded {src dst : CSpaceAddr} {st st' : SystemState}
    (hInv : st.objects.invExt) (hL : st.liveMappingsRecorded)
    (h : cspaceMove src dst st = .ok ((), st')) : st'.liveMappingsRecorded := by
  unfold cspaceMove at h
  by_cases hSelf : src = dst
  · simp [hSelf] at h
  simp only [hSelf, ↓reduceIte] at h
  cases hSrc : cspaceLookupSlot src st with
  | error e => rw [hSrc] at h; cases h
  | ok pair =>
    obtain ⟨cap, st1⟩ := pair
    have hSt1 : st1 = st := cspaceLookupSlot_state_eq st st1 src cap hSrc
    subst hSt1
    have hCapSrc : st1.slotCapAt src = some cap :=
      SystemState.slotCapAt_of_lookupSlotCap (cspaceLookupSlot_ok_lookupSlotCap hSrc)
    rw [hSrc] at h
    simp only at h
    cases hNN : cap.toNonNull? with
    | none => rw [hNN] at h; cases h
    | some capNN =>
      rw [hNN] at h
      simp only at h
      have hVal : capNN.val = cap := by
        unfold Capability.toNonNull? at hNN
        split at hNN
        · cases hNN; rfl
        · cases hNN
      cases hIns : cspaceInsertSlot dst capNN.val st1 with
      | error e => rw [hIns] at h; cases h
      | ok pr2 =>
        obtain ⟨⟨⟩, st2⟩ := pr2
        rw [hIns] at h
        simp only at h
        cases hDel : cspaceDeleteSlotCore src st2 with
        | error e => rw [hDel] at h; cases h
        | ok pr3 =>
          obtain ⟨⟨⟩, st3⟩ := pr3
          rw [hDel] at h
          simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
          subst h
          have hI2 := cspaceInsertSlot_objects_invExt hInv hIns
          have hL2 := cspaceInsertSlot_preserves_liveMappingsRecorded hInv hIns hL
          have hDst : st2.slotCapAt dst = some cap := hVal ▸ cspaceInsertSlot_slotCapAt_self hInv hIns
          have hSrc2 : st2.slotCapAt src = some cap := by
            rw [cspaceInsertSlot_slotCapAt_ne hInv hIns src hSelf]; exact hCapSrc
          have hL3 := cspaceDeleteSlotCore_preserves_liveMappingsRecorded hI2 hDel
            (fun c hc _ => ⟨dst, Ne.symm hSelf, by rw [hSrc2] at hc; cases hc; exact hDst⟩) hL2
          obtain ⟨o, -, -, hS3⟩ := cspaceDeleteSlotCore_ok hDel
          exact cdtMove_preserves_liveMappingsRecorded
            (storeObject_preserves_objects_invExt _ _ _ _ hI2 hS3) hL3

/-- **The reply-cap mint keeps the mappings recorded**: it inserts a reply
capability, which carries no record, into an empty slot and adds a derivation
edge. -/
theorem mintReplyCapWithCdt_preserves_liveMappingsRecorded {src dst : CSpaceAddr}
    {st st' : SystemState} (hInv : st.objects.invExt) (hL : st.liveMappingsRecorded)
    (h : mintReplyCapWithCdt src dst st = .ok ((), st')) : st'.liveMappingsRecorded := by
  unfold mintReplyCapWithCdt at h
  cases hM : mintReplyCap src dst st with
  | error e => rw [hM] at h; cases h
  | ok pr =>
    obtain ⟨⟨⟩, st1⟩ := pr
    rw [hM] at h
    cases h
    unfold mintReplyCap at hM
    cases hLk : cspaceLookupSlot src st with
    | error e => rw [hLk] at hM; cases hM
    | ok pair =>
      obtain ⟨parent, st0⟩ := pair
      have hSt0 : st0 = st := cspaceLookupSlot_state_eq st st0 src parent hLk
      subst hSt0
      rw [hLk] at hM
      simp only at hM
      split at hM
      · split at hM
        · have hI1 := cspaceInsertSlot_objects_invExt hInv hM
          exact cdtAddChild_preserves_liveMappingsRecorded hI1
            (cspaceInsertSlot_preserves_liveMappingsRecorded hInv hM hL)
        · cases hM
      · cases hM

/-- **What a finalising delete chain carries**: the capability invariants, the
teardown's well-formedness and the mapping records together, each step's
preservation of the third reading the first two. -/
def mappingRecordsCarried (st : SystemState) : Prop :=
  capabilityInvariantBundle st ∧ teardownWellFormed st ∧ st.liveMappingsRecorded

theorem cspaceDeleteSlotFinalising_preserves_mappingRecordsCarried (ec : Concurrency.CoreId)
    (hK : DeleteKeepsTableRefs ec)
    (addr : CSpaceAddr) (st st' : SystemState) (h : mappingRecordsCarried st)
    (hD : cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) : mappingRecordsCarried st' :=
  ⟨cspaceDeleteSlotFinalising_preserves_capabilityInvariantBundle ec addr st st' h.1 hD,
    cspaceDeleteSlotFinalising_preserves_teardownWellFormed ec h.2.1 hD,
    cspaceDeleteSlotFinalising_preserves_liveMappingsRecorded ec addr st st' h.1 h.2.1 h.2.2 hK hD⟩

theorem finaliseFinalObject_preserves_mappingRecordsCarried (target : UInt32) (st : SystemState)
    (h : mappingRecordsCarried st) : mappingRecordsCarried (finaliseFinalObject target st) :=
  ⟨finaliseFinalObject_preserves_capabilityInvariantBundle target st h.1,
    (finaliseFinalObject_preserves_teardownWellFormed target st h.2.1).1,
    finaliseFinalObject_preserves_liveMappingsRecorded target st h.2.1.1 h.2.2⟩

/-- **Filling a slot in place with a capability that records no mapping draws
every thread slot from the pre-state.** -/
theorem insertSlotCap_threadSlotsDrawnFrom {st st' : SystemState} {a : SlotRef}
    {o : KernelObject} {cap : Capability} (hInv : st.objects.invExt)
    (hO : st.objects[a.cnode]? = some o) (hs : o.hasSlot a.slot) (hM : cap.mapping = none)
    (hS : storeObject a.cnode (o.insertSlotCap a.slot cap) st = .ok ((), st')) :
    SystemState.threadSlotsDrawnFrom st st' := by
  refine SystemState.threadSlotsDrawnFrom.of_key a.cnode
    (fun j hj => storeObject_objects_ne _ _ _ j _ hj hInv hS) fun t' hT s c hc => ?_
  rw [storeObject_objects_eq _ _ _ _ hInv hS] at hT
  have hE := KernelObject.slotCap_insertSlotCap hs cap s
  rw [Option.some.inj hT, show (KernelObject.tcb t').slotCap s = some c from hc] at hE
  split at hE
  · cases hE; exact .inl hM
  · cases o with
    | tcb t => exact .inr ⟨t, hO, hE.symm⟩
    | _ => cases hT

/-- **An exchange of two slots whose capabilities name slot holders keeps the
mappings recorded.**  seL4's `capSwapForDelete` moves zombies, which map no
page; the exchange drops both records, and neither was a live mapping's, since a
record is a frame capability's. -/
theorem exchangeSlots_preserves_liveMappingsRecorded {st : SystemState} {a b : SlotRef}
    (hInv : st.objects.invExt) (hA : st.slotNamesHolder a) (hB : st.slotNamesHolder b)
    (hL : st.liveMappingsRecorded) : (st.exchangeSlots a b).liveMappingsRecorded := by
  obtain ⟨ca, xa, oxa, ha, hNa, hXa, hHxa⟩ := hA
  obtain ⟨cb, xb, oxb, hb, hNb, hXb, hHxb⟩ := hB
  obtain ⟨oa, st1, ob, st2, hOa, hHa, hSa, h1, hOb, hHb, hSb, h2, hE⟩ :=
    SystemState.exchangeSlots_decompose hInv ha hb
  have F1 := SlotRefilled.of_store hInv hOa hHa hSa h1
  have F2 := SlotRefilled.of_store F1.invExt hOb hHb hSb h2
  have hV : ∀ {o : KernelObject}, o.holdsSlots = true → o.mappingView = (none, none, none, (none, none)) := by
    intro o h; cases o <;> first | rfl | simp [KernelObject.holdsSlots] at h
  have hP : ∀ {s : SystemState} {r : SlotRef} {o : KernelObject}, s.objects[r.cnode]? = some o →
      o.holdsSlots = true → ∀ {s' : SystemState} {c : Capability}, s.objects.invExt →
      storeObject r.cnode (o.insertSlotCap r.slot c) s = .ok ((), s') →
      SystemState.asidBindingsSub s s' := fun hO hH _ _ hI hS =>
    .of_pools_eq (storeObject_asidPools hS) (storeObject_asidPoolView hS hI
      (SystemState.asidPoolAt?_of_kind hO (by
        rename_i o _ _; cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.objectType]))
      (by rename_i o _ _; cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.objectType,
        KernelObject.insertSlotCap]))
  have w1 := storeObject_slotWriteObjects hInv h1 hOa (hV hHa)
    (hV (by rw [KernelObject.holdsSlots_insertSlotCap]; exact hHa))
  have w2 := storeObject_slotWriteObjects F1.invExt h2 hOb (hV hHb)
    (hV (by rw [KernelObject.holdsSlots_insertSlotCap]; exact hHb))
  have w : ∀ j : SeLe4n.ObjId, st2.objects[j]? = st.objects[j]? ∨
      ∃ pre post : KernelObject, st.objects[j]? = some pre ∧ st2.objects[j]? = some post ∧
        pre.mappingView = (none, none, none, (none, none)) ∧ post.mappingView = (none, none, none, (none, none)) := by
    intro j
    rcases w2 j with e2 | ⟨p2, q2, hpNext, hq2, vp2, vq2⟩ <;>
      rcases w1 j with e1 | ⟨p1, q1, hpFirst, hq1, vp1, vq1⟩
    · exact .inl (e2.trans e1)
    · exact .inr ⟨p1, q1, hpFirst, e2.trans hq1, vp1, vq1⟩
    · exact .inr ⟨p2, q2, e1 ▸ hpNext, hq2, vp2, vq2⟩
    · exact .inr ⟨p1, q2, hpFirst, hq2, vp1, vq2⟩
  -- A record's slot is neither exchanged slot: its capability names a frame.
  have hNe : ∀ {r : SlotRef} {c cap : Capability} {x fid : SeLe4n.ObjId} {o : KernelObject}
      {f : FrameObject}, st.slotCapAt r = some c → c.namedObject = some x →
      st.objects[x]? = some o → o.holdsSlots = true → st.slotCapAt r = some cap →
      cap.target = .object fid → st.objects[fid]? = some (.frame f) → False := by
    intro r c cap x fid o f hc hx hO hH hcap ht hf
    rw [hc] at hcap; cases hcap
    have : x = fid := by
      have hN : c.namedObject = some fid := by simp [Capability.namedObject, ht]
      rw [hx] at hN; exact Option.some.inj hN
    subst this
    rw [hO] at hf; cases hf
    simp [KernelObject.holdsSlots] at hH
  have hK : SystemState.mappingRecordsKept st st2 := by
    rintro asid v p q e ⟨r, cap, fid, f, hc, ht, hf, hbase, hq, hm⟩
    have hra : r ≠ a := fun e => by subst e; exact hNe ha hNa hXa hHxa hc ht hf
    have hrb : r ≠ b := fun e => by subst e; exact hNe hb hNb hXb hHxb hc ht hf
    refine ⟨r, cap, fid, f, ?_, ht, ?_, hbase, hq, hm⟩
    · rw [F2.slotCapAt, ite_eq_right hrb, F1.slotCapAt, ite_eq_right hra]; exact hc
    · rcases w fid with e' | ⟨pre, post, hpre, -, hv, -⟩
      · exact e'.trans hf
      · rw [hf] at hpre; cases hpre; simp [KernelObject.mappingView] at hv
  have hL2 : st2.liveMappingsRecorded := hL.of_slotWriteKept w hK
    ((insertSlotCap_threadSlotsDrawnFrom hInv hOa hSa rfl h1).trans
      (insertSlotCap_threadSlotsDrawnFrom F1.invExt hOb hSb rfl h2))
    ((hP hOa hHa hInv h1).trans (hP hOb hHb F1.invExt h2))
  rw [hE]
  exact SystemState.liveMappingsRecorded.of_linkReach (SystemState.cdtExchange_reach st2 a b)
    F2.invExt (SystemState.liveMappingsRecorded.of_objects_eq (st := st2) rfl
      (.of_objects_eq rfl rfl) hL2)

theorem exchangeSlots_preserves_mappingRecordsCarried (a b : SlotRef) (st : SystemState)
    (h : mappingRecordsCarried st) (hA : st.slotNamesHolder a) (hB : st.slotNamesHolder b) :
    mappingRecordsCarried (st.exchangeSlots a b) :=
  ⟨exchangeSlots_preserves_capabilityInvariantBundle h.1 a b, (exchangeSlots_teardown h.2.1 a b).1,
    exchangeSlots_preserves_liveMappingsRecorded h.2.1.1 hA hB h.2.2⟩

/-- **The finalising revocation keeps every live mapping recorded**: a run of
finalising deletes (`cspaceRevokeCdtFinalising_closed`). -/
theorem cspaceRevokeCdtFinalising_preserves_liveMappingsRecorded (ec : Concurrency.CoreId)
    (addr : CSpaceAddr) (st st' : SystemState) (hInv : capabilityInvariantBundle st)
    (hW : teardownWellFormed st) (hL : st.liveMappingsRecorded) (hK : DeleteKeepsTableRefs ec)
    (h : cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) :
    st'.liveMappingsRecorded :=
  (cspaceRevokeCdtFinalising_closed mappingRecordsCarried
    (cspaceDeleteSlotFinalising_preserves_mappingRecordsCarried ec hK)
    finaliseFinalObject_preserves_mappingRecordsCarried
    exchangeSlots_preserves_mappingRecordsCarried ⟨hInv, hW, hL⟩ h).2.2

/-- **The zombie delete keeps every live mapping recorded**: a chain of
finalising deletes and finalisations (`cspaceDeleteSlotZombie_closed`). -/
theorem cspaceDeleteSlotZombie_preserves_liveMappingsRecorded (ec : Concurrency.CoreId)
    (addr : CSpaceAddr) (st st' : SystemState) (hInv : capabilityInvariantBundle st)
    (hW : teardownWellFormed st) (hL : st.liveMappingsRecorded) (hK : DeleteKeepsTableRefs ec)
    (h : cspaceDeleteSlotZombie ec addr st = .ok ((), st')) :
    st'.liveMappingsRecorded :=
  (cspaceDeleteSlotZombie_closed mappingRecordsCarried
    (cspaceDeleteSlotFinalising_preserves_mappingRecordsCarried ec hK)
    finaliseFinalObject_preserves_mappingRecordsCarried
    exchangeSlots_preserves_mappingRecordsCarried ⟨hInv, hW, hL⟩ h).2.2

end SeLe4n.Kernel
