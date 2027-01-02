-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.MappingRecordStage.PageSteps
import SeLe4n.Kernel.WritesStage.FinaliseKept
import SeLe4n.Kernel.MappingRecordStage.Scheduling
import SeLe4n.Kernel.Capability.Invariant.Preservation.MappingRecords

/-! # The page steps of the delete chains

WS-UC UC8: a finalising delete, the finalisation of the object it destroyed
and a slot exchange, each read as a `PageStep`.  A delete only takes things
away: it empties slots, takes objects out of the store, shrinks address
spaces and detaches tables.  So it requires no byte zero that the state before
it did not, and owns no page the state before it did not.  The writes it
records are the descriptor stores that clear a parent entry or a leaf, each
into a table page the state owns, and zeroings, invalidations and interrupt
masks, which store nothing.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

variable {st st' : SystemState}

/-- An object of a store after an erase is one the store held. -/
theorem objects_of_erase {s : ObjectStore} {id k : SeLe4n.ObjId} {o : KernelObject}
    (hInv : s.invExt) (h : (s.erase id)[k]? = some o) : s[k]? = some o := by
  by_cases hk : id = k
  · subst hk; rw [ObjectStore.getElem?_erase_self _ _ hInv] at h; cases h
  · rwa [ObjectStore.getElem?_erase_ne _ _ _ (fun e => hk (eq_of_beq e)) hInv] at h

/-- **A step whose every object is one its start held requires no new byte.** -/
theorem requiredFrom_of_objectsSub (hO : ∀ (k : SeLe4n.ObjId) (o : KernelObject), st'.objects[k]? = some o → st.objects[k]? = some o) :
    requiredFrom st st' := by
  rintro a ⟨r, cap, oid, ut, hc, ht, ho, hd, h1, h2⟩
  refine ⟨r, cap, oid, ut, ?_, ht, hO _ _ ho, hd, h1, h2⟩
  rw [SystemState.slotCapAt_eq_bind] at hc ⊢
  cases hR : st'.objects[r.cnode]? with
  | none => rw [hR] at hc; cases hc
  | some o => rw [hR] at hc; rw [hO _ _ hR]; exact hc

/-- **A step whose every object is one its start held owns no new page.** -/
theorem pagesFrom_of_objectsSub (hO : ∀ (k : SeLe4n.ObjId) (o : KernelObject), st'.objects[k]? = some o → st.objects[k]? = some o) :
    pagesFrom st st' := by
  rintro a ⟨oid, o, p, ho, hp, hw⟩
  exact ⟨oid, o, p, hO _ _ ho, hp, hw⟩

/-- **A detached root owns no page the root did not.** -/
theorem ownsPage_withoutSubtree {root : VSpaceRoot} {inst : PageTableInstall} {p : SeLe4n.PAddr}
    (hp : KernelObject.ownsPage (.vspaceRoot (root.withoutSubtree inst)) p) :
    KernelObject.ownsPage (.vspaceRoot root) p := by
  rcases hp with hp | ⟨v, pr, hv⟩
  · exact .inl (by simpa only [Architecture.withoutSubtree_tableBase] using hp)
  · exact .inr ⟨v, pr, Architecture.withoutSubtree_mappings_sub hv⟩

end SeLe4n.Kernel

namespace SeLe4n.Model.SystemState.PageStep

open SeLe4n.Kernel

variable {H : Prop} {st st' : SystemState}

/-- **A step that takes objects out and records writes storing nothing: its
page step.** -/
theorem of_objectsSub {ws : List Architecture.PhysicalWrite}
    (hO : ∀ (k : SeLe4n.ObjId) (o : KernelObject), st'.objects[k]? = some o → st.objects[k]? = some o)
    (hW : st'.pendingPhysicalWrites = st.pendingPhysicalWrites ++ ws)
    (hNS : ∀ w ∈ ws, ∀ a, ¬ w.stores a) : PageStep H st st' :=
  fun _ hP => ⟨hP.of_from (requiredFrom_of_objectsSub hO) (pagesFrom_of_objectsSub hO),
    ClearedStage.of_noStores hW hNS fun a h => .inl (requiredFrom_of_objectsSub hO a h)⟩

/-- An erase: its page step. -/
theorem withObjectErased {id : SeLe4n.ObjId} (hInv : st.objects.invExt) :
    PageStep H st (withObjectErased st id) :=
  of_objectsSub (ws := []) (fun _ _ h => objects_of_erase hInv h) (by simp; rfl)
    (by simp)

/-- A slot holder holds no mapping facts. -/
theorem mappingView_of_holdsSlots {o : KernelObject} (h : o.holdsSlots = true) :
    o.mappingView = (none, none, none, (none, none)) := by
  cases o <;> first | rfl | simp [KernelObject.holdsSlots] at h

/-- **An exchange of two slots: its page step**: each slot takes the other's
capability, so every capability after it is one before it, with its index; it
writes slot holders alone and records nothing. -/
theorem exchangeSlots {a b : SlotRef} (hInv : st.objects.invExt) :
    PageStep H st (st.exchangeSlots a b) := by
  cases ha : st.slotCapAt a with
  | none => rw [show st.exchangeSlots a b = st by unfold SystemState.exchangeSlots; rw [ha]]; exact refl _
  | some ca =>
  cases hb : st.slotCapAt b with
  | none => rw [show st.exchangeSlots a b = st by unfold SystemState.exchangeSlots; rw [ha, hb]]; exact refl _
  | some cb =>
  obtain ⟨oa, st1, ob, st2, hOa, hHa, hSa, h1, hOb, hHb, hSb, h2, hE⟩ :=
    SystemState.exchangeSlots_decompose hInv ha hb
  have F1 := SlotRefilled.of_store hInv hOa hHa hSa h1
  have F2 := SlotRefilled.of_store F1.invExt hOb hHb hSb h2
  have w1 := storeObject_slotWriteObjects hInv h1 hOa (mappingView_of_holdsSlots hHa)
    (mappingView_of_holdsSlots (by rw [KernelObject.holdsSlots_insertSlotCap]; exact hHa))
  have w2 := storeObject_slotWriteObjects F1.invExt h2 hOb (mappingView_of_holdsSlots hHb)
    (mappingView_of_holdsSlots (by rw [KernelObject.holdsSlots_insertSlotCap]; exact hHb))
  have w : slotHoldersOnly st st2 := by
    intro j
    rcases w2 j with e2 | ⟨p2, q2, hpNext, hq2, vp2, vq2⟩ <;>
      rcases w1 j with e1 | ⟨p1, q1, hpFirst, hq1, vp1, vq1⟩
    · exact .inl (e2.trans e1)
    · exact .inr ⟨p1, q1, hpFirst, e2.trans hq1, vp1, vq1⟩
    · exact .inr ⟨p2, q2, e1 ▸ hpNext, hq2, vp2, vq2⟩
    · exact .inr ⟨p1, q2, hpFirst, hq2, vp1, vq2⟩
  have hC : untypedCapsCovered st st2 := by
    intro r c oid ut hc ht _ _
    rw [F2.slotCapAt] at hc
    split at hc
    · cases hc; exact .inr ⟨a, ca, ha, ht, Nat.le_refl _⟩
    · rw [F1.slotCapAt] at hc
      split at hc
      · cases hc; exact .inr ⟨b, cb, hb, ht, Nat.le_refl _⟩
      · exact .inr ⟨r, c, hc, ht, Nat.le_refl _⟩
  rw [hE]
  refine (of_kept (requiredFrom_of_slotHoldersOnly w hC) (pagesFrom_of_slotHoldersOnly w)
    ((storeObject_pendingPhysicalWrites_eq _ _ _ _ h2).trans
      (storeObject_pendingPhysicalWrites_eq _ _ _ _ h1))).trans ?_
  exact (of_objects_eq (st' := { st2 with cdt := st2.cdt.exchangeNodes a b }) rfl rfl).trans
    (of_linkReach (SystemState.cdtExchange_reach st2 a b) F2.invExt
      (by rw [(SystemState.cdtExchange_reach st2 a b).fields]; rfl))

/-- **A derivation splice: its page step.** -/
theorem cdtSplice (hInv : st.objects.invExt) (n : SlotRef) : PageStep H st (st.cdtSplice n) :=
  (of_objects_eq (st' := { st with cdt := st.cdt.spliceNode n }) rfl rfl).trans
    (of_linkReach (SystemState.cdtSplice_reach st n) hInv
      (by rw [(SystemState.cdtSplice_reach st n).fields]; rfl))

/-- **A delete: its page step**: the core delete empties the slot, the carve
record and the derivation splice write ghosts and link words. -/
theorem cspaceDeleteSlot {addr : CSpaceAddr} (hInv : st.objects.invExt)
    (h : SeLe4n.Kernel.cspaceDeleteSlot addr st = .ok ((), st')) : PageStep H st st' := by
  unfold SeLe4n.Kernel.cspaceDeleteSlot at h
  cases hC : SeLe4n.Kernel.cspaceDeleteSlotCore addr st with
  | error e => rw [hC] at h; cases h
  | ok pr =>
    obtain ⟨⟨⟩, st1⟩ := pr
    rw [hC] at h
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
    subst h
    obtain ⟨_, -, -, hS⟩ := cspaceDeleteSlotCore_ok hC
    have hI1 := storeObject_preserves_objects_invExt _ _ _ _ hInv hS
    have h2 : PageStep H st1 (st1.loseCarve (st.slotFinalObject addr.cnode addr.slot)) :=
      of_objects_eq (by unfold SystemState.loseCarve SystemState.modifyCdt; rfl)
        (by unfold SystemState.loseCarve SystemState.modifyCdt; rfl)
    have h3 : PageStep H (st1.loseCarve (st.slotFinalObject addr.cnode addr.slot))
        (spliceDeletedCdtNode (st1.loseCarve (st.slotFinalObject addr.cnode addr.slot)) addr) :=
      cdtSplice (by unfold SystemState.loseCarve SystemState.modifyCdt; exact hI1) addr
    exact (cspaceDeleteSlotCore hInv hC).trans (h2.trans h3)

/-- The detach's instruction-cache broadcast: its page step. -/
theorem detachIcacheBroadcast : PageStep H st (Architecture.detachIcacheBroadcast st) :=
  of_objects_eq rfl (by rw [Architecture.detachIcacheBroadcast_eq_with]; rfl)

/-- An ASID's TLB broadcast: its page step. -/
theorem tlbInvalidateAsidBroadcast {asid : SeLe4n.ASID} :
    PageStep H st (Architecture.tlbInvalidateAsidBroadcast st asid) :=
  of_objects_eq (by rw [Architecture.tlbInvalidateAsidBroadcast_eq_with])
    (by rw [Architecture.tlbInvalidateAsidBroadcast_eq_with]; rfl)

/-- **The detach's writes: their page step**: the parent entry's store lands in
the parent's table page, and the invalidation and the table page's zeroing
store nothing. -/
theorem performDetachWrites {root : VSpaceRoot} {inst : PageTableInstall} {table : SeLe4n.ObjId} :
    PageStep H st (Architecture.performDetachWrites st root inst table) := by
  have hR : PageStep H st (Architecture.recordPhysicalWrites st
      (Architecture.detachWrites st root inst table)) := by
    refine recordPhysicalWrites fun w hw a hs => ?_
    unfold Architecture.detachWrites at hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_append.mp hw with hw | hw
      · exact objectPage_of_slotStore hw a hs
      · split at hw
        · simp only [List.mem_singleton] at hw; subst hw
          obtain ⟨q, v, hq, -⟩ := hs; simp [Architecture.PhysicalWrite.storedWord?] at hq
        · cases hw
    · unfold Architecture.tablePageZero? at hw
      cases hT : st.getPageTable? table with
      | none => rw [hT] at hw; cases hw
      | some t =>
        rw [hT] at hw
        simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hw; subst hw
        obtain ⟨q, v, hq, -⟩ := hs; simp [Architecture.PhysicalWrite.storedWord?] at hq
  unfold Architecture.performDetachWrites
  split
  · exact (hR.trans tlbInvalidateAsidBroadcast).trans detachIcacheBroadcast
  · exact hR.trans detachIcacheBroadcast

/-- **The table detach: its page step**, one table at a time: the detach's
writes, the root stored without the table's subtree, the parent entry
cleared. -/
theorem detachPageTablesState :
    ∀ (os : List (SeLe4n.ObjId × PageTableInstall)) {st : SystemState}, st.objects.invExt →
      PageStep H st (SeLe4n.Kernel.detachPageTablesState os st)
  | [], _, _ => refl _
  | o :: rest, st, hInv => by
    unfold SeLe4n.Kernel.detachPageTablesState
    cases hR : st.getVSpaceRoot? o.2.root with
    | none => exact detachPageTablesState rest hInv
    | some root =>
      simp only
      have hRo := (SystemState.getVSpaceRoot?_eq_some_iff st _ root).mp hR
      have h0 : PageStep H st (Architecture.performDetachWrites st root o.2 o.1) :=
        performDetachWrites
      have hI0 : (Architecture.performDetachWrites st root o.2 o.1).objects.invExt := by
        rw [Architecture.performDetachWrites_objects]; exact hInv
      have hRo0 : (Architecture.performDetachWrites st root o.2 o.1).objects[o.2.root]? =
          some (.vspaceRoot root) := by
        rw [Architecture.performDetachWrites_objects]; exact hRo
      have hS := storeObject_eq_storeObjectState o.2.root
        (.vspaceRoot (root.withoutSubtree o.2)) (Architecture.performDetachWrites st root o.2 o.1)
      have h1 := storeObject_pages (H := H) hI0 hS hRo0
        (fun _ => by simp only [KernelObject.slotCap]) (fun _ e => by cases e)
        fun p hp => ⟨o.2.root, _, hRo0, ownsPage_withoutSubtree hp⟩
      have hI1 := storeObject_preserves_objects_invExt _ _ _ _ hI0 hS
      have hE := Architecture.writeSlotEntry_eq_state o.2.root o.2.level o.2.index 0 0
        (storeObjectState o.2.root (.vspaceRoot (root.withoutSubtree o.2))
          (Architecture.performDetachWrites st root o.2 o.1))
      have h2 := writeSlotEntry (H := H) hI1 hE
      have hI2 := Architecture.writeSlotEntry_preserves_objects_invExt hI1 hE
      exact h0.trans (h1.trans (h2.trans (detachPageTablesState rest hI2)))

/-- **The finalisation of destroyed capabilities: its page step**: the table
detach, then the recorded pages' teardown. -/
theorem finaliseDestroyedCapabilitiesState {ec : Concurrency.CoreId} {named : List SeLe4n.ObjId}
    {pages : List MappedPage} (hInv : st.objects.invExt) :
    PageStep H st (SeLe4n.Kernel.finaliseDestroyedCapabilitiesState ec named pages st) := by
  unfold SeLe4n.Kernel.finaliseDestroyedCapabilitiesState
  have hI := (detachPageTables_ok_frame _ st _ hInv
    (detachPageTables_eq_ok_state (pageTablesOrphaned named st) st)).1
  exact (detachPageTablesState _ hInv).trans (unmapLivePagesState pages hI)

/-- **The finalisation of a destroyed object: its page step**: it keeps every
object's mapping facts and records nothing. -/
theorem finaliseFinalObject {target : UInt32} (hInv : st.objects.invExt) :
    PageStep H st (SeLe4n.Kernel.finaliseFinalObject target st) :=
  of_mappingFactsKept (finaliseFinalObject_frame target st hInv).mappingFactsKept
    (finaliseFinalObject_pendingPhysicalWrites target st)

/-- A carve record's retire: its page step. -/
theorem retireCarve {x : SeLe4n.ObjId} : PageStep H st (st.retireCarve x) :=
  of_objects_eq (by unfold SystemState.retireCarve SystemState.modifyCdt; rfl)
    (by unfold SystemState.retireCarve SystemState.modifyCdt; rfl)

/-- A passive object's erase: its page step. -/
theorem eraseRetiredObject {x : SeLe4n.ObjId} (hInv : st.objects.invExt) :
    PageStep H st (SeLe4n.Kernel.eraseRetiredObject st x) := by
  unfold SeLe4n.Kernel.eraseRetiredObject
  split
  · exact withObjectErased hInv
  · exact refl _

/-- An ASID's release round: its page step. -/
theorem asidReleaseRound {ec : Concurrency.CoreId} {a : SeLe4n.ASID} :
    PageStep H st (SeLe4n.Kernel.asidReleaseRound ec a st) := by
  unfold SeLe4n.Kernel.asidReleaseRound
  split
  · exact refl _
  · exact of_objects_eq rfl rfl

/-- A released ASID's invalidation: its page step. -/
theorem withAsidReleased {a : SeLe4n.ASID} : PageStep H st (SeLe4n.Kernel.withAsidReleased st a) := by
  unfold SeLe4n.Kernel.withAsidReleased
  split
  · exact refl _
  · exact of_objects_eq_noStores (ws := [.invalidateAsid a]) rfl
      (SystemState.pendingPhysicalWrites_recordPhysicalWrite _ _)
      (by simp [Architecture.PhysicalWrite.stores, Architecture.PhysicalWrite.storedWord?])

/-- **One entry of a pool's delete: its page step**: its ASID's invalidation
recorded, which stores no byte, and its round. -/
theorem asidPoolReleaseStep {ec : Concurrency.CoreId} {id : SeLe4n.ObjId} {slot i : Nat} :
    PageStep H st (SeLe4n.Kernel.asidPoolReleaseStep ec id slot i st) := by
  unfold SeLe4n.Kernel.asidPoolReleaseStep
  split
  · exact refl _
  dsimp only
  split
  · exact refl _
  next hA =>
  have h1 : PageStep H st (st.recordPhysicalWrite
      (.invalidateAsid (Architecture.asidPoolEntry slot i))) := by
    have := withAsidReleased (H := H) (st := st) (a := Architecture.asidPoolEntry slot i)
    unfold SeLe4n.Kernel.withAsidReleased at this
    rwa [ite_eq_right hA] at this
  exact h1.trans asidReleaseRound

/-- **A pool's delete loop: its page step.** -/
theorem asidPoolReleaseLoop {ec : Concurrency.CoreId} {id : SeLe4n.ObjId} {slot : Nat} :
    ∀ (n i : Nat) (s : SystemState), PageStep H s (SeLe4n.Kernel.asidPoolReleaseLoop ec id slot n i s)
  | 0, _, _ => refl _
  | n + 1, i, _ => asidPoolReleaseStep.trans (asidPoolReleaseLoop n (i + 1) _)

/-- The pool's release, as a page step: its loop over the pool's entries. -/
theorem asidPoolRelease {ec : Concurrency.CoreId} {id : SeLe4n.ObjId} {slot : Nat} :
    PageStep H st (SeLe4n.Kernel.asidPoolRelease ec id slot st) :=
  asidPoolReleaseLoop asidPoolSize 0 st

/-- The slot freed after a release and the pool erased: a page step after the
release's own. -/
theorem deleteAsidPoolTail {id : SeLe4n.ObjId} {slot : Nat} {r : SystemState}
    (hL : PageStep H st r) (hI : r.objects.invExt) :
    PageStep H st (SeLe4n.Kernel.withObjectErased (SeLe4n.Kernel.withAsidPoolCleared r slot) id) :=
  (hL.trans (of_objects_eq rfl rfl)).trans (withObjectErased hI)

/-- **A pool's delete: its page step**: the loop's records store no byte, the
table slot freed writes no object, and the pool is erased.  The release is
handed on whole (`deleteAsidPoolTail`), never unfolded: its 512 entries are no
term to reduce. -/
theorem deleteAsidPoolAt {ec : Concurrency.CoreId} {id : SeLe4n.ObjId} {slot : Nat}
    (hInv : st.objects.invExt) :
    PageStep H st (SeLe4n.Kernel.deleteAsidPoolAt ec id slot st) := by
  unfold SeLe4n.Kernel.deleteAsidPoolAt
  split
  · obtain ⟨_, _, _, _, _, hW⟩ := asidPoolRelease_eq_with ec id slot st
    exact deleteAsidPoolTail asidPoolRelease (by rw [hW]; exact hInv)
  · exact withObjectErased hInv

/-- **A carved object's retire: its page step**: a root's ASID entry cleared in
its pool, the object erased, the ASID's invalidation recorded. -/
theorem retireCarvedObject {id : SeLe4n.ObjId} (hInv : st.objects.invExt) :
    PageStep H st (SeLe4n.Kernel.retireCarvedObject st id) := by
  rw [retireCarvedObject_eq_impl]
  unfold retireCarvedObjectImpl
  split
  · exact withObjectErased hInv
  · exact withObjectErased hInv
  · exact withObjectErased hInv
  · split
    · exact (withAsidEntry.trans (withObjectErased
        (SystemState.withAsidEntry_objects_invExt _ _ hInv))).trans withAsidReleased
    · exact refl _
  · exact refl _

/-- **The final-delete retire: its page step.** -/
theorem retireFinalObject {ec : Concurrency.CoreId} {target : UInt32} {named : UInt32}
    (hInv : st.objects.invExt) :
    PageStep H st (SeLe4n.Kernel.retireFinalObject ec target named st) := by
  rcases retireFinalObject_cases ec target named st with ⟨-, h⟩ | ⟨-, -, -, h⟩ <;> rw [h]
  · exact of_objects_eq rfl rfl
  · have hI1 : (st.retireCarve ⟨target⟩).objects.invExt := by
      unfold SystemState.retireCarve SystemState.modifyCdt; exact hInv
    have h1 : PageStep H st (SeLe4n.Kernel.eraseRetiredObject (st.retireCarve ⟨target⟩) ⟨target⟩) :=
      retireCarve.trans (eraseRetiredObject hI1)
    have hI2 : (SeLe4n.Kernel.eraseRetiredObject (st.retireCarve ⟨target⟩) ⟨target⟩).objects.invExt := by
      rw [eraseRetiredObject_eq]; split
      · exact ObjectStore.invExt_erase _ _ hI1
      · exact hI1
    refine h1.trans ?_
    unfold retireMemoryObject
    split
    · exact (retireCarvedObject hI2).trans asidReleaseRound
    · split
      · exact deleteAsidPoolAt hI2
      · exact retireCarvedObject hI2

/-- **A line's signal turned off: its page step**: it records the line's mask,
which stores nothing. -/
theorem setIrqLineSignal_off {line : Nat} :
    PageStep H st (Architecture.setIrqLineSignal st line false) :=
  of_objects_eq_noStores (Architecture.setIrqLineSignal_objects _ _ false)
    (ws := [.setInterruptMask line (!false)])
    (by rw [Architecture.setIrqLineSignal, Architecture.setInterruptLineMask_pendingPhysicalWrites]; rfl)
    (by simp [Architecture.PhysicalWrite.stores, Architecture.PhysicalWrite.storedWord?])

/-- **The retire of what a final delete destroyed: its page step**: an
interrupt node's line masked, or the object finalised and retired. -/
theorem retireFinalisedObject {ec : Concurrency.CoreId} {target : UInt32} {finalWord : UInt32}
    (hInv : st.objects.invExt) :
    PageStep H st (SeLe4n.Kernel.retireFinalisedObject ec target finalWord st) := by
  unfold SeLe4n.Kernel.retireFinalisedObject
  split
  · unfold retireIrqNode
    exact setIrqLineSignal_off
  · exact (finaliseFinalObject hInv).trans
      (retireFinalObject (finaliseFinalObject_frame target st hInv).invExt)

/-- **A finalising delete: its page step**: the delete, the finalisation of
what it destroyed, the retire. -/
theorem cspaceDeleteSlotFinalising {ec : Concurrency.CoreId} {addr : CSpaceAddr}
    (hInv : st.objects.invExt)
    (h : SeLe4n.Kernel.cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) :
    PageStep H st st' := by
  obtain ⟨st1, st2, hD, hF, rfl⟩ := cspaceDeleteSlotFinalising_ok ec addr st st' h
  have hI1 := cspaceDeleteSlot_preserves_objects_invExt st st1 addr hInv hD
  rw [finaliseDestroyedCapabilities_eq_ok_state] at hF
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hF
  subst hF
  have hI2 := (finaliseDestroyedCapabilities_slots ec (slotPageTables st addr)
    (slotMappedPages st addr) st1 _ hI1
    (finaliseDestroyedCapabilities_eq_ok_state ec _ _ st1)).1
  exact (cspaceDeleteSlot hInv hD).trans
    ((finaliseDestroyedCapabilitiesState hI1).trans (retireFinalisedObject hI2))

/-- The chains' carried fact: the object table stays well formed and the page
step from the chain's start holds. -/
private theorem chainStep {ec : Concurrency.CoreId} {st0 : SystemState} :
    (∀ (c : CSpaceAddr) (s s' : SystemState), (s.objects.invExt ∧ PageStep H st0 s) →
      SeLe4n.Kernel.cspaceDeleteSlotFinalising ec c s = .ok ((), s') →
      (s'.objects.invExt ∧ PageStep H st0 s')) ∧
    (∀ (target : UInt32) (s : SystemState), (s.objects.invExt ∧ PageStep H st0 s) →
      ((SeLe4n.Kernel.finaliseFinalObject target s).objects.invExt ∧
        PageStep H st0 (SeLe4n.Kernel.finaliseFinalObject target s))) ∧
    (∀ (a b : SlotRef) (s : SystemState), (s.objects.invExt ∧ PageStep H st0 s) →
      s.slotNamesHolder a → s.slotNamesHolder b →
      ((s.exchangeSlots a b).objects.invExt ∧ PageStep H st0 (s.exchangeSlots a b))) :=
  ⟨fun c s s' ⟨hI, hP⟩ hD =>
    ⟨cspaceDeleteSlotFinalising_preserves_objects_invExt ec c s s' hI hD,
      hP.trans (cspaceDeleteSlotFinalising hI hD)⟩,
   fun target s ⟨hI, hP⟩ =>
    ⟨(finaliseFinalObject_frame target s hI).invExt, hP.trans (finaliseFinalObject hI)⟩,
   fun a b _ ⟨hI, hP⟩ _ _ => ⟨exchangeSlots_invExt hI a b, hP.trans (exchangeSlots hI)⟩⟩

/-- **The finalising revocation: its page step**: each of its steps is a
finalising delete, a finalisation or a slot exchange. -/
theorem cspaceRevokeCdtFinalising {ec : Concurrency.CoreId} {addr : CSpaceAddr}
    (hInv : st.objects.invExt)
    (h : SeLe4n.Kernel.cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) :
    PageStep H st st' :=
  let ⟨hD, hF, hE⟩ := chainStep (H := H) (ec := ec) (st0 := st)
  (SeLe4n.Kernel.cspaceRevokeCdtFinalising_closed _ hD hF hE ⟨hInv, refl _⟩ h).2

/-- **The zombie delete: its page step.** -/
theorem cspaceDeleteSlotZombie {ec : Concurrency.CoreId} {addr : CSpaceAddr}
    (hInv : st.objects.invExt)
    (h : SeLe4n.Kernel.cspaceDeleteSlotZombie ec addr st = .ok ((), st')) :
    PageStep H st st' :=
  let ⟨hD, hF, hE⟩ := chainStep (H := H) (ec := ec) (st0 := st)
  (SeLe4n.Kernel.cspaceDeleteSlotZombie_closed _ hD hF hE ⟨hInv, refl _⟩ h).2

end SeLe4n.Model.SystemState.PageStep

/-! ## A thread's space slot filled -/

namespace SeLe4n.Kernel

open SeLe4n.Model

variable {st : SystemState}

/-- A thread written with a space slot filled writes one thread over itself. -/
theorem slotHoldersOnly_insertSpaceCap (hInv : st.objects.invExt) (tid : SeLe4n.ThreadId)
    (slot : SeLe4n.Slot) (cap : Capability) :
    slotHoldersOnly st (st.updateTcb tid (·.insertSpaceCap slot cap)) := fun k => by
  cases hT : st.getTcb? tid with
  | none => rw [SystemState.updateTcb_eq_self_of_none hT]; exact .inl rfl
  | some t =>
    by_cases hk : k = tid.toObjId
    · subst hk
      refine .inr ⟨.tcb t, .tcb (t.insertSpaceCap slot cap),
        (SystemState.getTcb?_eq_some_iff st tid t).mp hT, ?_, rfl, rfl⟩
      rw [SystemState.updateTcb_eq_of_some hT]
      exact ObjectStore.getElem?_insert_self _ _ _ hInv
    · exact .inl (SystemState.updateTcb_objects_ne _ _ _ _ (Ne.symm hk) hInv)

/-- A filled space slot holds the capability put in; every other slot keeps its
capability. -/
theorem slotCapAt_insertSpaceCap_back (hInv : st.objects.invExt) {tid : SeLe4n.ThreadId}
    {slot : SeLe4n.Slot} {cap c : Capability} {r : SlotRef}
    (h : (st.updateTcb tid (·.insertSpaceCap slot cap)).slotCapAt r = some c) :
    c = cap ∨ st.slotCapAt r = some c := by
  cases hT : st.getTcb? tid with
  | none => rw [SystemState.updateTcb_eq_self_of_none hT] at h; exact .inr h
  | some t =>
    have hO := (SystemState.getTcb?_eq_some_iff st tid t).mp hT
    by_cases hk : r.cnode = tid.toObjId
    · have hO' : (st.updateTcb tid (·.insertSpaceCap slot cap)).objects[r.cnode]? =
          some (.tcb (t.insertSpaceCap slot cap)) := by
        rw [hk, SystemState.updateTcb_eq_of_some hT]
        exact ObjectStore.getElem?_insert_self _ _ _ hInv
      rw [SystemState.slotCapAt_of_object hO'] at h
      rcases TCB.spaceSlotCap_insertSpaceCap_back h with e | h'
      · exact .inl e
      · right; rw [SystemState.slotCapAt_of_object (hk ▸ hO)]; exact h'
    · right
      unfold SystemState.slotCapAt SystemState.getObject? at h ⊢
      rwa [SystemState.updateTcb_objects_ne _ _ _ _ (Ne.symm hk) hInv] at h

/-- **A space slot filled with a capability naming no RAM untyped requires no new
byte.** -/
theorem requiredFrom_insertSpaceCap (hInv : st.objects.invExt) {tid : SeLe4n.ThreadId}
    {slot : SeLe4n.Slot} {cap : Capability}
    (hU : ∀ oid ut, cap.target = .object oid → st.objects[oid]? = some (.untyped ut) → False) :
    requiredFrom st (st.updateTcb tid (·.insertSpaceCap slot cap)) := by
  have hS := slotHoldersOnly_insertSpaceCap hInv tid slot cap
  refine requiredFrom_of_slotHoldersOnly hS fun r c oid ut hc ht ho _ => ?_
  rcases slotCapAt_insertSpaceCap_back hInv hc with rfl | h
  · exfalso
    refine hU oid ut ht ?_
    rcases hS oid with e | ⟨pre, post, -, hq, -, hv⟩
    · rw [← e]; exact ho
    · rw [ho] at hq; cases hq; simp [KernelObject.mappingView] at hv
  · exact .inr ⟨r, c, h, ht, Nat.le_refl _⟩

end SeLe4n.Kernel

namespace SeLe4n.Model.SystemState.PageStep

open SeLe4n.Kernel

variable {H : Prop} {st st' : SystemState}

/-- **A space slot filled with a capability naming no RAM untyped: its page
step.** -/
theorem insertSpaceCap (hInv : st.objects.invExt) {tid : SeLe4n.ThreadId}
    {slot : SeLe4n.Slot} {cap : Capability}
    (hU : ∀ oid ut, cap.target = .object oid → st.objects[oid]? = some (.untyped ut) → False) :
    PageStep H st (st.updateTcb tid (·.insertSpaceCap slot cap)) :=
  of_kept (requiredFrom_insertSpaceCap hInv hU)
    (pagesFrom_of_slotHoldersOnly (slotHoldersOnly_insertSpaceCap hInv tid slot cap))
    (by rw [SystemState.updateTcb_eq_objects_update]; rfl)

/-- **A thread slot's copy: its page step**: the slot's delete, then a copy of a
source that names no untyped. -/
theorem threadSlotCopied {tid : SeLe4n.ThreadId} {t : TCB} {slot : SeLe4n.Slot}
    {srcCNode : SeLe4n.ObjId} {srcSlot : SeLe4n.Slot} {rights : AccessRightSet} {data : UInt64}
    (hInv : st.objects.invExt) (hT : st.getTcb? tid = some t)
    (hSrcNotUt : ∀ cap, SystemState.lookupSlotCap st { cnode := srcCNode, slot := srcSlot } =
      some cap → ∀ u, cap.target = .object u → st.getUntyped? u = none) :
    PageStep H st (SeLe4n.Kernel.threadSlotCopied st tid slot srcCNode srcSlot rights data) := by
  have hDel := copyIntoThreadSlot_delete hT slot
  have hP1 : PageStep H st _ := cspaceDeleteSlot hInv hDel
  have hI1 := cspaceDeleteSlot_preserves_objects_invExt st _ _ hInv hDel
  rcases threadSlotCopied_cases st tid slot srcCNode srcSlot rights data with ⟨-, e⟩ | ⟨cap, hCap, e⟩
  · rw [e]; exact hP1
  · rw [e]
    have hCapSt : SystemState.lookupSlotCap st { cnode := srcCNode, slot := srcSlot } = some cap := by
      rw [← threadSlotDeleted_lookupSlotCap hInv hT slot]; exact hCap
    refine hP1.trans ((insertSpaceCap hI1 fun oid ut ht ho => ?_).trans
      (cdtAddChild (SystemState.updateTcb_preserves_objects_invExt _ _ _ hI1) _ _ _))
    have hS := threadSlotCleared_store hT slot
    have hInvC := storeObject_preserves_objects_invExt _ _ _ _ hInv hS
    have hA := (spliceLostCdtNode_agree hInvC (st.slotFinalObject tid.toObjId slot)
      { cnode := tid.toObjId, slot := slot }).1
    have hu : (threadSlotCleared tid.toObjId slot st).getUntyped? oid = some ut := by
      rw [← hA.getUntyped?]; exact (SystemState.getUntyped?_eq_some_iff _ _ _).mpr ho
    have hu' : (threadSlotCleared tid.toObjId slot st).objects[oid]? = some (.untyped ut) :=
      (SystemState.getUntyped?_eq_some_iff _ _ _).mp hu
    have ht' : cap.target = .object oid := by simpa using ht
    by_cases hk : oid = tid.toObjId
    · subst hk; rw [storeObject_objects_eq _ _ _ _ hInv hS] at hu'; cases hu'
    · rw [storeObject_objects_ne _ _ _ _ _ hk hInv hS] at hu'
      have := hSrcNotUt cap hCapSt oid ht'
      rw [(SystemState.getUntyped?_eq_some_iff _ _ _).mpr hu'] at this; cases this


/-- The fact a thread slot's copy needs of its source: the source's capability
names no untyped. -/
private def SourceNotUntyped (s : SystemState) (src : CSpaceAddr) : Prop :=
  ∀ cap, SystemState.lookupSlotCap s src = some cap → ∀ u, cap.target = .object u →
    s.getUntyped? u = none

/-- A thread slot's set keeps every source naming no untyped. -/
private theorem SourceNotUntyped.threadSlotSet {ec : Concurrency.CoreId} {tid : SeLe4n.ThreadId}
    {t : TCB} {slot : SeLe4n.Slot} {srcCNode : SeLe4n.ObjId} {srcSlot : SeLe4n.Slot}
    {rights : AccessRightSet} {data : UInt64} {src : CSpaceAddr} (hInv : st.objects.invExt)
    (hT : st.getTcb? tid = some t) (h : SourceNotUntyped st src) :
    SourceNotUntyped (SeLe4n.Kernel.threadSlotSet ec st tid slot srcCNode srcSlot rights data) src :=
  fun cap hL u hu => threadSlotSet_getUntyped?_none ec hInv hT _ _ _ _ _
    (h cap (by rw [threadSlotSet_lookupSlotCap ec hInv hT] at hL; exact hL) u hu)

/-- **A thread slot's set: its page step**: the copy, then the retire of the
object the slot named. -/
theorem threadSlotSet {ec : Concurrency.CoreId} {tid : SeLe4n.ThreadId} {t : TCB}
    {slot : SeLe4n.Slot} {srcCNode : SeLe4n.ObjId} {srcSlot : SeLe4n.Slot}
    {rights : AccessRightSet} {data : UInt64}
    (hInv : st.objects.invExt) (hT : st.getTcb? tid = some t)
    (hSrcNotUt : ∀ cap, SystemState.lookupSlotCap st { cnode := srcCNode, slot := srcSlot } =
      some cap → ∀ u, cap.target = .object u → st.getUntyped? u = none) :
    PageStep H st (SeLe4n.Kernel.threadSlotSet ec st tid slot srcCNode srcSlot rights data) :=
  (threadSlotCopied hInv hT hSrcNotUt).trans
    (retireFinalObject (threadSlotCopied_tcb hInv hT slot srcCNode srcSlot rights data).2)

/-- **A space change: its page step**: three thread slot sets, each from a
source naming a CNode, a root or an endpoint, never an untyped. -/
theorem copyThreadSpaces {ec : Concurrency.CoreId} {vtid : SeLe4n.ValidThreadId}
    {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64} {fhSrc : CSpaceAddr}
    (hInv : st.objects.invExt)
    (h : SeLe4n.Kernel.copyThreadSpaces ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') :
    PageStep H st st' := by
  obtain ⟨tcb, t1, t2, hT, hC, hV, hF, hT1, hI1, hT2, hI2, rfl⟩ := copyThreadSpaces_ok_steps hInv h
  have hCn : SourceNotUntyped st cnSrc := fun cap hL u hu => by
    obtain ⟨cap', id, hL', hTg, hK⟩ := cspaceRootSourceAdmitted_spec hC
    rw [hL] at hL'; cases hL'; rw [hTg] at hu; cases hu
    unfold SystemState.getCNode? at hK; unfold SystemState.getUntyped?
    split at hK <;> simp_all
  have hVr : SourceNotUntyped st vrSrc := fun cap hL u hu => by
    obtain ⟨cap', id, hL', hTg, hK⟩ := vspaceRootSourceAdmitted_spec hV
    rw [hL] at hL'; cases hL'; rw [hTg] at hu; cases hu
    unfold SystemState.getVSpaceRoot? at hK; unfold SystemState.getUntyped?
    split at hK <;> simp_all
  have hFh : SourceNotUntyped st fhSrc := fun cap hL u hu => by
    obtain ⟨id, hTg, hEp⟩ := faultHandlerSourceAdmitted_spec hF cap hL
    rw [hTg] at hu; cases hu
    unfold SystemState.getEndpoint? at hEp; unfold SystemState.getUntyped?
    split at hEp <;> simp_all
  exact ((threadSlotSet hInv hT hCn).trans (threadSlotSet hI1 hT1 (hVr.threadSlotSet hInv hT))).trans
    (threadSlotSet hI2 hT2 ((hFh.threadSlotSet hInv hT).threadSlotSet hI1 hT1))

/-- **A space change through the zombie delete: its page step.** -/
theorem copyThreadSpacesZombie {ec : Concurrency.CoreId} {vtid : SeLe4n.ValidThreadId}
    {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64} {fhSrc : CSpaceAddr}
    (hInv : st.objects.invExt)
    (h : SeLe4n.Kernel.copyThreadSpacesZombie ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') :
    PageStep H st st' :=
  let ⟨hD, hF, hE⟩ := chainStep (H := H) (ec := ec) (st0 := st)
  (SeLe4n.Kernel.copyThreadSpacesZombie_closed _ hD hF hE
    (fun s s' ⟨hI, hP⟩ hS => ⟨by
      obtain ⟨_, _, _, -, -, -, -, -, -, hT2, hI2, rfl⟩ := copyThreadSpaces_ok_steps hI hS
      exact threadSlotSet_objects_invExt ec hI2 hT2 _ _ _ _ _, hP.trans (copyThreadSpaces hI hS)⟩)
    ⟨hInv, refl _⟩ h).2


/-- A table's record cleared, over a state recording its page's zeroing: its
page step. -/
private theorem tableUninstalled {tableId : SeLe4n.ObjId} {table : PageTableObject}
    (hInv : st.objects.invExt) (hT : st.objects[tableId]? = some (.pageTable table))
    (h : SeLe4n.Model.storeObject tableId (.pageTable table.uninstalled) st = .ok ((), st')) :
    PageStep H st st' :=
  storeObject_pages hInv h hT (fun _ => by simp only [KernelObject.slotCap]) (fun _ e => by cases e)
    fun p hp => ⟨tableId, _, hT, hp⟩

/-- A table's page zeroed then its record cleared: its page step. -/
private theorem zeroedTableUninstalled {tableId : SeLe4n.ObjId} {table : PageTableObject}
    (hInv : st.objects.invExt) (hT : st.objects[tableId]? = some (.pageTable table))
    (h : SeLe4n.Model.storeObject tableId (.pageTable table.uninstalled)
      (Architecture.recordPhysicalWrites st [.zeroPage table.base]) = .ok ((), st')) :
    PageStep H st st' := by
  have h0 : PageStep H st (Architecture.recordPhysicalWrites st [.zeroPage table.base]) :=
    recordPhysicalWrites fun w hw a hs => by
      simp only [List.mem_singleton] at hw; subst hw
      obtain ⟨q, v, hq, -⟩ := hs; simp [Architecture.PhysicalWrite.storedWord?] at hq
  have hO := Architecture.recordPhysicalWrites_objects st [.zeroPage table.base]
  exact h0.trans (tableUninstalled (by rw [hO]; exact hInv) (by rw [hO]; exact hT) h)

/-- **A page table's unmap: its page step**: the record cleared and the table's
page zeroed; for a live table, the root detached, its walk entries recorded and
the parent entry cleared. -/
theorem pageTableUnmap {tableId : SeLe4n.ObjId} (hInv : st.objects.invExt)
    (h : Architecture.pageTableUnmap tableId st = .ok ((), st')) : PageStep H st st' := by
  unfold Architecture.pageTableUnmap at h
  cases hT : st.getPageTable? tableId with
  | none => rw [hT] at h; cases h
  | some table =>
    have hTo : st.objects[tableId]? = some (.pageTable table) :=
      (SystemState.getPageTable?_eq_some_iff st _ table).mp hT
    simp only [hT] at h
    cases hI : table.installedIn with
    | none => simp only [hI, Except.ok.injEq, Prod.mk.injEq, true_and] at h; subst h; exact refl _
    | some inst =>
      simp only [hI] at h
      cases hR : st.getVSpaceRoot? inst.root with
      | none => simp only [hR] at h; exact zeroedTableUninstalled hInv hTo h
      | some root =>
        simp only [hR] at h
        split at h
        · cases hS1 : SeLe4n.Model.storeObject tableId (.pageTable table.uninstalled) st with
          | error e => rw [hS1] at h; cases h
          | ok pr =>
            obtain ⟨⟨⟩, st1⟩ := pr
            rw [hS1] at h; simp only at h
            have h1 := tableUninstalled (H := H) hInv hTo hS1
            have hI1 := storeObject_preserves_objects_invExt _ _ _ _ hInv hS1
            have hRo := (SystemState.getVSpaceRoot?_eq_some_iff st _ root).mp hR
            have hne : inst.root ≠ tableId := fun e => by rw [e, hTo] at hRo; cases hRo
            have hRo1 : st1.objects[inst.root]? = some (.vspaceRoot root) := by
              rw [storeObject_objects_ne _ _ _ _ _ hne hInv hS1]; exact hRo
            have h2 : PageStep H st1 (Architecture.performDetachWrites st1 root inst tableId) :=
              performDetachWrites
            have hI2 : (Architecture.performDetachWrites st1 root inst tableId).objects.invExt := by
              rw [Architecture.performDetachWrites_objects]; exact hI1
            have hRo2 : (Architecture.performDetachWrites st1 root inst tableId).objects[inst.root]? =
                some (.vspaceRoot root) := by
              rw [Architecture.performDetachWrites_objects]; exact hRo1
            cases hS2 : SeLe4n.Model.storeObject inst.root (.vspaceRoot (root.withoutSubtree inst))
                (Architecture.performDetachWrites st1 root inst tableId) with
            | error e => rw [hS2] at h; cases h
            | ok pr2 =>
              obtain ⟨⟨⟩, st2⟩ := pr2
              rw [hS2] at h; simp only at h
              have h3 := storeObject_pages (H := H) hI2 hS2 hRo2
                (fun _ => by simp only [KernelObject.slotCap]) (fun _ e => by cases e)
                fun p hp => ⟨inst.root, _, hRo2, ownsPage_withoutSubtree hp⟩
              have hI3 := storeObject_preserves_objects_invExt _ _ _ _ hI2 hS2
              exact h1.trans (h2.trans (h3.trans (writeSlotEntry hI3 h)))
        · exact zeroedTableUninstalled hInv hTo h

end SeLe4n.Model.SystemState.PageStep
