-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Capability.Invariant.Preservation.ZombieTermination
import SeLe4n.Kernel.IPC.Invariant.DeleteReachability
import SeLe4n.Kernel.IPC.Invariant.FinalisedThreadsKept

/-!
# The delete loop's restarts end

WS-SX SX53.3 part 2.  A delete or a revocation the loop stops at a preemption
point (`deleteLoopK`, seL4's `preemptionPoint`) answers `.restarts`, its writes
committed, and its caller runs it again.  This module proves that the restarts
end, as l4v proves for `rec_del`: every stopped run leaves a state strictly lower
than the one it started from in a well-founded order (`deleteMeasureLt`), so no
thread can livelock in its own delete.

* The measure is lexicographic: first the slots holding a capability
  (`occupiedSlots`), then the threads not yet finalised (`unfinalisedThreads`),
  then the capabilities that name an object other than the one they stand in
  (`foreignSlots`).
* Every unit lowers it (`deleteUnit_lower`).  A slot's delete empties one occupied
  slot and fills none (`SlotsShrink`).  A thread's finalisation writes no slot and
  finalises the thread, keeping every finalised thread finalised
  (`finaliseThread_keepsFinalised`).  An exchange occupies as many slots and
  changes no thread, and puts the inner object's last capability in that object
  (`exchangeSlots_lower`).
* So a stopped run, which has run at least one unit, leaves a lower state
  (`deleteLoop_stops_lower`, `zombieDeleteRun_stops_lower`,
  `cspaceRevokePerformAt_stops_lower`), and the order is well-founded
  (`deleteMeasureLt_wellFounded`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================
-- §1  The store's keys, each once
-- ============================================================================

/-- How many slots the object at `x` has: a CNode's slot count, a thread's four. -/
noncomputable def objectSlotCount (st : SystemState) (x : SeLe4n.ObjId) : Nat :=
  match st.getObject? x with
  | some (.cnode cn) => cn.slotCount
  | some (.tcb _) => 4
  | _ => 0

/-- **Every slot holding a capability lies below the object's slot count**
(`objectSlotCount`): a CNode's cells, a thread's four slots. -/
theorem objectSlotCount_bound (st : SystemState) (x : SeLe4n.ObjId) :
    ∀ i : SeLe4n.Slot, st.slotCapAt ⟨x, i⟩ ≠ none → i.toNat < objectSlotCount st x := by
  intro i hi
  unfold SystemState.slotCapAt at hi
  unfold objectSlotCount
  cases hO : st.getObject? x with
  | none => rw [hO] at hi; exact absurd rfl hi
  | some o =>
    rw [hO] at hi
    cases o with
    | cnode cn =>
      dsimp only
      have := (cnode_slotCap_ne_none_iff cn i.val_lt).1
        (by rw [show SeLe4n.Slot.ofNat i.val = i from SeLe4n.Slot.ofNat_val i]; exact hi)
      exact Nat.lt_of_lt_of_eq (SlotOccupancy.occupied_lt this) cn.cells_size
    | tcb t =>
      dsimp only
      simp only [KernelObject.slotCap, TCB.spaceSlotCap] at hi
      by_cases h2 : i.toNat < 4
      · exact h2
      · rw [dif_neg h2] at hi; exact absurd rfl hi
    | _ => exact absurd rfl hi

/-- **The store's keys**, one per stored object. -/
noncomputable def objectKeys (st : SystemState) : List SeLe4n.ObjId := st.objects.keys

/-- Every object in the store is under a key. -/
theorem mem_objectKeys {st : SystemState} {x : SeLe4n.ObjId} {o : KernelObject}
    (h : st.getObject? x = some o) : x ∈ objectKeys st :=
  ObjectStore.mem_keys h

/-- **The store's keys are each listed once.** -/
theorem objectKeys_nodup {st : SystemState} (hInv : st.objects.invExt) :
    (objectKeys st).Nodup :=
  ObjectStore.keys_nodup hInv

-- ============================================================================
-- §2  The measure
-- ============================================================================

/-- **The slots holding a capability**, each once: every slot of every object
in the store below its slot count (`objectSlotCount`) that holds one. -/
noncomputable def occupiedSlots (st : SystemState) : List SlotRef :=
  (objectKeys st).flatMap fun x =>
    ((List.range (objectSlotCount st x)).filter fun k =>
      (st.slotCapAt ⟨x, SeLe4n.Slot.ofNat k⟩).isSome).map
        fun k => (⟨x, SeLe4n.Slot.ofNat k⟩ : SlotRef)

/-- A slot is listed exactly when it holds a capability. -/
theorem mem_occupiedSlots {st : SystemState} {r : SlotRef} :
    r ∈ occupiedSlots st ↔ st.slotCapAt r ≠ none := by
  unfold occupiedSlots
  constructor
  · intro h
    obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 h
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    have := (List.mem_filter.1 hk).2
    simpa [Option.isSome_iff_ne_none] using this
  · intro h
    obtain ⟨x, i⟩ := r
    have hB := objectSlotCount_bound st x i h
    have hO : ∃ o, st.getObject? x = some o := by
      unfold SystemState.slotCapAt at h
      cases hO : st.getObject? x with
      | none => rw [hO] at h; exact absurd rfl h
      | some o => exact ⟨o, rfl⟩
    obtain ⟨o, hO⟩ := hO
    refine List.mem_flatMap.2 ⟨x, mem_objectKeys hO, List.mem_map.2 ⟨i.toNat, ?_,
      by rw [SeLe4n.Slot.ofNat_toNat]⟩⟩
    refine List.mem_filter.2 ⟨List.mem_range.2 hB, ?_⟩
    simpa [Option.isSome_iff_ne_none, SeLe4n.Slot.ofNat_toNat] using h

/-- Each slot holding a capability is listed once. -/
theorem occupiedSlots_nodup {st : SystemState} (hInv : st.objects.invExt) :
    (occupiedSlots st).Nodup := by
  unfold occupiedSlots
  refine List.pairwise_flatMap.2 ⟨fun x _ => ?_, ?_⟩
  · have hW : objectSlotCount st x ≤ 2 ^ 64 := by
      unfold objectSlotCount
      split
      · next cn _ => exact cn.slots_le_word
      · decide
      · exact Nat.zero_le _
    refine List.Pairwise.map _ (R := fun a b => a ≠ b ∧ a < 2 ^ 64 ∧ b < 2 ^ 64)
      (fun a b h e => h.1 ?_) ?_
    · have := congrArg (fun r : SlotRef => r.slot.toNat) e
      simpa [SeLe4n.Slot.toNat_ofNat h.2.1, SeLe4n.Slot.toNat_ofNat h.2.2] using this
    · refine ((List.nodup_range).filter _).imp_of_mem fun ha hb hab => ⟨hab, ?_, ?_⟩
      · have := List.mem_range.1 (List.mem_filter.1 ha).1; omega
      · have := List.mem_range.1 (List.mem_filter.1 hb).1; omega
  · refine (objectKeys_nodup hInv).imp fun {a b} hab r hr r' hr' e => hab ?_
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨k', -, rfl⟩ := List.mem_map.1 hr'
    exact congrArg SlotRef.cnode e

/-- **The threads not yet finalised**: every thread in the store whose record is
not quiescent or which a core still holds (`zombieThreadFinalised`). -/
noncomputable def unfinalisedThreads (st : SystemState) : List SeLe4n.ObjId :=
  (objectKeys st).filter fun y =>
    match st.getObject? y with
    | some (.tcb t) => !zombieThreadFinalised st t
    | _ => false

/-- A key is listed exactly when a thread not yet finalised stands there. -/
theorem mem_unfinalisedThreads {st : SystemState} {y : SeLe4n.ObjId} :
    y ∈ unfinalisedThreads st ↔
      ∃ t, st.getObject? y = some (.tcb t) ∧ zombieThreadFinalised st t = false := by
  unfold unfinalisedThreads
  rw [List.mem_filter]
  constructor
  · rintro ⟨-, h⟩
    split at h
    · next t hO => exact ⟨t, hO, by simpa using h⟩
    · cases h
  · rintro ⟨t, hO, hF⟩
    refine ⟨mem_objectKeys hO, ?_⟩
    rw [hO]; simpa using hF

/-- Each thread not yet finalised is listed once. -/
theorem unfinalisedThreads_nodup {st : SystemState} (hInv : st.objects.invExt) :
    (unfinalisedThreads st).Nodup :=
  (objectKeys_nodup hInv).filter _

/-- **The slots holding a capability that does not name the object they stand
in**: what an exchange has one fewer of. -/
noncomputable def foreignSlots (st : SystemState) : List SlotRef :=
  open Classical in (occupiedSlots st).filter fun r =>
    decide (¬ SystemState.namesAt st.slotCapAt r r.cnode)

theorem mem_foreignSlots {st : SystemState} {r : SlotRef} :
    r ∈ foreignSlots st ↔
      st.slotCapAt r ≠ none ∧ ¬ SystemState.namesAt st.slotCapAt r r.cnode := by
  unfold foreignSlots
  rw [List.mem_filter, mem_occupiedSlots]
  exact and_congr_right fun _ => @decide_eq_true_iff _ (_)

theorem foreignSlots_nodup {st : SystemState} (hInv : st.objects.invExt) :
    (foreignSlots st).Nodup :=
  (occupiedSlots_nodup hInv).filter _

/-- WS-SX SX53.3 part 2: **the delete loop's measure falls from `a` to `b`**:
fewer slots hold a capability; or as many and fewer threads are not yet
finalised; or as many of both and fewer capabilities name an object other than
the one they stand in. -/
def deleteMeasureLt (a b : SystemState) : Prop :=
  (occupiedSlots b).length < (occupiedSlots a).length ∨
    ((occupiedSlots b).length = (occupiedSlots a).length ∧
      ((unfinalisedThreads b).length < (unfinalisedThreads a).length ∨
        ((unfinalisedThreads b).length = (unfinalisedThreads a).length ∧
          (foreignSlots b).length < (foreignSlots a).length)))

theorem deleteMeasureLt.trans {a b c : SystemState} (h₁ : deleteMeasureLt a b)
    (h₂ : deleteMeasureLt b c) : deleteMeasureLt a c := by
  unfold deleteMeasureLt at *; omega

/-- WS-SX SX53.3 part 2: **the delete loop's restarts end**: the order its
stopped runs descend in is well-founded, so a chain of restarts, each from the
state the last committed, is finite. -/
theorem deleteMeasureLt_wellFounded :
    WellFounded (fun b a : SystemState => deleteMeasureLt a b) := by
  have h := InvImage.wf (fun s : SystemState => ((occupiedSlots s).length,
    (unfinalisedThreads s).length, (foreignSlots s).length))
    (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf
  refine Subrelation.wf (fun {b a} hab => ?_) h
  show Prod.Lex _ (Prod.Lex _ _) _ _
  rw [Prod.lex_def, Prod.lex_def]
  exact hab

-- ============================================================================
-- §3  What each unit does to the measure
-- ============================================================================

/-- WS-SX SX53.3 part 2: **what every unit of the delete loop keeps**: the
capability invariants, and the reachable state with the bundle the delete
carries. -/
def deleteProgressCarrier (st : SystemState) : Prop :=
  capabilityInvariantBundle st ∧ reachableDeleteBundle st

theorem deleteProgressCarrier.invExt {st : SystemState} (h : deleteProgressCarrier st) :
    st.objects.invExt := h.2.2.1.2.1

/-- **Emptying an occupied slot and filling none lowers the slot count.** -/
theorem occupiedSlots_length_lt {st st' : SystemState} (hInv' : st'.objects.invExt)
    (hS : SlotsShrink st st') {r : SlotRef} (hr : st.slotCapAt r ≠ none)
    (hr' : st'.slotCapAt r = none) :
    (occupiedSlots st').length < (occupiedSlots st).length := by
  have hm := mem_occupiedSlots.2 hr
  have hle := nodup_length_le (occupiedSlots_nodup hInv') (k := (occupiedSlots st).erase r)
    fun a ha => by
      have ha' := mem_occupiedSlots.1 ha
      have hne : a ≠ r := fun e => ha' (e ▸ hr')
      exact (List.mem_erase_of_ne hne).2 (mem_occupiedSlots.2 (hS.occupied ha'))
  rw [List.length_erase_of_mem hm] at hle
  have := List.length_pos_of_mem hm
  omega

/-- **The same slots hold capabilities, so the slot count is the same.** -/
theorem occupiedSlots_length_eq {st st' : SystemState} (hInv : st.objects.invExt)
    (hInv' : st'.objects.invExt) (h : ∀ r, st'.slotCapAt r = st.slotCapAt r) :
    (occupiedSlots st').length = (occupiedSlots st).length := by
  have h1 := nodup_length_le (occupiedSlots_nodup hInv') (k := occupiedSlots st) fun a ha =>
    mem_occupiedSlots.2 (by rw [← h a]; exact mem_occupiedSlots.1 ha)
  have h2 := nodup_length_le (occupiedSlots_nodup hInv) (k := occupiedSlots st') fun a ha =>
    mem_occupiedSlots.2 (by rw [h a]; exact mem_occupiedSlots.1 ha)
  omega

/-- **Finalising a thread and unfinalising none lowers the thread count.** -/
theorem unfinalisedThreads_length_lt {st st' : SystemState} (hInv' : st'.objects.invExt)
    (hSub : ∀ y ∈ unfinalisedThreads st', y ∈ unfinalisedThreads st) {x : SeLe4n.ObjId}
    (hx : x ∈ unfinalisedThreads st) (hx' : x ∉ unfinalisedThreads st') :
    (unfinalisedThreads st').length < (unfinalisedThreads st).length := by
  have hle := nodup_length_le (unfinalisedThreads_nodup hInv')
    (k := (unfinalisedThreads st).erase x) fun a ha => by
      have hne : a ≠ x := fun e => hx' (e ▸ ha)
      exact (List.mem_erase_of_ne hne).2 (hSub a ha)
  rw [List.length_erase_of_mem hx] at hle
  have := List.length_pos_of_mem hx
  omega

/-- **A finalising delete of an occupied slot leaves fewer occupied** and keeps
what every unit keeps: it empties its slot and fills none. -/
theorem cspaceDeleteSlotFinalising_lower {ec : Concurrency.CoreId} {c : CSpaceAddr}
    {st st' : SystemState} (hQ : deleteProgressCarrier st)
    (hD : cspaceDeleteSlotFinalising ec c st = .ok ((), st'))
    (hO : st.slotCapAt ⟨c.cnode, c.slot⟩ ≠ none) :
    deleteProgressCarrier st' ∧ (occupiedSlots st').length < (occupiedSlots st).length := by
  obtain ⟨hB', h0, -⟩ := cspaceDeleteSlotFinalising_slots ec c hQ.1 hD
  have hR' := cspaceDeleteSlotFinalising_preserves_reachableDeleteBundle ec c st st' hQ.2 hD
  exact ⟨⟨hB', hR'⟩, occupiedSlots_length_lt hR'.2.1.2.1
    (cspaceDeleteSlotFinalising_shrink ec c hQ.1 hD) hO h0⟩

/-- **One slot's delete in the loop, of an occupied slot, leaves fewer occupied.** -/
theorem zombieDeleteSlot_lower (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) {st : SystemState} (hQ : deleteProgressCarrier st)
    (hO : st.slotCapAt ⟨cnode, slot⟩ ≠ none) :
    deleteProgressCarrier (zombieDeleteSlot ec cnode slot st) ∧
      (occupiedSlots (zombieDeleteSlot ec cnode slot st)).length < (occupiedSlots st).length := by
  have hA := cspaceDeleteFinalisingAdmitted_of_occupied (addr := ⟨cnode, slot⟩) hO
  unfold zombieDeleteSlot
  rw [if_pos hA]
  exact cspaceDeleteSlotFinalising_lower hQ (cspaceDeleteSlotFinalising_of_slotHolder hA) hO

/-- **A revoked child's plain delete, of an occupied slot, lowers the measure.** -/
theorem cspaceDeletePerformAt_lower (ec : Concurrency.CoreId) {cnode : SeLe4n.ObjId}
    {slot : SeLe4n.Slot} {st : SystemState} (hQ : deleteProgressCarrier st)
    (hA : cspaceDeleteAdmitted ⟨cnode, slot⟩ st = true) (hO : st.slotCapAt ⟨cnode, slot⟩ ≠ none) :
    deleteProgressCarrier (cspaceDeletePerformAt cnode slot st) ∧
      deleteMeasureLt st (cspaceDeletePerformAt cnode slot st) :=
  cspaceDeleteSlotFinalising_lower hQ (cspaceDeleteSlotFinalising_of_admitted (ec := ec) hA) hO |>.imp id .inl

/-- **The finalisation of a thread's slot target is the thread's**, or nothing
when the thread's table back-links are not clear. -/
theorem finaliseFinalObject_of_tcb {st : SystemState} {x : SeLe4n.ObjId} {t : TCB}
    (hO : st.getObject? x = some (.tcb t)) :
    finaliseFinalObject x.word st = finaliseThread x st ∨
      finaliseFinalObject x.word st = st := by
  have hTy : st.getObjectType? x = some .tcb := by
    unfold SystemState.getObjectType?
    unfold SystemState.getObject? at hO
    rw [hO]; rfl
  unfold finaliseFinalObject
  simp only [hTy]
  split
  · exact .inr rfl
  · split
    · exact .inl rfl
    · exact .inr rfl

/-- **A finalisation keeps every finalised thread finalised**: a thread not
finalised after it was a thread not finalised before (the finalisation keeps
each object's kind, `finaliseWriteAny`, keeps every quiescent thread quiescent
and lets no core take a new hold, `finaliseThread_keepsFinalised`). -/
theorem unfinalisedThreads_of_kept {st st1 : SystemState} (hW : finaliseWriteAny st st1)
    (hKept : quiescentThreadsKept st st1 ∧ threadHoldsShrink st st1) :
    ∀ y ∈ unfinalisedThreads st1, y ∈ unfinalisedThreads st := by
  intro y hy
  obtain ⟨t', hO', hF'⟩ := mem_unfinalisedThreads.1 hy
  have hPre : ∃ t0, st.getObject? y = some (.tcb t0) := by
    unfold SystemState.getObject? at hO' ⊢
    rcases hW y with e | ⟨pre, post, hp, hq, hty, -, -⟩
    · exact ⟨t', e ▸ hO'⟩
    · rw [hO'] at hq; cases hq
      cases pre <;> simp [KernelObject.objectType] at hty
      exact ⟨_, hp⟩
  obtain ⟨t0, hO0⟩ := hPre
  refine mem_unfinalisedThreads.2 ⟨t0, hO0, ?_⟩
  cases hF0 : zombieThreadFinalised st t0
  · rfl
  · exfalso
    unfold zombieThreadFinalised at hF0 hF'
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hF0
    have hG0 : st.getTcb? (SeLe4n.ThreadId.ofObjId y) = some t0 :=
      (SystemState.getTcb?_eq_some_iff _ _ _).2 hO0
    obtain ⟨t'', hG'', htid, hq''⟩ := hKept.1 _ t0 hG0 hF0.1
    have e : t'' = t' := by
      have := (SystemState.getTcb?_eq_some_iff _ _ _).1 hG''
      unfold SystemState.getObject? at hO'
      have e2 : st1.objects[y]? = some (.tcb t'') := this
      rw [e2] at hO'; cases hO'; rfl
    subst e
    have hH : threadHeldOnSomeCore st1 t''.tid = false := by
      cases hh : threadHeldOnSomeCore st1 t''.tid
      · rfl
      · have := hKept.2 _ hh; rw [htid, hF0.2] at this; cases this
    simp [hq'', hH] at hF'

/-- **A thread's finalisation keeps what every unit keeps and writes no slot**;
when the slot's class is `holder` after it, the thread the slot names is
finalised, so the measure has fallen. -/
theorem finaliseFinalObject_lower {st : SystemState} {cnode : SeLe4n.ObjId} {slot : SeLe4n.Slot}
    (hQ : deleteProgressCarrier st) (h1 : zombieSlotClass st cnode slot = .thread) :
    deleteProgressCarrier (finaliseFinalObject (slotRetireTarget st cnode slot) st) ∧
      (∀ r, (finaliseFinalObject (slotRetireTarget st cnode slot) st).slotCapAt r =
        st.slotCapAt r) ∧
      (zombieSlotClass (finaliseFinalObject (slotRetireTarget st cnode slot) st) cnode slot =
          .holder →
        deleteMeasureLt st (finaliseFinalObject (slotRetireTarget st cnode slot) st)) := by
  obtain ⟨x, t, hT, hO, hF⟩ := zombieSlotClass_thread h1
  obtain ⟨x0, -, hT0, hn0, -⟩ := zombieSlotClass_ne_leaf hQ.1 (by rw [h1]; decide)
  have hx0 : x0 = x := by
    have : x0.word = x.word := hT0.symm.trans hT
    cases x0; cases x; exact congrArg _ this
  subst hx0
  obtain ⟨hB1, hE1⟩ := finaliseFinalObject_slots (slotRetireTarget st cnode slot) hQ.1
  have hR1 := finaliseFinalObject_preserves_reachableDeleteBundle
    (slotRetireTarget st cnode slot) st hQ.2
  have hW := (finaliseFinalObject_frame (slotRetireTarget st cnode slot) st hQ.invExt).write
  rw [hT] at hB1 hE1 hR1 hW ⊢
  have hKept : quiescentThreadsKept st (finaliseFinalObject x0.word st) ∧
      threadHoldsShrink st (finaliseFinalObject x0.word st) := by
    rcases finaliseFinalObject_of_tcb hO with e | e <;> rw [e]
    · exact finaliseThread_keepsFinalised x0 st hQ.2.1 hQ.2.2.1.2.2 hQ.2.2.2
    · exact ⟨.refl st, .refl st⟩
  generalize finaliseFinalObject x0.word st = st1 at hB1 hE1 hR1 hW hKept ⊢
  have hInv1 : st1.objects.invExt := hR1.2.1.2.1
  have hSub := unfinalisedThreads_of_kept hW hKept
  have hL1 := occupiedSlots_length_eq hQ.invExt hInv1 hE1
  refine ⟨⟨hB1, hR1⟩, hE1, fun h2 => .inr ⟨hL1, .inl ?_⟩⟩
  refine unfinalisedThreads_length_lt hInv1 hSub (mem_unfinalisedThreads.2 ⟨t, hO, hF⟩) ?_
  intro hx
  obtain ⟨t1, hO1, hF1⟩ := mem_unfinalisedThreads.1 hx
  obtain ⟨x', -, hT', hn', -⟩ := zombieSlotClass_ne_leaf hB1 (by rw [h2]; decide)
  have hxx : x' = x0 := namesAt_unique ((SystemState.namesAt_of_eq (hE1 _)).1 hn') hn0
  subst hxx
  rw [zombieSlotClass_holder_finalised h2 hT' hO1] at hF1
  cases hF1

/-- **The unit at a thread lowers the measure**: the thread is finalised, or, were
it not, its slot is emptied. -/
theorem zombieFinaliseSlot_lower (ec : Concurrency.CoreId) {st : SystemState}
    {cnode : SeLe4n.ObjId} {slot : SeLe4n.Slot} (hQ : deleteProgressCarrier st)
    (h1 : zombieSlotClass st cnode slot = .thread) :
    deleteProgressCarrier (zombieFinaliseSlot ec cnode slot st) ∧
      deleteMeasureLt st (zombieFinaliseSlot ec cnode slot st) := by
  obtain ⟨hQ1, hE1, hL⟩ := finaliseFinalObject_lower hQ h1
  unfold zombieFinaliseSlot
  dsimp only
  split
  · next h2 => exact ⟨hQ1, hL h2⟩
  · have hO : (finaliseFinalObject (slotRetireTarget st cnode slot) st).slotCapAt
        ⟨cnode, slot⟩ ≠ none := by
      rw [hE1]; exact slotCapAt_ne_none_of_class hQ.1 (by rw [h1]; decide)
    obtain ⟨hQ2, hS⟩ := zombieDeleteSlot_lower ec cnode slot hQ1 hO
    refine ⟨hQ2, .inl ?_⟩
    rw [← occupiedSlots_length_eq hQ.invExt hQ1.invExt hE1]
    exact hS

/-- **An exchange keeps every thread's finalisation**: no thread's links and no
core's hold are written. -/
theorem exchangeSlots_unfinalisedThreads {st : SystemState} (hInv : st.objects.invExt)
    (a b : SlotRef) :
    ∀ y ∈ unfinalisedThreads (st.exchangeSlots a b), y ∈ unfinalisedThreads st := by
  have hK : ∀ t' t : TCB, t'.tid = t.tid → threadLinksQuiescent t' = threadLinksQuiescent t →
      ∀ s : SystemState, s.scheduler = st.scheduler → s.machine = st.machine →
        zombieThreadFinalised s t' = zombieThreadFinalised st t := by
    intro t' t e1 e2 s e3 e4
    unfold zombieThreadFinalised threadHeldOnSomeCore threadCurrentOnSomeCore
    rw [e1, e2, e3, e4]
  have hQ := SystemState.exchangeSlots_closed
    (fun s => s.scheduler = st.scheduler ∧ s.machine = st.machine ∧
      ∀ (y : SeLe4n.ObjId) (t' : TCB), s.objects[y]? = some (.tcb t') →
        ∃ t, st.objects[y]? = some (.tcb t) ∧ t'.tid = t.tid ∧
          threadLinksQuiescent t' = threadLinksQuiescent t)
    (by
      intro s s' r o cap hI hs hO hH _ hS
      refine ⟨(storeObject_scheduler_eq s s' _ _ hS).trans hs.1,
        (storeObject_machine_eq s s' _ _ hS).trans hs.2.1, fun y t' hy => ?_⟩
      by_cases hc : y = r.cnode
      · subst hc
        rw [storeObject_objects_eq s s' _ _ hI hS] at hy
        cases o with
        | tcb t =>
          obtain ⟨t0, h0, e1, e2⟩ := hs.2.2 _ t hO
          cases hy
          exact ⟨t0, h0, e1, e2⟩
        | _ => simp [KernelObject.holdsSlots, KernelObject.insertSlotCap] at hH hy
      · rw [storeObject_objects_ne s s' _ y _ hc hI hS] at hy
        exact hs.2.2 y t' hy)
    (fun _ _ h => h)
    (by
      intro s s' hI hs hR
      have hF := hR.fields
      refine ⟨(by rw [hF]; exact hs.1), (by rw [hF]; exact hs.2.1), fun y t' hy => ?_⟩
      obtain ⟨t, ht, e1, e2⟩ : ∃ t, s.objects[y]? = some (.tcb t) ∧ t'.tid = t.tid ∧
          threadLinksQuiescent t' = threadLinksQuiescent t := by
        have e := (hR.agree hI y).map_withoutLinks
        rw [hy] at e
        cases hO : s.objects[y]? with
        | none => rw [hO] at e; cases e
        | some o =>
          rw [hO] at e
          simp only [Option.map_some, Option.some.injEq] at e
          cases o with
          | tcb t =>
            simp only [KernelObject.withoutLinks, KernelObject.tcb.injEq] at e
            exact ⟨t, rfl, (congrArg TCB.tid e :), (congrArg threadLinksQuiescent e :)⟩
          | _ => cases e
      obtain ⟨t0, h0, e3, e4⟩ := hs.2.2 y t ht
      exact ⟨t0, h0, e1.trans e3, e2.trans e4⟩)
    hInv a b ⟨rfl, rfl, fun _ t h => ⟨t, h, rfl, rfl⟩⟩
  intro y hy
  obtain ⟨t', hO', hF'⟩ := mem_unfinalisedThreads.1 hy
  obtain ⟨t, hO, e1, e2⟩ := hQ.2.2 y t' hO'
  exact mem_unfinalisedThreads.2 ⟨t, hO, by rw [← hK t' t e1 e2 _ hQ.1 hQ.2.1]; exact hF'⟩

/-- **An exchange lowers the measure** when the first slot names the second's
holder, stands elsewhere, and is the only slot naming it: the same number of
slots are occupied and no thread stops being finalised, and the holder's own
capability is now in the holder. -/
theorem exchangeSlots_lower {st : SystemState} (hQ : deleteProgressCarrier st) {a b : SlotRef}
    (hab : b ≠ a) (hn : SystemState.namesAt st.slotCapAt a b.cnode) (hf : st.capFinalSpec a)
    (hne : a.cnode ≠ b.cnode) (hb : st.slotCapAt b ≠ none) :
    deleteProgressCarrier (st.exchangeSlots a b) ∧
      deleteMeasureLt st (st.exchangeSlots a b) := by
  have ha : st.slotCapAt a ≠ none := by
    obtain ⟨c, hc, -⟩ := hn; rw [hc]; exact Option.some_ne_none c
  have hR1 := exchangeSlots_preserves_reachableDeleteBundle hQ.2 a b
  have hInv1 : (st.exchangeSlots a b).objects.invExt := hR1.2.1.2.1
  refine ⟨⟨exchangeSlots_preserves_capabilityInvariantBundle hQ.1 a b, hR1⟩, ?_⟩
  have hS := exchangeSlots_slotCapAt_shape hQ.invExt ha hb
  have hOcc : ∀ r, (st.exchangeSlots a b).slotCapAt r ≠ none ↔
      st.slotCapAt (CapDerivationTree.swapSlot a b r) ≠ none := fun r => (hS r).isSome
  have hNm : ∀ r x, SystemState.namesAt (st.exchangeSlots a b).slotCapAt r x ↔
      SystemState.namesAt st.slotCapAt (CapDerivationTree.swapSlot a b r) x := fun r x =>
    namesAt_of_sameShape (hS r)
  have hU := nodup_length_le (unfinalisedThreads_nodup hInv1) (k := unfinalisedThreads st)
    (exchangeSlots_unfinalisedThreads hQ.invExt a b)
  generalize st.exchangeSlots a b = st1 at hInv1 hOcc hNm hU ⊢
  have hSw := CapDerivationTree.swapSlot_swapSlot a b
  have hMem : ∀ r, r ∈ occupiedSlots st1 ↔
      r ∈ (occupiedSlots st).map (CapDerivationTree.swapSlot a b) := fun r => by
    rw [CapDerivationTree.mem_map_swapSlot, mem_occupiedSlots, mem_occupiedSlots, hOcc]
  have hL1 := nodup_length_le (occupiedSlots_nodup hInv1) fun r h => (hMem r).1 h
  have hL2 := nodup_length_le (CapDerivationTree.nodup_map_swapSlot (occupiedSlots_nodup hQ.invExt))
    fun r h => (hMem r).2 h
  rw [List.length_map] at hL1 hL2
  have hAf : a ∈ foreignSlots st := mem_foreignSlots.2 ⟨ha, fun h => hne (namesAt_unique h hn)⟩
  have hF := nodup_length_le (foreignSlots_nodup hInv1)
    (k := ((foreignSlots st).erase a).map (CapDerivationTree.swapSlot a b)) fun r hr => by
      obtain ⟨h1, h2⟩ := mem_foreignSlots.1 hr
      rw [hOcc] at h1
      rw [hNm] at h2
      rw [CapDerivationTree.mem_map_swapSlot]
      by_cases hrb : r = b
      · subst hrb
        rw [CapDerivationTree.swapSlot_right] at h2
        exact absurd hn h2
      by_cases hra : r = a
      · subst hra
        rw [CapDerivationTree.swapSlot_left]
        exact (List.mem_erase_of_ne hab).2 (mem_foreignSlots.2 ⟨hb, hf _ hn _ hab⟩)
      · rw [CapDerivationTree.swapSlot_of_ne hra hrb] at h1 h2 ⊢
        exact (List.mem_erase_of_ne hra).2 (mem_foreignSlots.2 ⟨h1, h2⟩)
  rw [List.length_map, List.length_erase_of_mem hAf] at hF
  have := List.length_pos_of_mem hAf
  unfold deleteMeasureLt
  omega

/-- **A unit from a slot down lowers the measure.**  Below the top the unit came
down through a slot naming this one's object (`hP`), so the slot's own capability,
its object's last, names another object, as an exchange needs. -/
theorem deleteUnitAt_lower (ec : Concurrency.CoreId) (depth : UInt64) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) {st : SystemState} (hQ : deleteProgressCarrier st)
    (hO : st.slotCapAt ⟨cnode, slot⟩ ≠ none)
    (hP : depth = 0 → ∃ p, p ≠ ⟨cnode, slot⟩ ∧ SystemState.namesAt st.slotCapAt p cnode) :
    deleteProgressCarrier (deleteUnitAt ec depth cnode slot (zombieSlotClass st cnode slot) st) ∧
      deleteMeasureLt st (deleteUnitAt ec depth cnode slot (zombieSlotClass st cnode slot) st) := by
  generalize hc : zombieSlotClass st cnode slot = cls
  fun_induction deleteUnitAt ec depth cnode slot cls st
  case case1 => exact (zombieDeleteSlot_lower ec _ _ hQ hO).imp id .inl
  case case2 => exact zombieFinaliseSlot_lower ec hQ hc
  all_goals
    obtain ⟨y, o, hT, hn, hf, -, hs, hne⟩ := zombieSlotClass_ne_leaf hQ.1 (by rw [hc]; decide)
    rw [← show (⟨slotRetireTarget _ _ _⟩ : SeLe4n.ObjId) = y from congrArg SeLe4n.ObjId.mk hT]
      at hn hs hne
  case case3 => exact (zombieDeleteSlot_lower ec _ _ hQ hs).imp id .inl
  case case4 =>
    obtain ⟨p, hpne, hpn⟩ := hP rfl
    refine exchangeSlots_lower hQ hne hn hf (fun e => ?_) hs
    dsimp only at e
    rw [e] at hpn
    exact hf _ hn p hpne hpn
  case case5 ih =>
    exact ih hs (fun _ => ⟨_, hne.symm, hn⟩) rfl

/-- **One unit of the delete loop, on an occupied goal slot, lowers the measure**
and keeps what every unit keeps. -/
theorem deleteUnit_lower (ec : Concurrency.CoreId) (zc : SeLe4n.ObjId) (zs : SeLe4n.Slot)
    {st : SystemState} (hQ : deleteProgressCarrier st) (hO : st.slotCapAt ⟨zc, zs⟩ ≠ none) :
    deleteProgressCarrier (deleteUnit ec zc zs st) ∧ deleteMeasureLt st (deleteUnit ec zc zs st) := by
  unfold deleteUnit
  split
  · next hA => exact cspaceDeletePerformAt_lower ec hQ hA hO
  · exact deleteUnitAt_lower ec 8 zc zs hQ hO (fun h => absurd h (by decide))

-- ============================================================================
-- §4  Every stopped run of the loop lowers the measure
-- ============================================================================

/-- WS-SX SX53.3 part 2: **every run of the delete loop that stops leaves a
state below the one it started from** (`s0`), on a state every unit's carrier
holds in: the loop stops only after a unit, and every unit lowers the measure
(`deleteUnit_lower`). -/
theorem deleteLoopK_progress (ec : Concurrency.CoreId) (src : SeLe4n.ObjId)
    (srcSlot : SeLe4n.Slot) (revoking : Bool) (s0 : SystemState) (units : UInt64)
    (st : SystemState) (hQ : deleteProgressCarrier st)
    (hS : st = s0 ∧ units = 0 ∨ deleteMeasureLt s0 st) :
    deleteLoopK (fun _ => True) (fun s => deleteMeasureLt s0 s) (fun _ => True) ec src srcSlot
      revoking units st := by
  fun_induction deleteLoopK (fun _ : SystemState => True) (fun s => deleteMeasureLt s0 s)
    (fun _ => True) ec src srcSlot revoking units st
  case case1 => trivial
  case case2 => trivial
  case case3 => trivial
  case case4 h => exact hS.resolve_left fun e => h.1 e.2
  case case5 h1 h2 h3 ih =>
    obtain ⟨hQ1, hL⟩ := deleteUnit_lower ec _ _ hQ
      (fun e => h2 (Option.isNone_iff_eq_none.2 e))
    refine ih hQ1 (.inr ?_)
    rcases hS with ⟨rfl, -⟩ | h
    · exact hL
    · exact h.trans hL

/-- WS-SX SX53.3 part 2: **a run of the delete loop that stops leaves a lower
state**, with no unit counted yet, on a state every unit's carrier holds in. -/
theorem deleteLoop_stops_lower (ec : Concurrency.CoreId) (src : SeLe4n.ObjId)
    (srcSlot : SeLe4n.Slot) (revoking : Bool) {st : SystemState} (hQ : deleteProgressCarrier st)
    (hS : deleteLoopStops ec src srcSlot revoking 0 st = true) :
    deleteMeasureLt st (deleteLoop ec src srcSlot revoking 0 st) := by
  have hK := deleteLoopK_progress ec src srcSlot revoking st 0 st hQ (.inl ⟨rfl, rfl⟩)
  rw [deleteLoopK_eq, if_pos hS] at hK
  exact hK

/-- WS-SX SX53.3 part 2: **a zombie delete that stops leaves a lower state**, on
a state every unit's carrier holds in. -/
theorem zombieDeleteRun_stops_lower (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) {st : SystemState} (hQ : deleteProgressCarrier st)
    (hS : zombieDeleteStops ec cnode slot st = true) :
    deleteMeasureLt st (zombieDeleteRun ec cnode slot st) := by
  unfold zombieDeleteStops zombieDeleteRunK at hS
  unfold zombieDeleteRun
  split at hS
  · cases hS
  next hA =>
  rw [if_neg hA]
  split at hS
  · cases hS
  next hL =>
  rw [if_neg hL]
  exact deleteLoop_stops_lower ec cnode slot false hQ hS

/-- WS-SX SX53.3 part 2: **a revocation that stops leaves a lower state**, on a
state every unit's carrier holds in. -/
theorem cspaceRevokePerformAt_stops_lower (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) {st : SystemState} (hQ : deleteProgressCarrier st)
    (hS : deleteLoopStops ec cnode slot true 0 st = true) :
    deleteMeasureLt st (cspaceRevokePerformAt ec cnode slot st) :=
  deleteLoop_stops_lower ec cnode slot true hQ hS

/-- WS-SX SX53.3 part 2: **a zombie delete's arm answers `preempted` only with
a lower state**: the state it commits for the restart is below the one it was
handed, so the restarts of a delete end (`deleteMeasureLt_wellFounded`). -/
theorem zombieDeleteRunR_preempted_lower (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) {st s' : SystemState} (hQ : deleteProgressCarrier st)
    (h : zombieDeleteRunR ec cnode slot st = .error (.preempted, s')) :
    deleteMeasureLt st s' := by
  unfold zombieDeleteRunR at h
  rw [zombieDeleteRunK_eq] at h
  split at h
  · next hS =>
    simp only [deleteRunPreempted, Except.error.injEq, Prod.mk.injEq, true_and] at h
    exact h ▸ zombieDeleteRun_stops_lower ec cnode slot hQ hS
  · split at h
    · simp [deleteRunStuck] at h
    · simp [deleteRunDone] at h

/-- WS-SX SX53.3 part 2: **a revocation's arm answers `preempted` only with a
lower state**, so the restarts of a revocation end. -/
theorem cspaceRevokeRunR_preempted_lower (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) {st s' : SystemState} (hQ : deleteProgressCarrier st)
    (h : cspaceRevokeRunR ec cnode slot st = .error (.preempted, s')) :
    deleteMeasureLt st s' := by
  rw [cspaceRevokeRunR_eq] at h
  split at h
  · next hS =>
    simp only [deleteRunPreempted, Except.error.injEq, Prod.mk.injEq, true_and] at h
    exact h ▸ cspaceRevokePerformAt_stops_lower ec cnode slot hQ hS
  · split at h
    · simp [deleteRunStuck] at h
    · simp [deleteRunDone] at h

end SeLe4n.Kernel
