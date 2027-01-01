-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.VisibleCaller.AddressSpaceView
import SeLe4n.Kernel.InformationFlow.CapabilityArmNonInterference

/-!
# The address-space calls, for a caller the observer sees

The cache calls on an address space and on a frame, `ASIDPool_Assign`,
`PageTable_Map` and `PageTable_Unmap`.  Page tables carry their root's label
(`tableLabelsFollowRoots`) and ASID bindings their pool's
(`asidBindingsLabelled`), the two facts the authority policy owes.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

section AddressSpace

variable {ctx : LabelingContext} {observer : IfObserver}

/-- **A cache call on an address space tells a visible caller nothing outside
the view.** -/
theorem vspaceFlush_answersAlike {op : Architecture.CacheFlushOp} {rootId : SeLe4n.ObjId}
    {start stop : UInt64} {s₁ s₂ : SystemState}
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hR : objectObservable ctx observer rootId = true)
    (hT : tableLabelsFollowRoots ctx s₁) (hB : asidBindingsLabelled ctx s₁)
    (hA : ∀ root, s₁.getVSpaceRoot? rootId = some root →
      asidShown ctx observer s₁ root.asid ∧ asidShown ctx observer s₂ root.asid) :
    answersAlike ctx observer (stateOf (Architecture.vspaceFlush op rootId start stop s₁))
      (stateOf (Architecture.vspaceFlush op rootId start stop s₂)) := by
  unfold Architecture.vspaceFlush
  dsimp only
  rw [← hL.getVSpaceRoot? hR, ← hL.leafTranslationAt? hR hT
    (SeLe4n.VAddr.ofWord (start &&& ~~~Architecture.cacheFlushPageMask))]
  split
  · exact rfl
  split
  · exact rfl
  cases hG : s₁.getVSpaceRoot? rootId with
  | none => exact rfl
  | some root =>
    obtain ⟨a₁, a₂⟩ := hA root hG
    dsimp only
    rw [← hL.resolveAsidRoot hB a₁ a₂]
    split
    · exact rfl
    cases Architecture.resolveAsidRoot s₁ root.asid with
    | none => exact rfl
    | some p =>
      obtain ⟨found, r⟩ := p
      dsimp only
      split
      · exact rfl
      cases Architecture.leafTranslationAt? s₁ rootId
          (SeLe4n.VAddr.ofWord (start &&& ~~~Architecture.cacheFlushPageMask)) with
      | none => exact hL
      | some q =>
        obtain ⟨page, perms⟩ := q
        dsimp only
        split
        · exact rfl
        split
        · exact rfl
        split
        · exact rfl
        · exact lowEquivalent_smp_trans (cacheFlushEffect_lowEquivalent _ _ _ _ s₁)
            (lowEquivalent_smp_trans hL
              (lowEquivalent_smp_symm (cacheFlushEffect_lowEquivalent _ _ _ _ s₂)))

/-- **A cache call on a frame tells a visible caller nothing outside the
view**, where the ASID its capability records lies in no hidden pool. -/
theorem pageFlush_answersAlike {op : Architecture.CacheFlushOp} {f : SeLe4n.ObjId}
    {mapping : Option FrameMapping} {start stop : UInt64} {s₁ s₂ : SystemState}
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hF : objectObservable ctx observer f = true)
    (hT : tableLabelsFollowRoots ctx s₁) (hB : asidBindingsLabelled ctx s₁)
    (hA : ∀ m, mapping = some m →
      asidShown ctx observer s₁ m.asid ∧ asidShown ctx observer s₂ m.asid) :
    answersAlike ctx observer (stateOf (Architecture.pageFlush op f mapping start stop s₁))
      (stateOf (Architecture.pageFlush op f mapping start stop s₂)) := by
  unfold Architecture.pageFlush
  cases mapping with
  | none => exact rfl
  | some m =>
    obtain ⟨a₁, a₂⟩ := hA m rfl
    dsimp only
    rw [← hL.resolveAsidRoot hB a₁ a₂, ← hL.getFrame? hF]
    cases hQ : Architecture.resolveAsidRoot s₁ m.asid with
    | none => exact rfl
    | some p =>
      obtain ⟨rootId, r⟩ := p
      dsimp only
      rw [← hL.leafTranslationAt? (resolveAsidRoot_observable hB a₁ hQ) hT]
      split
      · exact rfl
      split
      · exact rfl
      cases s₁.getFrame? f with
      | none => exact rfl
      | some fr =>
        dsimp only
        cases Architecture.leafTranslationAt? s₁ rootId m.vaddr with
        | none => exact rfl
        | some q =>
          obtain ⟨page, perms⟩ := q
          dsimp only
          split
          · exact rfl
          split
          · exact rfl
          split
          · exact rfl
          · exact lowEquivalent_smp_trans (cacheFlushEffect_lowEquivalent _ _ _ _ s₁)
              (lowEquivalent_smp_trans hL
                (lowEquivalent_smp_symm (cacheFlushEffect_lowEquivalent _ _ _ _ s₂)))

/-- A search whose tests agree on the list finds the same. -/
theorem findSome?_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.findSome? f = l.findSome? g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.findSome?_cons, List.findSome?_cons, h x List.mem_cons_self,
      findSome?_congr_mem fun y hy => h y (List.mem_cons_of_mem x hy)]

/-- An entry of a pool lies in the pool's own slot. -/
theorem asidPoolEntry_poolSlot {slot i : Nat} (hS : slot < asidPoolCount)
    (hi : i < asidPoolSize) : (Architecture.asidPoolEntry slot i).poolSlot = slot := by
  have hN : slot * asidPoolSize + i < 65536 := by
    have h := Nat.mul_le_mul_right asidPoolSize (Nat.succ_le_of_lt hS)
    rw [Nat.succ_mul] at h
    have e := asidPoolCount_mul_asidPoolSize
    omega
  rw [Architecture.asidPoolEntry_eq, SeLe4n.ASID.poolSlot_eq, SeLe4n.ASID.val_ofNat hN,
    Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hi, Nat.zero_add]

/-- **The checks of `ASIDPool_Assign`** answer the same in both runs. -/
theorem asidPoolAssignChecks_pair {pool rootId : SeLe4n.ObjId} {s₁ s₂ : SystemState}
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hP : objectObservable ctx observer pool = true)
    (hR : objectObservable ctx observer rootId = true)
    (h₁ : poolSlotShown ctx observer s₁ (Architecture.asidPoolBaseOf s₁ pool))
    (h₂ : poolSlotShown ctx observer s₂ (Architecture.asidPoolBaseOf s₁ pool)) :
    Architecture.asidPoolAssignChecks pool rootId s₁ =
      Architecture.asidPoolAssignChecks pool rootId s₂ := by
  have hBase : Architecture.asidPoolBaseOf s₂ pool = Architecture.asidPoolBaseOf s₁ pool := by
    unfold Architecture.asidPoolBaseOf; rw [hL.asidPoolAt? hP]
  have hTk : Architecture.asidPoolTaken s₂ (Architecture.asidPoolBaseOf s₁ pool) =
      Architecture.asidPoolTaken s₁ (Architecture.asidPoolBaseOf s₁ pool) := by
    unfold Architecture.asidPoolTaken
    rw [← hL.poolAt? h₁ h₂]
    cases e : s₁.asidPools.poolAt? (Architecture.asidPoolBaseOf s₁ pool) with
    | none => rfl
    | some oid => dsimp only; rw [hL.asidPoolAt? (h₁ oid e)]
  unfold Architecture.asidPoolAssignChecks
  rw [← hL.getVSpaceRoot? hR, hBase, hTk]
  cases s₁.getVSpaceRoot? rootId with
  | none => rfl
  | some root =>
    dsimp only
    split
    · rfl
    cases hT : Architecture.asidPoolTaken s₁ (Architecture.asidPoolBaseOf s₁ pool) with
    | false => rfl
    | true =>
      have hN : Architecture.asidPoolNamedAt s₁ (Architecture.asidPoolBaseOf s₁ pool) pool =
          Architecture.asidPoolNamedAt s₂ (Architecture.asidPoolBaseOf s₁ pool) pool := by
        rw [Bool.eq_iff_iff, Architecture.asidPoolNamedAt_iff _ _ _ hT,
          Architecture.asidPoolNamedAt_iff _ _ _ (hTk.trans hT), hL.poolAt? h₁ h₂]
      have hS : Architecture.asidPoolBaseOf s₁ pool < asidPoolCount :=
        Architecture.asidPoolTaken_lt hT
      have hFree : Architecture.asidPoolFreeAsid? s₁ (Architecture.asidPoolBaseOf s₁ pool) =
          Architecture.asidPoolFreeAsid? s₂ (Architecture.asidPoolBaseOf s₁ pool) := by
        unfold Architecture.asidPoolFreeAsid?
        apply findSome?_congr_mem
        intro i hi
        have e := asidPoolEntry_poolSlot hS (List.mem_range.mp hi)
        unfold Architecture.asidFreeToAssign
        rw [hL.asidEntryWordAt (a := Architecture.asidPoolEntry _ i)
          (by unfold asidShown; rw [e]; exact h₁) (by unfold asidShown; rw [e]; exact h₂)]
      rw [← hN, ← hFree]

/-- **One ASID entry written in two runs**, its slot shown in both. -/
theorem withAsidEntry_lowEquivalent_pair {s₁ s₂ : SystemState} (a : SeLe4n.ASID) (w : UInt64)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (h₁ : asidShown ctx observer s₁ a) (h₂ : asidShown ctx observer s₂ a) :
    lowEquivalent_smp ctx observer (s₁.withAsidEntry a w) (s₂.withAsidEntry a w) := by
  unfold SystemState.withAsidEntry
  split
  · exact hL
  rw [← hL.poolAt? h₁ h₂]
  cases e : s₁.asidPools.poolAt? a.poolSlot with
  | none => exact hL
  | some oid =>
    dsimp only
    rw [← hL.asidPoolAt? (h₁ oid e)]
    cases s₁.asidPoolAt? oid with
    | none => exact hL
    | some p =>
      dsimp only
      split
      · refine modifyObject_lowEquivalent_pair oid _ ?_ hL
        intro x y h
        cases x <;> cases y <;> simp_all [projectKernelObject, SystemState.mapAsidPoolObject]
      · exact hL

/-- **`ASIDPool_Assign` tells a visible caller nothing outside the view.** -/
theorem asidPoolAssign_answersAlike {pool rootId : SeLe4n.ObjId} {s₁ s₂ : SystemState}
    (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hP : objectObservable ctx observer pool = true)
    (hR : objectObservable ctx observer rootId = true)
    (h₁ : poolSlotShown ctx observer s₁ (Architecture.asidPoolBaseOf s₁ pool))
    (h₂ : poolSlotShown ctx observer s₂ (Architecture.asidPoolBaseOf s₁ pool)) :
    answersAlike ctx observer (stateOf (Architecture.asidPoolAssign pool rootId s₁))
      (stateOf (Architecture.asidPoolAssign pool rootId s₂)) := by
  have hC := asidPoolAssignChecks_pair hL hP hR h₁ h₂
  unfold Architecture.asidPoolAssign
  rw [← hC]
  cases e : Architecture.asidPoolAssignChecks pool rootId s₁ with
  | error x => exact rfl
  | ok q =>
    obtain ⟨root, a⟩ := q
    obtain ⟨o₁, -, hT, hF, -⟩ := Architecture.asidPoolAssignChecks_ok e
    obtain ⟨o₂, -⟩ := Architecture.asidPoolAssignChecks_ok (hC.symm.trans e)
    have hS := (Architecture.asidPoolFreeAsid?_spec (Architecture.asidPoolTaken_lt hT) hF).2.2
    have hW := withAsidEntry_lowEquivalent_pair a (asidEntryWord rootId) hL
      (by unfold asidShown; rw [hS]; exact h₁) (by unfold asidShown; rw [hS]; exact h₂)
    exact storeObject_lowEquivalent_pair
      (s₁ := Architecture.withAsidBound s₁ a rootId) (s₂ := Architecture.withAsidBound s₂ a rootId)
      (x := rootId)
      (by rw [Architecture.withAsidBound_objects_of_kind a rootId o₁]; rfl)
      (by rw [Architecture.withAsidBound_objects_of_kind a rootId o₂]; rfl)
      (fun _ => rfl) (SystemState.withAsidEntry_objects_invExt _ _ hI₁)
      (SystemState.withAsidEntry_objects_invExt _ _ hI₂) hW rfl rfl

/-- **One table entry written in two runs** of an address space the observer
sees. -/
theorem writeSlotEntry_answersAlike {rootId : SeLe4n.ObjId} {level index : Nat} {d e : UInt64}
    {s₁ s₂ : SystemState} (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hR : objectObservable ctx observer rootId = true) (hT : tableLabelsFollowRoots ctx s₁) :
    answersAlike ctx observer (stateOf (Architecture.writeSlotEntry rootId level index d e s₁))
      (stateOf (Architecture.writeSlotEntry rootId level index d e s₂)) := by
  unfold Architecture.writeSlotEntry Architecture.parentSlotPresent Architecture.parentSlotTable
  rw [← hL.walkTable hR hT, ← hL.getVSpaceRoot? hR]
  split
  · cases g : s₁.getVSpaceRoot? rootId with
    | none => exact hL
    | some root =>
      have g₂ := (hL.getVSpaceRoot? hR).symm.trans g
      exact storeObject_lowEquivalent_pair
        (by rw [(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 g]; rfl)
        (by rw [(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 g₂]; rfl)
        (fun _ => rfl) hI₁ hI₂ hL rfl rfl
  split
  · rename_i h0
    have hV := walkTable_observable hR hT (bne_iff_ne.mp h0)
    have gg := hL.getPageTable? hV
    rw [← gg]
    cases g : s₁.getPageTable? ⟨Architecture.walkTable s₁ rootId (level - 1) (index >>> 9)⟩ with
    | none => exact hL
    | some t =>
      have g₂ := gg.symm.trans g
      exact storeObject_lowEquivalent_pair
        (by rw [(SystemState.getPageTable?_eq_some_iff _ _ _).1 g]; rfl)
        (by rw [(SystemState.getPageTable?_eq_some_iff _ _ _).1 g₂]; rfl)
        (fun _ => rfl) hI₁ hI₂ hL rfl rfl
  · exact hL

/-- **`PageTable_Map` tells a visible caller nothing outside the view.** -/
theorem pageTableMap_answersAlike {tableId rootId : SeLe4n.ObjId} {v : SeLe4n.VAddr}
    {s₁ s₂ : SystemState} (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hV : objectObservable ctx observer tableId = true)
    (hR : objectObservable ctx observer rootId = true)
    (hT : tableLabelsFollowRoots ctx s₁) (hB : asidBindingsLabelled ctx s₁)
    (hA : ∀ root, s₁.getVSpaceRoot? rootId = some root →
      asidShown ctx observer s₁ root.asid ∧ asidShown ctx observer s₂ root.asid) :
    answersAlike ctx observer (stateOf (Architecture.pageTableMap tableId rootId v s₁))
      (stateOf (Architecture.pageTableMap tableId rootId v s₂)) := by
  have gT := hL.getPageTable? hV
  have gR := hL.getVSpaceRoot? hR
  unfold Architecture.pageTableMap
  rw [← gT, ← gR, ← hL.walkMissingLevel? hR hT]
  cases eT : s₁.getPageTable? tableId with
  | none => exact rfl
  | some table =>
  cases eR : s₁.getVSpaceRoot? rootId with
  | none => exact rfl
  | some root =>
    obtain ⟨a₁, a₂⟩ := hA root eR
    dsimp only
    rw [← hL.resolveAsidRoot hB a₁ a₂, ← hL.rootAsidLive a₁ a₂]
    iterate 7 (split; · exact rfl)
    cases Architecture.walkMissingLevel? s₁ rootId v with
    | none => exact rfl
    | some level =>
      dsimp only
      have o₁ := (SystemState.getPageTable?_eq_some_iff _ _ _).1 eT
      have o₂ := (SystemState.getPageTable?_eq_some_iff _ _ _).1 (gT.symm.trans eT)
      obtain ⟨u₁, hu₁⟩ := storeObject_ok_exists tableId
        (.pageTable (table.installedAt rootId level (PageTableSlot.indexOf level v))) s₁
      obtain ⟨u₂, hu₂⟩ := storeObject_ok_exists tableId
        (.pageTable (table.installedAt rootId level (PageTableSlot.indexOf level v))) s₂
      have hU : lowEquivalent_smp ctx observer u₁ u₂ :=
        storeObject_lowEquivalent_pair (by rw [o₁]; rfl) (by rw [o₂]; rfl) (fun _ => rfl)
          hI₁ hI₂ hL hu₁ hu₂
      have hF : Architecture.objectsFall s₁ u₁ :=
        Architecture.objectsFall_storeObject o₁ hu₁ (fun _ h => by cases h)
          (fun _ h => ⟨table, rfl, by cases h; exact Architecture.entriesFall.refl _⟩)
      have j₁ := storeObject_preserves_objects_invExt _ _ _ _ hI₁ hu₁
      have j₂ := storeObject_preserves_objects_invExt _ _ _ _ hI₂ hu₂
      rw [hu₁, hu₂]
      dsimp only
      refine writeSlotEntry_answersAlike
        (by rw [Architecture.recordPhysicalWrites_objects]; exact j₁)
        (by rw [Architecture.recordPhysicalWrites_objects]; exact j₂)
        (lowEquivalent_smp_trans (recordPhysicalWrites_lowEquivalent u₁ _)
          (lowEquivalent_smp_trans hU
            (lowEquivalent_smp_symm (recordPhysicalWrites_lowEquivalent u₂ _)))) hR ?_
      exact (hT.of_objectsFall hF).of_walksFall fun r l i =>
        .inl (Architecture.walkTable_of_objects_eq (Architecture.recordPhysicalWrites_objects _ _)
          r l i)

/-- A detach's ledger and cache writes are outside the view. -/
theorem performDetachWrites_lowEquivalent (st : SystemState) (root : VSpaceRoot)
    (inst : PageTableInstall) (table : SeLe4n.ObjId) :
    lowEquivalent_smp ctx observer (Architecture.performDetachWrites st root inst table) st := by
  unfold Architecture.performDetachWrites
  rw [Architecture.detachIcacheBroadcast_eq_with]
  split
  · rw [Architecture.tlbInvalidateAsidBroadcast_eq_with]
    exact fun _ => rfl
  · exact fun _ => rfl

/-- **`PageTable_Unmap` tells a visible caller nothing outside the view.**  A
table whose record names a hidden root is stale, as an installed table carries
its root's label, and a stale table's unmap is the same whether or not that
root is still there. -/
theorem pageTableUnmap_answersAlike {tableId : SeLe4n.ObjId} {s₁ s₂ : SystemState}
    (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hV : objectObservable ctx observer tableId = true)
    (hT₁ : tableLabelsFollowRoots ctx s₁) (hT₂ : tableLabelsFollowRoots ctx s₂) :
    answersAlike ctx observer (stateOf (Architecture.pageTableUnmap tableId s₁))
      (stateOf (Architecture.pageTableUnmap tableId s₂)) := by
  have gT := hL.getPageTable? hV
  unfold Architecture.pageTableUnmap
  rw [← gT]
  cases eT : s₁.getPageTable? tableId with
  | none => exact rfl
  | some table =>
    dsimp only
    cases hN : table.installedIn with
    | none => exact hL
    | some inst =>
      dsimp only
      have o₁ := (SystemState.getPageTable?_eq_some_iff _ _ _).1 eT
      have o₂ := (SystemState.getPageTable?_eq_some_iff _ _ _).1 (gT.symm.trans eT)
      have hStale : answersAlike ctx observer
          (stateOf (storeObject tableId (.pageTable table.uninstalled)
            (Architecture.recordPhysicalWrites s₁ [.zeroPage table.base])))
          (stateOf (storeObject tableId (.pageTable table.uninstalled)
            (Architecture.recordPhysicalWrites s₂ [.zeroPage table.base]))) :=
        storeObject_lowEquivalent_pair
          (by rw [Architecture.recordPhysicalWrites_objects, o₁]; rfl)
          (by rw [Architecture.recordPhysicalWrites_objects, o₂]; rfl) (fun _ => rfl)
          (by rw [Architecture.recordPhysicalWrites_objects]; exact hI₁)
          (by rw [Architecture.recordPhysicalWrites_objects]; exact hI₂)
          (lowEquivalent_smp_trans (recordPhysicalWrites_lowEquivalent s₁ _)
            (lowEquivalent_smp_trans hL
              (lowEquivalent_smp_symm (recordPhysicalWrites_lowEquivalent s₂ _)))) rfl rfl
      cases hR : objectObservable ctx observer inst.root with
      | false =>
        have hH : ∀ {st : SystemState}, tableLabelsFollowRoots ctx st →
            Architecture.tableHeldAt st inst tableId = false := by
          intro st hT
          cases h : Architecture.tableHeldAt st inst tableId with
          | false => rfl
          | true =>
            unfold Architecture.tableHeldAt at h
            simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
            have e := hT.hidden hR h.1
            rw [h.2] at e
            exact absurd (hV.symm.trans e) (by simp)
        rw [hH hT₁, hH hT₂]
        cases s₁.getVSpaceRoot? inst.root <;> cases s₂.getVSpaceRoot? inst.root <;> exact hStale
      | true =>
        have gR := hL.getVSpaceRoot? hR
        have hH : Architecture.tableHeldAt s₁ inst tableId =
            Architecture.tableHeldAt s₂ inst tableId := by
          unfold Architecture.tableHeldAt; rw [hL.walkTable hR hT₁]
        rw [← gR, ← hH]
        cases eR : s₁.getVSpaceRoot? inst.root with
        | none => exact hStale
        | some root =>
          dsimp only
          split
          · have r₁ := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 eR
            have r₂ := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 (gR.symm.trans eR)
            have hNe : inst.root ≠ tableId := by
              intro hE; rw [hE, o₁] at r₁; cases r₁
            obtain ⟨u₁, hu₁⟩ := storeObject_ok_exists tableId (.pageTable table.uninstalled) s₁
            obtain ⟨u₂, hu₂⟩ := storeObject_ok_exists tableId (.pageTable table.uninstalled) s₂
            have hU : lowEquivalent_smp ctx observer u₁ u₂ :=
              storeObject_lowEquivalent_pair (by rw [o₁]; rfl) (by rw [o₂]; rfl) (fun _ => rfl)
                hI₁ hI₂ hL hu₁ hu₂
            have j₁ := storeObject_preserves_objects_invExt _ _ _ _ hI₁ hu₁
            have j₂ := storeObject_preserves_objects_invExt _ _ _ _ hI₂ hu₂
            rw [hu₁, hu₂]
            dsimp only
            have q₁ : (Architecture.performDetachWrites u₁ root inst tableId).objects[inst.root]? =
                some (.vspaceRoot root) := by
              rw [Architecture.performDetachWrites_objects,
                storeObject_objects_ne _ _ _ _ _ hNe hI₁ hu₁]; exact r₁
            have q₂ : (Architecture.performDetachWrites u₂ root inst tableId).objects[inst.root]? =
                some (.vspaceRoot root) := by
              rw [Architecture.performDetachWrites_objects,
                storeObject_objects_ne _ _ _ _ _ hNe hI₂ hu₂]; exact r₂
            have i₁ : (Architecture.performDetachWrites u₁ root inst tableId).objects.invExt := by
              rw [Architecture.performDetachWrites_objects]; exact j₁
            have i₂ : (Architecture.performDetachWrites u₂ root inst tableId).objects.invExt := by
              rw [Architecture.performDetachWrites_objects]; exact j₂
            have hD := lowEquivalent_smp_trans
              (performDetachWrites_lowEquivalent (ctx := ctx) (observer := observer)
                u₁ root inst tableId)
              (lowEquivalent_smp_trans hU
                (lowEquivalent_smp_symm (performDetachWrites_lowEquivalent u₂ root inst tableId)))
            obtain ⟨v₁, hv₁⟩ := storeObject_ok_exists inst.root
              (.vspaceRoot (root.withoutSubtree inst))
              (Architecture.performDetachWrites u₁ root inst tableId)
            obtain ⟨v₂, hv₂⟩ := storeObject_ok_exists inst.root
              (.vspaceRoot (root.withoutSubtree inst))
              (Architecture.performDetachWrites u₂ root inst tableId)
            have hW : lowEquivalent_smp ctx observer v₁ v₂ :=
              storeObject_lowEquivalent_pair (by rw [q₁]; rfl) (by rw [q₂]; rfl) (fun _ => rfl)
                i₁ i₂ hD hv₁ hv₂
            rw [hv₁, hv₂]
            dsimp only
            have hF1 : Architecture.objectsFall s₁ u₁ :=
              Architecture.objectsFall_storeObject o₁ hu₁ (fun _ h => by cases h)
                (fun _ h => ⟨table, rfl, by
                  cases h; exact Architecture.entriesFall_of_clear _
                    (TableEntries.clearAll_entryIs table.entries)⟩)
            have hF2 := Architecture.objectsFall_storeObject q₁ hv₁
              (fun _ h => ⟨root, rfl, by cases h; exact Architecture.rootFalls_of_eq rfl rfl⟩)
              (fun _ h => by cases h)
            have hL2 : tableLabelsFollowRoots ctx v₁ :=
              ((hT₁.of_objectsFall hF1).of_walksFall fun r l i =>
                .inl (Architecture.walkTable_of_objects_eq
                  (Architecture.performDetachWrites_objects _ _ _ _) r l i)).of_objectsFall hF2
            exact writeSlotEntry_answersAlike
              (storeObject_preserves_objects_invExt _ _ _ _ i₁ hv₁)
              (storeObject_preserves_objects_invExt _ _ _ _ i₂ hv₂) hW hR hL2
          · exact hStale

end AddressSpace

end SeLe4n.Kernel
