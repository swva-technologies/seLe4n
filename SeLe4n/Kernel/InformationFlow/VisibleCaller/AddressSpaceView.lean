-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.VisibleCaller.ContextBinding
import SeLe4n.Kernel.Architecture.AsidPoolAssign
import SeLe4n.Kernel.Architecture.CacheFlush.Spec
import SeLe4n.Kernel.Architecture.PageTableInstall

/-!
# What two runs agree on in an address space the observer sees

The view shows a visible root, page table and ASID pool in full.  A walk from a
visible root reads page tables the root names, which carry its label
(`tableLabelsFollowRoots`), so two runs walk alike.

An ASID is a number a caller may hold after its pool is gone, and the pool now
at its slot may be one the observer cannot see.  `asidShown` says it is not; it
is a premise of its own, as `slotShown` is.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

section AddressSpaceView

variable {ctx : LabelingContext} {observer : IfObserver}

/-- **Pool slot `k` holds no pool the observer cannot see.** -/
def poolSlotShown (ctx : LabelingContext) (observer : IfObserver) (st : SystemState)
    (k : Nat) : Prop :=
  ∀ oid, st.asidPools.poolAt? k = some oid → objectObservable ctx observer oid = true

/-- **ASID `a` lies in no pool the observer cannot see.** -/
def asidShown (ctx : LabelingContext) (observer : IfObserver) (st : SystemState)
    (a : SeLe4n.ASID) : Prop :=
  poolSlotShown ctx observer st a.poolSlot

/-- A visible root is the same root in both runs. -/
theorem lowEquivalent_smp.getVSpaceRoot? {s₁ s₂ : SystemState} {k : SeLe4n.ObjId}
    (hL : lowEquivalent_smp ctx observer s₁ s₂) (hk : objectObservable ctx observer k = true) :
    s₁.getVSpaceRoot? k = s₂.getVSpaceRoot? k := by
  unfold SystemState.getVSpaceRoot?
  rcases hL.slotCases hk with ⟨h₁, h₂⟩ | ⟨o₁, o₂, h₁, h₂, hT, hP⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂]
    cases o₁ <;> cases o₂ <;> simp_all [KernelObject.objectType, projectKernelObject]

/-- A visible page table is the same table in both runs. -/
theorem lowEquivalent_smp.getPageTable? {s₁ s₂ : SystemState} {k : SeLe4n.ObjId}
    (hL : lowEquivalent_smp ctx observer s₁ s₂) (hk : objectObservable ctx observer k = true) :
    s₁.getPageTable? k = s₂.getPageTable? k := by
  unfold SystemState.getPageTable?
  rcases hL.slotCases hk with ⟨h₁, h₂⟩ | ⟨o₁, o₂, h₁, h₂, hT, hP⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂]
    cases o₁ <;> cases o₂ <;> simp_all [KernelObject.objectType, projectKernelObject]

/-- A visible ASID pool is the same pool in both runs. -/
theorem lowEquivalent_smp.asidPoolAt? {s₁ s₂ : SystemState} {k : SeLe4n.ObjId}
    (hL : lowEquivalent_smp ctx observer s₁ s₂) (hk : objectObservable ctx observer k = true) :
    s₁.asidPoolAt? k = s₂.asidPoolAt? k := by
  unfold SystemState.asidPoolAt?
  rcases hL.slotCases hk with ⟨h₁, h₂⟩ | ⟨o₁, o₂, h₁, h₂, hT, hP⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂]
    cases o₁ <;> cases o₂ <;> simp_all [KernelObject.objectType, projectKernelObject]

/-- **A walk from a visible root** finds the same table in both runs. -/
theorem lowEquivalent_smp.walkTable {s₁ s₂ : SystemState} {rootId : SeLe4n.ObjId}
    (hL : lowEquivalent_smp ctx observer s₁ s₂) (hR : objectObservable ctx observer rootId = true)
    (hT : tableLabelsFollowRoots ctx s₁) (level index : Nat) :
    Architecture.walkTable s₁ rootId level index = Architecture.walkTable s₂ rootId level index := by
  have hV : ∀ l i, Architecture.walkTable s₁ rootId l i ≠ 0 →
      objectObservable ctx observer ⟨Architecture.walkTable s₁ rootId l i⟩ = true := by
    intro l i h
    have e := hT rootId l i h
    unfold objectObservable at hR ⊢
    rw [e]; exact hR
  have hE := hL.getVSpaceRoot? hR
  unfold Architecture.walkTable at hV ⊢
  rw [← hE]
  cases hG : s₁.getVSpaceRoot? rootId with
  | none => rfl
  | some root =>
    rw [hG] at hV
    dsimp only at hV ⊢
    by_cases hl : level ≤ 3
    · rw [ite_eq_left hl, ite_eq_left hl]
      have : ∀ l, l ≤ 3 → ∀ i, Architecture.walkTableFrom s₁ root l i =
          Architecture.walkTableFrom s₂ root l i := by
        intro l
        induction l with
        | zero => intro _ _; rfl
        | succ l ih =>
          intro hle i
          cases l with
          | zero => rfl
          | succ l =>
            rw [Architecture.walkTableFrom_succ, Architecture.walkTableFrom_succ,
              ← ih (by omega)]
            unfold Architecture.nextTableWord
            split
            · rfl
            · rename_i h0
              have v := hV (l + 1) (i >>> 9)
              rw [ite_eq_left (show l + 1 ≤ 3 by omega)] at v
              rw [hL.getPageTable? (v h0)]
      exact this level hl index
    · rw [ite_eq_right hl, ite_eq_right hl]

/-- A table a visible root's walk finds is visible. -/
theorem walkTable_observable {st : SystemState} {rootId : SeLe4n.ObjId} {l i : Nat}
    (hR : objectObservable ctx observer rootId = true) (hT : tableLabelsFollowRoots ctx st)
    (h : Architecture.walkTable st rootId l i ≠ 0) :
    objectObservable ctx observer ⟨Architecture.walkTable st rootId l i⟩ = true := by
  unfold objectObservable at hR ⊢
  rw [hT rootId l i h]; exact hR

/-- **A visible address space's leaf entry** is the same in both runs. -/
theorem lowEquivalent_smp.leafDescriptorAt {s₁ s₂ : SystemState} {rootId : SeLe4n.ObjId}
    (hL : lowEquivalent_smp ctx observer s₁ s₂) (hR : objectObservable ctx observer rootId = true)
    (hT : tableLabelsFollowRoots ctx s₁) (v : SeLe4n.VAddr) :
    Architecture.leafDescriptorAt s₁ rootId v = Architecture.leafDescriptorAt s₂ rootId v := by
  unfold Architecture.leafDescriptorAt Architecture.parentSlotPresent Architecture.parentSlotTable
  rw [← hL.walkTable hR hT]
  split
  · rename_i h
    rw [hL.getPageTable? (walkTable_observable hR hT (bne_iff_ne.mp h))]
  · rfl

/-- **A visible address space's leaf epoch** is the same in both runs. -/
theorem lowEquivalent_smp.leafEpochAt {s₁ s₂ : SystemState} {rootId : SeLe4n.ObjId}
    (hL : lowEquivalent_smp ctx observer s₁ s₂) (hR : objectObservable ctx observer rootId = true)
    (hT : tableLabelsFollowRoots ctx s₁) (v : SeLe4n.VAddr) :
    Architecture.leafEpochAt s₁ rootId v = Architecture.leafEpochAt s₂ rootId v := by
  unfold Architecture.leafEpochAt Architecture.parentSlotPresent Architecture.parentSlotTable
  rw [← hL.walkTable hR hT]
  split
  · rename_i h
    rw [hL.getPageTable? (walkTable_observable hR hT (bne_iff_ne.mp h))]
  · rfl

/-- **A visible address space translates an address** the same in both runs. -/
theorem lowEquivalent_smp.leafTranslationAt? {s₁ s₂ : SystemState} {rootId : SeLe4n.ObjId}
    (hL : lowEquivalent_smp ctx observer s₁ s₂) (hR : objectObservable ctx observer rootId = true)
    (hT : tableLabelsFollowRoots ctx s₁) (v : SeLe4n.VAddr) :
    Architecture.leafTranslationAt? s₁ rootId v = Architecture.leafTranslationAt? s₂ rootId v := by
  unfold Architecture.leafTranslationAt?
  rw [hL.leafDescriptorAt hR hT]

/-- **The level a visible address space's walk stops at** is the same in both
runs. -/
theorem lowEquivalent_smp.walkMissingLevel? {s₁ s₂ : SystemState} {rootId : SeLe4n.ObjId}
    (hL : lowEquivalent_smp ctx observer s₁ s₂) (hR : objectObservable ctx observer rootId = true)
    (hT : tableLabelsFollowRoots ctx s₁) (v : SeLe4n.VAddr) :
    Architecture.walkMissingLevel? s₁ rootId v = Architecture.walkMissingLevel? s₂ rootId v := by
  unfold Architecture.walkMissingLevel?
  simp only [hL.walkTable hR hT]

/-- **The pool a shown slot names** is the same in both runs. -/
theorem lowEquivalent_smp.poolAt? {s₁ s₂ : SystemState} {k : Nat}
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (h₁ : poolSlotShown ctx observer s₁ k) (h₂ : poolSlotShown ctx observer s₂ k) :
    s₁.asidPools.poolAt? k = s₂.asidPools.poolAt? k := by
  have hV : ∀ {st : SystemState}, poolSlotShown ctx observer st k →
      projectAsidPools ctx observer st k = st.asidPools.poolAt? k := by
    intro st h
    unfold projectAsidPools asidPoolObservable
    cases e : st.asidPools.poolAt? k with
    | none => rfl
    | some oid => simp [h oid e]
  rw [← hV h₁, ← hV h₂]
  exact congrFun (congrArg ObservableState.asidPools (hL Concurrency.bootCoreId)) k

/-- **The entry word of a shown ASID** is the same in both runs. -/
theorem lowEquivalent_smp.asidEntryWordAt {s₁ s₂ : SystemState} {a : SeLe4n.ASID}
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (h₁ : asidShown ctx observer s₁ a) (h₂ : asidShown ctx observer s₂ a) :
    s₁.asidEntryWordAt a = s₂.asidEntryWordAt a := by
  unfold SystemState.asidEntryWordAt
  rw [← hL.poolAt? h₁ h₂]
  cases e : s₁.asidPools.poolAt? a.poolSlot with
  | none => rfl
  | some oid => dsimp only; rw [hL.asidPoolAt? (h₁ oid e)]

/-- **The root a shown ASID is bound to** is the same in both runs. -/
theorem lowEquivalent_smp.asidLookup {s₁ s₂ : SystemState} {a : SeLe4n.ASID}
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (h₁ : asidShown ctx observer s₁ a) (h₂ : asidShown ctx observer s₂ a) :
    s₁.asidLookup a = s₂.asidLookup a := by
  rw [SystemState.asidLookup_eq_entryWord, SystemState.asidLookup_eq_entryWord,
    hL.asidEntryWordAt h₁ h₂]

/-- **A shown ASID's root is visible**: a binding names a root labelled as its
pool. -/
theorem asidLookup_observable {st : SystemState} {a : SeLe4n.ASID} {r : SeLe4n.ObjId}
    (hB : asidBindingsLabelled ctx st) (hA : asidShown ctx observer st a)
    (h : st.asidLookup a = some r) : objectObservable ctx observer r = true := by
  have hP := hB a r h
  unfold LabelingContext.asidPoolLabelOf at hP
  cases e : st.asidPools.poolAt? a.poolSlot with
  | none => rw [e] at hP; cases hP
  | some oid =>
    have hO := hA oid e
    rw [e] at hP
    have hP' : ctx.objectLabelOf oid = ctx.objectLabelOf r := Option.some.inj hP
    unfold objectObservable at hO ⊢
    rw [← hP']; exact hO

/-- **The address space a shown ASID resolves to** is the same in both runs. -/
theorem lowEquivalent_smp.resolveAsidRoot {s₁ s₂ : SystemState} {a : SeLe4n.ASID}
    (hL : lowEquivalent_smp ctx observer s₁ s₂) (hB : asidBindingsLabelled ctx s₁)
    (h₁ : asidShown ctx observer s₁ a) (h₂ : asidShown ctx observer s₂ a) :
    Architecture.resolveAsidRoot s₁ a = Architecture.resolveAsidRoot s₂ a := by
  unfold Architecture.resolveAsidRoot
  rw [← hL.asidLookup h₁ h₂]
  cases e : s₁.asidLookup a with
  | none => rfl
  | some r => dsimp only; rw [hL.getVSpaceRoot? (asidLookup_observable hB h₁ e)]

/-- What a shown ASID resolves to is visible. -/
theorem resolveAsidRoot_observable {st : SystemState} {a : SeLe4n.ASID} {r : SeLe4n.ObjId}
    {root : VSpaceRoot} (hB : asidBindingsLabelled ctx st) (hA : asidShown ctx observer st a)
    (h : Architecture.resolveAsidRoot st a = some (r, root)) :
    objectObservable ctx observer r = true := by
  unfold Architecture.resolveAsidRoot at h
  split at h
  · cases h
  · cases e : st.asidLookup a with
    | none => rw [e] at h; cases h
    | some x =>
      rw [e] at h; dsimp only at h
      split at h
      · split at h
        · cases h; exact asidLookup_observable hB hA e
        · cases h
      · cases h

/-- Whether a root's shown ASID still names it. -/
theorem lowEquivalent_smp.rootAsidLive {s₁ s₂ : SystemState} {r : SeLe4n.ObjId}
    {root : VSpaceRoot} (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (h₁ : asidShown ctx observer s₁ root.asid) (h₂ : asidShown ctx observer s₂ root.asid) :
    Architecture.rootAsidLive s₁ r root = Architecture.rootAsidLive s₂ r root := by
  unfold Architecture.rootAsidLive SystemState.asidHolds
  rw [hL.asidEntryWordAt h₁ h₂]

/-- Physical writes recorded are outside the view. -/
theorem recordPhysicalWrites_lowEquivalent (st : SystemState)
    (ws : List Architecture.PhysicalWrite) :
    lowEquivalent_smp ctx observer (Architecture.recordPhysicalWrites st ws) st :=
  fun _ => rfl

/-- Cache maintenance is outside the view. -/
theorem cacheFlushEffect_lowEquivalent (op : Architecture.CacheFlushOp) (page : SeLe4n.PAddr)
    (offset bytes : UInt64) (st : SystemState) :
    lowEquivalent_smp ctx observer (Architecture.cacheFlushEffect op page offset bytes st) st := by
  unfold Architecture.cacheFlushEffect
  split <;> exact fun _ => rfl

end AddressSpaceView

end SeLe4n.Kernel
