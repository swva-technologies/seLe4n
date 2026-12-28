-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Lifecycle.Invariant.HardwareRun

/-!
# Every page the kernel or a thread can store into lies below the free index

WS-UC UC8.2, the state half of every non-retype entry's obligation (`HwEntryObligation`).
A recorded store lands in a page an object owns: a thread's IPC buffer, resolved
through its address space to a mapped page, or a table page (a descriptor store,
the zeroing of a table being unmapped).  A user store lands in a page an address
space maps writable.

* `KernelObject.ownsPage`: the pages an object owns — a frame's page, a root's
  table page and every page it maps, a page table's page.  Read off the object's
  mapping facts (`KernelObject.mappingView`), so every step that keeps those keeps
  it (`KernelObject.ownsPage_of_mappingView_eq`).
* `SystemState.objectPage`: a byte in a page some object owns.
* `pagesBelowFreeIndex`: no byte of an owned page is one the state requires zero
  (`clearedRequired`).  `mappedWritablePagesBelowFreeIndex`, the user-level fact,
  follows (`mappedWritablePagesBelowFreeIndex_of_pagesBelowFreeIndex`).
* `requiredFrom` and `pagesFrom`: a step requires no byte zero that its start
  did not, and owns no page its start did not own.  Both compose; together with
  `pagesBelowFreeIndex` at an entry's start they place every store of the entry
  outside the bytes required zero at its start.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture

/-- **The pages an object owns**: a frame's page at its base; a root's table
page and every page its translations map (`VSpaceRoot.lookup`); a page table's
page.  Every other kind owns none. -/
def _root_.SeLe4n.Model.KernelObject.ownsPage : KernelObject → SeLe4n.PAddr → Prop
  | .frame f, p => p = f.base
  | .vspaceRoot r, p => r.tableBase = some p ∨ ∃ v perms, r.lookup v = some (p, perms)
  | .pageTable t, p => p = t.base
  | _, _ => False

/-- **The pages an object owns are read off its mapping facts.** -/
theorem _root_.SeLe4n.Model.KernelObject.ownsPage_of_mappingView_eq {o o' : KernelObject}
    (h : o'.mappingView = o.mappingView) (hT : o'.objectType = o.objectType) (p : SeLe4n.PAddr) :
    o'.ownsPage p ↔ o.ownsPage p := by
  cases o <;> cases o' <;>
    simp_all [KernelObject.mappingView, KernelObject.objectType, KernelObject.ownsPage,
      VSpaceRoot.lookup]

/-- **`a` is a byte of a page some object of `st` owns.** -/
def _root_.SeLe4n.Model.SystemState.objectPage (st : SystemState) (a : SeLe4n.PAddr) : Prop :=
  ∃ (oid : SeLe4n.ObjId) (o : KernelObject) (p : SeLe4n.PAddr),
    st.objects[oid]? = some o ∧ o.ownsPage p ∧
    p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + SeLe4n.pageBytes

/-- **Every owned page lies below every covering free index**: no byte of a page
an object owns is one the state requires zero. -/
def pagesBelowFreeIndex (st : SystemState) : Prop :=
  ∀ a, st.objectPage a → ¬ clearedRequired st a

/-- **A step requires no byte zero that its start did not.** -/
def requiredFrom (st st' : SystemState) : Prop :=
  ∀ a, clearedRequired st' a → clearedRequired st a

/-- **A step owns no page its start did not.** -/
def pagesFrom (st st' : SystemState) : Prop :=
  ∀ a, st'.objectPage a → st.objectPage a

theorem requiredFrom.refl (st : SystemState) : requiredFrom st st := fun _ h => h

theorem requiredFrom.trans {s₁ s₂ s₃ : SystemState} (h₁ : requiredFrom s₁ s₂)
    (h₂ : requiredFrom s₂ s₃) : requiredFrom s₁ s₃ := fun a h => h₁ a (h₂ a h)

theorem pagesFrom.refl (st : SystemState) : pagesFrom st st := fun _ h => h

theorem pagesFrom.trans {s₁ s₂ s₃ : SystemState} (h₁ : pagesFrom s₁ s₂)
    (h₂ : pagesFrom s₂ s₃) : pagesFrom s₁ s₃ := fun a h => h₁ a (h₂ a h)

/-- **A step that requires no new byte and owns no new page keeps the pages
below the free index.** -/
theorem pagesBelowFreeIndex.of_from {st st' : SystemState} (h : pagesBelowFreeIndex st)
    (hR : requiredFrom st st') (hP : pagesFrom st st') : pagesBelowFreeIndex st' :=
  fun a hA hReq => h a (hP a hA) (hR a hReq)

/-- **A store into a page an entry's step owns misses every byte the entry's
start requires zero**: what places each recorded store of a non-retype entry,
given the pages below the free index at the start and no page owned that the
start did not own. -/
theorem not_clearedRequired_of_pagesFrom {st st' : SystemState} (h : pagesBelowFreeIndex st)
    (hP : pagesFrom st st') {a : SeLe4n.PAddr} (hA : st'.objectPage a) : ¬ clearedRequired st a :=
  h a (hP a hA)

/-- **The user-level fact follows**: a page an address space maps is a page its
root owns. -/
theorem mappedWritablePagesBelowFreeIndex_of_pagesBelowFreeIndex {st : SystemState}
    (h : pagesBelowFreeIndex st) : mappedWritablePagesBelowFreeIndex st := by
  intro asid rid root vaddr paddr perms hRes hLook _ a h1 h2
  have hO : st.objects[rid]? = some (.vspaceRoot root) := by
    unfold resolveAsidRoot at hRes
    split at hRes
    · cases hRes
    · split at hRes
      · split at hRes
        · rename_i hG
          split at hRes
          · cases hRes; unfold SystemState.getVSpaceRoot? at hG
            split at hG <;> simp_all
          · cases hRes
        · cases hRes
      · cases hRes
  exact h a ⟨rid, _, paddr, hO, .inr ⟨vaddr, perms, hLook⟩, h1, h2⟩

/-! ## The cleared relation over a step's appended writes -/

open Architecture.PhysicalWrite in
/-- A last reaching zeroing stays the last when the writes after it store
nothing into the byte. -/
theorem lastReachZeroes_append_of_noStore {ws₁ ws₂ : List PhysicalWrite} {a : SeLe4n.PAddr}
    (h : lastReachZeroes ws₁ a) (hs : ∀ w ∈ ws₂, ¬ w.stores a) : lastReachZeroes (ws₁ ++ ws₂) a := by
  obtain ⟨pre, w, post, rfl, hz, hpost⟩ := h
  refine ⟨pre, w, post ++ ws₂, by simp, hz, fun w' hw => ?_⟩
  rcases List.mem_append.mp hw with hw | hw
  · exact hpost w' hw
  · exact hs w' hw

/-- A last reaching zeroing of the later writes is the last of all. -/
theorem lastReachZeroes_append_right {ws₁ ws₂ : List PhysicalWrite} {a : SeLe4n.PAddr}
    (h : lastReachZeroes ws₂ a) : lastReachZeroes (ws₁ ++ ws₂) a := by
  obtain ⟨pre, w, post, rfl, hz, hpost⟩ := h
  exact ⟨ws₁ ++ pre, w, post, by simp, hz, hpost⟩

/-- **The cleared relation composes**: a byte the last state requires zero was
required at the start with no write of either step storing into it, or its last
reaching write zeroes it. -/
theorem HwStepKeepsCleared.trans {s₁ s₂ s₃ : SystemState} {ws₁ ws₂ : List PhysicalWrite}
    (h₁ : HwStepKeepsCleared s₁ s₂ ws₁) (h₂ : HwStepKeepsCleared s₂ s₃ ws₂) :
    HwStepKeepsCleared s₁ s₃ (ws₁ ++ ws₂) := by
  intro a hR
  rcases h₂ a hR with ⟨hR₂, hs₂⟩ | hL
  · rcases h₁ a hR₂ with ⟨hR₁, hs₁⟩ | hL₁
    · refine .inl ⟨hR₁, fun w hw => ?_⟩
      rcases List.mem_append.mp hw with hw | hw
      · exact hs₁ w hw
      · exact hs₂ w hw
    · exact .inr (lastReachZeroes_append_of_noStore hL₁ hs₂)
  · exact .inr (lastReachZeroes_append_right hL)

/-- **A step that keeps the hardware's cleared bytes**: it appends writes to the
owed list over which it owes `HwStepKeepsCleared`. -/
def ClearedStage (st st' : SystemState) : Prop :=
  ∃ ws, st'.pendingPhysicalWrites = st.pendingPhysicalWrites ++ ws ∧ HwStepKeepsCleared st st' ws

theorem ClearedStage.trans {s₁ s₂ s₃ : SystemState} (h₁ : ClearedStage s₁ s₂)
    (h₂ : ClearedStage s₂ s₃) : ClearedStage s₁ s₃ := by
  obtain ⟨ws₁, e₁, k₁⟩ := h₁
  obtain ⟨ws₂, e₂, k₂⟩ := h₂
  exact ⟨ws₁ ++ ws₂, by rw [e₂, e₁, List.append_assoc], k₁.trans k₂⟩

/-- A step that requires no byte zero its start did not and records nothing is a
cleared stage. -/
theorem ClearedStage.of_pending_eq {st st' : SystemState}
    (hP : st'.pendingPhysicalWrites = st.pendingPhysicalWrites) (hR : requiredFrom st st') :
    ClearedStage st st' :=
  ⟨[], by simp [hP], fun a h => .inl ⟨hR a h, by simp⟩⟩

/-- **From a drained start, a cleared stage is the entry obligation's step**:
the writes it owes are the whole owed list. -/
theorem ClearedStage.keeps_of_drained {st st' : SystemState} (h : ClearedStage st st')
    (hD : st.pendingPhysicalWrites = []) :
    HwStepKeepsCleared st st' st'.pendingPhysicalWrites := by
  obtain ⟨ws, e, k⟩ := h
  rw [e, hD, List.nil_append]; exact k

/-- **A store that misses the bytes required zero**: a step that requires no
byte zero its start did not, and appends writes none of which stores into a byte
its start requires zero, is a cleared stage. -/
theorem ClearedStage.of_confined {st st' : SystemState} {ws : List PhysicalWrite}
    (hP : st'.pendingPhysicalWrites = st.pendingPhysicalWrites ++ ws) (hR : requiredFrom st st')
    (hC : ∀ w ∈ ws, ∀ a, w.stores a → ¬ clearedRequired st a) : ClearedStage st st' :=
  ⟨ws, hP, fun a h => .inl ⟨hR a h, fun w hw hs => hC w hw a hs (hR a h)⟩⟩

end SeLe4n.Kernel
