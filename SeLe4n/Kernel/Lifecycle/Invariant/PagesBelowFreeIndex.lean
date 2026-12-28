-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Lifecycle.Invariant.HardwareRun
import SeLe4n.Model.MappingRecords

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

/-- **`a` is a byte of a page some object of `st` owns**: one of the
`pageBytes` bytes from the page's base, the offset taken in machine words, as
the kernel computes a table entry's address (`tableEntryAddress`). -/
def _root_.SeLe4n.Model.SystemState.objectPage (st : SystemState) (a : SeLe4n.PAddr) : Prop :=
  ∃ (oid : SeLe4n.ObjId) (o : KernelObject) (p : SeLe4n.PAddr),
    st.objects[oid]? = some o ∧ o.ownsPage p ∧ (a.word - p.word).toNat < SeLe4n.pageBytes

/-- A byte within a page's span from its base is a byte of the page. -/
theorem pageOffset_lt_of_le {a p : SeLe4n.PAddr} (h1 : p.toNat ≤ a.toNat)
    (h2 : a.toNat < p.toNat + SeLe4n.pageBytes) : (a.word - p.word).toNat < SeLe4n.pageBytes := by
  have hp : p.word.toNat = p.toNat := rfl
  have ha : a.word.toNat = a.toNat := rfl
  have : p.word ≤ a.word := by rw [UInt64.le_iff_toNat_le, hp, ha]; exact h1
  rw [UInt64.toNat_sub_of_le _ _ this, hp, ha]; omega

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
  exact h a ⟨rid, _, paddr, hO, .inr ⟨vaddr, perms, hLook⟩, pageOffset_lt_of_le h1 h2⟩

/-! ## Steps that keep every object's mapping facts -/

/-- An object of an untyped's kind holding an untyped's mapping facts is an
untyped over the same region. -/
theorem untyped_of_kind_view {pre post : KernelObject} {ut : UntypedObject}
    (hq : post = .untyped ut) (hT : post.objectType = pre.objectType)
    (hV : post.mappingView = pre.mappingView) :
    ∃ u, pre = .untyped u ∧ u.regionBase = ut.regionBase ∧ u.regionSizeWord = ut.regionSizeWord ∧
      u.isDevice = ut.isDevice := by
  subst hq
  cases pre <;> simp_all [KernelObject.objectType, KernelObject.mappingView]

/-- **A step that keeps every object's mapping facts requires no new byte**: it
keeps every slot's capability and every untyped's region. -/
theorem requiredFrom_of_mappingFactsKept {st st' : SystemState} (hK : st.mappingFactsKept st') :
    requiredFrom st st' := by
  rintro a ⟨r, cap, oid, ut, hc, ht, ho, hd, h1, h2⟩
  have hc' : st.slotCapAt r = some cap := by
    rw [SystemState.slotCapAt_eq_bind] at hc ⊢
    rcases hK r.cnode with e | ⟨pre, post, hp, hq, hT, hn, hsl, -⟩
    · rw [← e]; exact hc
    · rw [hq] at hc; rw [hp]
      simpa [(KernelObject.slots_eq_of_tcbSlots hT hn hsl).1] using hc
  rcases hK oid with e | ⟨pre, post, hp, hq, hT, -, -, hm⟩
  · exact ⟨r, cap, oid, ut, hc', ht, e ▸ ho, hd, h1, h2⟩
  · rw [ho] at hq; cases hq
    obtain ⟨u, rfl, hb, hs, hdv⟩ := untyped_of_kind_view rfl hT hm
    refine ⟨r, cap, oid, u, hc', ht, hp, hdv ▸ hd, ?_, ?_⟩
    · rw [hb]; exact h1
    · have : u.regionSize = ut.regionSize := by
        unfold UntypedObject.regionSize; rw [hs]
      rw [hb, this]; exact h2

/-- **A step that keeps every object's mapping facts owns no new page.** -/
theorem pagesFrom_of_mappingFactsKept {st st' : SystemState} (hK : st.mappingFactsKept st') :
    pagesFrom st st' := by
  rintro a ⟨oid, o, p, ho, hp, hw⟩
  rcases hK oid with e | ⟨pre, post, hpre, hq, hT, -, -, hm⟩
  · exact ⟨oid, o, p, e ▸ ho, hp, hw⟩
  · rw [ho] at hq; cases hq
    exact ⟨oid, pre, p, hpre, (KernelObject.ownsPage_of_mappingView_eq hm hT p).mp hp, hw⟩

/-- A step that keeps the objects requires no new byte. -/
theorem requiredFrom_of_objects_eq {st st' : SystemState} (hO : st'.objects = st.objects) :
    requiredFrom st st' :=
  requiredFrom_of_mappingFactsKept fun oid => .inl (by rw [hO])

/-- A step that keeps the objects owns no new page. -/
theorem pagesFrom_of_objects_eq {st st' : SystemState} (hO : st'.objects = st.objects) :
    pagesFrom st st' :=
  pagesFrom_of_mappingFactsKept fun oid => .inl (by rw [hO])

/-! ## Steps that write slots -/

/-- **Every untyped capability after a step is covered by one before it**: each
capability a slot holds after the step that names a RAM untyped requires no byte
some capability before it to the same untyped did not — one with an index no
higher, or the region already used up. -/
def untypedCapsCovered (st st' : SystemState) : Prop :=
  ∀ (r : SlotRef) (cap : Capability) (oid : SeLe4n.ObjId) (ut : UntypedObject),
    st'.slotCapAt r = some cap → cap.target = .object oid →
    st'.objects[oid]? = some (KernelObject.untyped ut) → ut.isDevice = false →
    ut.regionSize ≤ cap.freeIndex ∨
      ∃ (r₀ : SlotRef) (cap₀ : Capability), st.slotCapAt r₀ = some cap₀ ∧
        cap₀.target = .object oid ∧ cap₀.freeIndex ≤ cap.freeIndex

/-- Every key holds what it held, or an object holding no mapping facts before and
after: what a write of slot holders (CNodes, threads) alone is. -/
def slotHoldersOnly (st st' : SystemState) : Prop :=
  ∀ k : SeLe4n.ObjId, st'.objects[k]? = st.objects[k]? ∨
    ∃ pre post : KernelObject, st.objects[k]? = some pre ∧ st'.objects[k]? = some post ∧
      pre.mappingView = (none, none, none, (none, none)) ∧
      post.mappingView = (none, none, none, (none, none))

/-- **A write of slot holders alone owns no new page.** -/
theorem pagesFrom_of_slotHoldersOnly {st st' : SystemState} (h : slotHoldersOnly st st') :
    pagesFrom st st' := by
  rintro a ⟨oid, o, p, ho, hp, hw⟩
  rcases h oid with e | ⟨pre, post, -, hq, -, hv⟩
  · exact ⟨oid, o, p, e ▸ ho, hp, hw⟩
  · rw [ho] at hq; cases hq
    cases o <;> simp_all [KernelObject.mappingView, KernelObject.ownsPage]

/-- **A write of slot holders alone, whose untyped capabilities are covered,
requires no new byte.** -/
theorem requiredFrom_of_slotHoldersOnly {st st' : SystemState} (h : slotHoldersOnly st st')
    (hC : untypedCapsCovered st st') : requiredFrom st st' := by
  rintro a ⟨r, cap, oid, ut, hc, ht, ho, hd, h1, h2⟩
  have ho₀ : st.objects[oid]? = some (KernelObject.untyped ut) := by
    rcases h oid with e | ⟨pre, post, -, hq, -, hv⟩
    · rw [← e]; exact ho
    · rw [ho] at hq; cases hq; simp [KernelObject.mappingView] at hv
  rcases hC r cap oid ut hc ht ho hd with hF | ⟨r₀, cap₀, hc₀, ht₀, hle⟩
  · omega
  · exact ⟨r₀, cap₀, oid, ut, hc₀, ht₀, ho₀, hd, by omega, h2⟩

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

/-- **Writes that store nothing keep the cleared bytes** when every byte the
step newly requires zero is one of them zeroes: with no store among the writes,
any zeroing of a byte is the last write reaching it. -/
theorem HwStepKeepsCleared.of_noStores {st st' : SystemState} {ws : List PhysicalWrite}
    (hNS : ∀ w ∈ ws, ∀ a, ¬ w.stores a)
    (h : ∀ a, clearedRequired st' a → clearedRequired st a ∨ ∃ w ∈ ws, w.zeroes a) :
    HwStepKeepsCleared st st' ws := by
  intro a hR
  rcases h a hR with h1 | ⟨w, hw, hz⟩
  · exact .inl ⟨h1, fun w hw => hNS w hw a⟩
  · obtain ⟨pre, post, rfl⟩ := List.append_of_mem hw
    exact .inr ⟨pre, w, post, rfl, hz, fun w' hw' => hNS w' (by simp [hw']) a⟩

/-- A step appending writes that store nothing, every byte it newly requires
zero zeroed by one of them, is a cleared stage. -/
theorem ClearedStage.of_noStores {st st' : SystemState} {ws : List PhysicalWrite}
    (hP : st'.pendingPhysicalWrites = st.pendingPhysicalWrites ++ ws)
    (hNS : ∀ w ∈ ws, ∀ a, ¬ w.stores a)
    (h : ∀ a, clearedRequired st' a → clearedRequired st a ∨ ∃ w ∈ ws, w.zeroes a) :
    ClearedStage st st' :=
  ⟨ws, hP, HwStepKeepsCleared.of_noStores hNS h⟩

end SeLe4n.Kernel
