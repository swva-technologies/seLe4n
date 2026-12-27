-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Lifecycle.Invariant.HardwareMemory
import SeLe4n.Kernel.Architecture.PerCoreTlbModel

/-!
# The hardware's cleared bytes over a run: kernel entries and user stores

`HardwareMemory.lean` carries the hardware memory across one entry.  This
module carries it across a **run**: a sequence of kernel entries, each applying
the writes it recorded and leaving its ledger drained, and user stores, each a
write through a writable translation the core may use.

* `mappedWritablePagesBelowFreeIndex`: no page an address space maps writable
  holds a byte some state requires zero — every such page lies below the free
  index of each untyped capability whose region covers it.
* `UserStoreAdmitted`: a store a core can issue — through a translation its TLB
  caches, or one the page tables give.
* `userStoreTranslation_consistent`: with the per-core TLB invariant and no
  shootdown round in flight, every translation a core may store through is the
  page tables' own — no stale entry survives to user level.
* `userStore_preserves_hwCleared`: with the per-core TLB invariant and no
  shootdown round in flight, a user store keeps the cleared bytes zero.  A
  stale TLB entry for a page already unmapped is covered: the invariant admits
  one only while a shootdown that retires it is pending on that core, and none
  is pending once the entry that unmapped it has exited (the round completes
  inside the kernel-entry lock, `completeShootdownRounds`).
* `hwCleared_run`: from a state the invariant `I` holds in, every run keeps the
  hardware's bytes above every free index zero, given what each kernel entry
  owes (`HwEntryObligation`) and what `I` provides at user level.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency

/-- **No writable mapping reaches a byte the state requires zero**: every page
an address space maps writable lies below the free index of every untyped
capability whose region covers it.  The fact a user store's confinement rests
on. -/
def mappedWritablePagesBelowFreeIndex (st : SystemState) : Prop :=
  ∀ (asid : SeLe4n.ASID) (rid : SeLe4n.ObjId) (root : VSpaceRoot) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions),
    resolveAsidRoot st asid = some (rid, root) → root.lookup vaddr = some (paddr, perms) →
    perms.write = true → ∀ a : SeLe4n.PAddr,
      paddr.toNat ≤ a.toNat → a.toNat < paddr.toNat + SeLe4n.pageBytes → ¬ clearedRequired st a

/-- **A user store core `c` can issue through translation `e`**: `e` is cached
in the core's TLB or is the page tables' own translation, and it is writable. -/
def UserStoreAdmitted (st : SystemState) (c : CoreId) (e : TlbEntry) : Prop :=
  (e ∈ (tlbOnCore st c).entries ∨ tlbEntryConsistent st e) ∧ e.perms.write = true

open Classical in
/-- **A user store's effect on the hardware's bytes**: the bytes in `S` take
the values `vals` gives them, every other byte is kept. -/
noncomputable def userStore (M : SeLe4n.GhostMemory) (S : SeLe4n.PAddr → Prop)
    (vals : SeLe4n.PAddr → UInt8) : SeLe4n.GhostMemory :=
  SeLe4n.GhostFn.ofFn fun a => if S a then vals a else M a

/-- **No stale translation at user level**: with the per-core TLB invariant
and no shootdown round in flight, every translation a core may store through
is the page tables' own.  The invariant admits a cached entry the tables no
longer give only while a descriptor that retires it is pending on that core;
the entry that unmapped the page completes its round before it exits —
`completeShootdownRounds` runs inside the kernel-entry lock and waits for every
acknowledgment, halting on timeout, and the model's round restores quiescence
(`shootdownRound_quiescent`, `coalescingRound_restores_quiescent`). -/
theorem userStoreTranslation_consistent {st : SystemState} {c : CoreId} {e : TlbEntry}
    (hTlb : tlbInvalidationConsistent_perCore st) (hq : shootdownQuiescent st.tlbShootdown)
    (hA : UserStoreAdmitted st c e) : tlbEntryConsistent st e := by
  rcases hA.1 with hIn | hC
  · exact tlbEntryConsistent_of_ok_of_quiescent hq (hTlb c e hIn)
  · exact hC

/-- **A user store never reaches a byte the state requires zero**, when the
core's TLB agrees with the page tables or has its stale entries covered by a
pending shootdown, none is pending on the core, and no writable mapping reaches
such a byte. -/
theorem userStore_confined {st : SystemState} {c : CoreId} {e : TlbEntry}
    (hTlb : tlbInvalidationConsistent_perCore st) (hq : shootdownQuiescent st.tlbShootdown)
    (hMap : mappedWritablePagesBelowFreeIndex st) (hA : UserStoreAdmitted st c e)
    {a : SeLe4n.PAddr} (h1 : e.paddr.toNat ≤ a.toNat)
    (h2 : a.toNat < e.paddr.toNat + SeLe4n.pageBytes) : ¬ clearedRequired st a := by
  have hCons : tlbEntryConsistent st e := userStoreTranslation_consistent hTlb hq hA
  obtain ⟨rid, root, hRes, hL⟩ := hCons
  exact hMap e.asid rid root e.vaddr e.paddr e.perms hRes hL hA.2 a h1 h2

/-- **A user store keeps the hardware's bytes above every free index zero.** -/
theorem userStore_preserves_hwCleared {st : SystemState} {c : CoreId} {e : TlbEntry}
    {M : SeLe4n.GhostMemory} {S : SeLe4n.PAddr → Prop} {vals : SeLe4n.PAddr → UInt8}
    (hTlb : tlbInvalidationConsistent_perCore st) (hq : shootdownQuiescent st.tlbShootdown)
    (hMap : mappedWritablePagesBelowFreeIndex st) (hA : UserStoreAdmitted st c e)
    (hS : ∀ a, S a → e.paddr.toNat ≤ a.toNat ∧ a.toNat < e.paddr.toNat + SeLe4n.pageBytes)
    (hC : hwCleared st M) : hwCleared st (userStore M S vals) := by
  intro a hReq
  unfold userStore
  rw [SeLe4n.GhostFn.read_ofFn]
  by_cases hSa : S a
  · exact absurd hReq (userStore_confined hTlb hq hMap hA (hS a hSa).1 (hS a hSa).2)
  · simp only [hSa, ite_false]; exact hC a hReq

/-- Draining the ledger requires no byte zero that was not required. -/
theorem clearedRequired_clearPhysicalWrites (st : SystemState) (a : SeLe4n.PAddr) :
    clearedRequired (clearPhysicalWrites st) a ↔ clearedRequired st a := Iff.rfl

/-- With nothing recorded, the hardware memory part-way through an entry is
the memory it started on. -/
theorem hwView_of_drained {M : SeLe4n.GhostMemory} {st : SystemState}
    (h : st.pendingPhysicalWrites = []) : hwView M st = M := by
  unfold hwView; rw [h]; rfl

/-- **One step of a run**: a kernel entry `entry` commits, the hardware applies
the writes it recorded and the ledger is drained; or a core issues a user store
through a translation it may use. -/
inductive HwRunStep (entry : SystemState → SystemState → Prop) :
    SystemState × SeLe4n.GhostMemory → SystemState × SeLe4n.GhostMemory → Prop
  | kernel {st st' : SystemState} {M : SeLe4n.GhostMemory} (h : entry st st') :
      HwRunStep entry (st, M) (clearPhysicalWrites st', hwView M st')
  | user {st : SystemState} {M : SeLe4n.GhostMemory} {c : CoreId} {e : TlbEntry}
      {S : SeLe4n.PAddr → Prop} {vals : SeLe4n.PAddr → UInt8} (hA : UserStoreAdmitted st c e)
      (hS : ∀ a, S a → e.paddr.toNat ≤ a.toNat ∧ a.toNat < e.paddr.toNat + SeLe4n.pageBytes) :
      HwRunStep entry (st, M) (st, userStore M S vals)

/-- **A run**: steps one after another. -/
inductive HwRun (entry : SystemState → SystemState → Prop) :
    SystemState × SeLe4n.GhostMemory → SystemState × SeLe4n.GhostMemory → Prop
  | refl (x : SystemState × SeLe4n.GhostMemory) : HwRun entry x x
  | tail {x y z : SystemState × SeLe4n.GhostMemory} (h : HwRun entry x y)
      (s : HwRunStep entry y z) : HwRun entry x z

/-- **What each kernel entry owes a run**: from a state `I` holds in, with the
ledger drained, the entry leaves `I` holding once drained, and carries the
hardware's cleared bytes across the writes it records.  The retype discharges
it (`untypedRetypeInvoke_hwEntryObligation`); the other entries' discharge is
WS-PK's carry. -/
def HwEntryObligation (entry : SystemState → SystemState → Prop) (I : SystemState → Prop) :
    Prop :=
  ∀ st st', entry st st' → I st → st.pendingPhysicalWrites = [] →
    I (clearPhysicalWrites st') ∧ ∀ M, hwCleared st M → hwCleared st' (hwView M st')

/-- **The per-arm form of the entry obligation**: an entry that keeps `I` and
owes `HwStepKeepsCleared` over the writes it records (each byte it requires
zero was required before and no store reaches it, or its last write is a
zeroing) meets the obligation.  The shape each entry's WS-PK proof takes. -/
theorem HwEntryObligation.of_keeps {entry : SystemState → SystemState → Prop}
    {I : SystemState → Prop}
    (hI : ∀ st st', entry st st' → I st → st.pendingPhysicalWrites = [] → I (clearPhysicalWrites st'))
    (hK : ∀ st st', entry st st' → I st → st.pendingPhysicalWrites = [] →
      HwStepKeepsCleared st st' st'.pendingPhysicalWrites) :
    HwEntryObligation entry I :=
  fun st st' h hIs hDr => ⟨hI st st' h hIs hDr, fun _ hC => hwCleared_step hC (hK st st' h hIs hDr)⟩

/-- **What a run's invariant provides at user level**: the per-core TLB
invariant, no shootdown round in flight, and no writable mapping over a byte
required zero. -/
def HwUserLevel (I : SystemState → Prop) : Prop :=
  ∀ st, I st → tlbInvalidationConsistent_perCore st ∧
    shootdownQuiescent st.tlbShootdown ∧ mappedWritablePagesBelowFreeIndex st

/-- **WS-UC UC8.2: the hardware's bytes above every free index stay zero over
every run** from a state where they are zero and `I` holds, given what each
kernel entry owes (`HwEntryObligation`) and what `I` provides at user level
(`HwUserLevel`).  Kernel entries, user stores and stale TLB entries are all
steps of the run. -/
theorem hwCleared_run {entry : SystemState → SystemState → Prop} {I : SystemState → Prop}
    (hEntry : HwEntryObligation entry I) (hUser : HwUserLevel I)
    {x y : SystemState × SeLe4n.GhostMemory} (hRun : HwRun entry x y)
    (hI : I x.1) (hDr : x.1.pendingPhysicalWrites = []) (hC : hwCleared x.1 x.2) :
    I y.1 ∧ y.1.pendingPhysicalWrites = [] ∧ hwCleared y.1 y.2 := by
  induction hRun with
  | refl => exact ⟨hI, hDr, hC⟩
  | tail _ hStep ih =>
    obtain ⟨hIb, hDb, hCb⟩ := ih
    cases hStep with
    | kernel h =>
      obtain ⟨hI', hK⟩ := hEntry _ _ h hIb hDb
      exact ⟨hI', clearPhysicalWrites_pending _,
        fun a hR => hK _ hCb a ((clearedRequired_clearPhysicalWrites _ a).mp hR)⟩
    | user hA hS =>
      obtain ⟨hTlb, hq, hMap⟩ := hUser _ hIb
      exact ⟨hIb, hDb, userStore_preserves_hwCleared hTlb hq hMap hA hS hCb⟩

/-- **The retype's half of the entry obligation**: from a drained ledger, a
retype invocation carries the hardware's cleared bytes across the writes it
records, its reset preempted partway or finished. -/
theorem untypedRetypeInvoke_hwEntryCleared {src dst : CSpaceAddr} {req : CarveRequest}
    {count : Nat} {st st' : SystemState} (M : SeLe4n.GhostMemory)
    (hB : capabilityInvariantBundle st) (hR : st.retypeReady) (hFit : untypedRegionsFit st)
    (hCm : untypedRegionsCleared st) (hDr : st.pendingPhysicalWrites = [])
    (h : untypedRetypeInvoke src dst req count st = .ok ((), st')) (hC : hwCleared st M) :
    hwCleared st' (hwView M st') :=
  untypedRetypeInvoke_preserves_hwCleared M hB hR hFit hCm (by rw [hwView_of_drained hDr]; exact hC) h

/-- **A state whose every untyped capability is full requires no byte zero** —
the boot's case, which hands every untyped out full (seL4's
`create_untypeds`). -/
theorem not_clearedRequired_of_capsFull {st : SystemState}
    (hFull : ∀ (r : SlotRef) (cap : Capability) (oid : SeLe4n.ObjId) (ut : UntypedObject),
      st.slotCapAt r = some cap → cap.target = .object oid →
      st.objects[oid]? = some (KernelObject.untyped ut) → cap.freeIndex ≥ ut.regionSize)
    (a : SeLe4n.PAddr) : ¬ clearedRequired st a := by
  rintro ⟨r, cap, oid, ut, hR, hT, hU, -, hLo, hHi⟩
  have := hFull r cap oid ut hR hT hU
  omega

/-- With every untyped capability full, any hardware memory satisfies the
cleared fact. -/
theorem hwCleared_of_capsFull {st : SystemState}
    (hFull : ∀ (r : SlotRef) (cap : Capability) (oid : SeLe4n.ObjId) (ut : UntypedObject),
      st.slotCapAt r = some cap → cap.target = .object oid →
      st.objects[oid]? = some (KernelObject.untyped ut) → cap.freeIndex ≥ ut.regionSize)
    (M : SeLe4n.GhostMemory) : hwCleared st M :=
  fun a hR => absurd hR (not_clearedRequired_of_capsFull hFull a)

/-- With every untyped capability full, no writable mapping reaches a byte
required zero, whatever the address spaces map. -/
theorem mappedWritablePagesBelowFreeIndex_of_capsFull {st : SystemState}
    (hFull : ∀ (r : SlotRef) (cap : Capability) (oid : SeLe4n.ObjId) (ut : UntypedObject),
      st.slotCapAt r = some cap → cap.target = .object oid →
      st.objects[oid]? = some (KernelObject.untyped ut) → cap.freeIndex ≥ ut.regionSize) :
    mappedWritablePagesBelowFreeIndex st :=
  fun _ _ _ _ _ _ _ _ _ a _ _ => not_clearedRequired_of_capsFull hFull a

/-- **The run theorem in the per-arm form**: every entry keeps `I` and owes
`HwStepKeepsCleared` over the writes it records.  Each entry's WS-PK proof
discharges exactly that pair. -/
theorem hwCleared_run_of_keeps {entry : SystemState → SystemState → Prop}
    {I : SystemState → Prop}
    (hKeepI : ∀ st st', entry st st' → I st → st.pendingPhysicalWrites = [] →
      I (clearPhysicalWrites st'))
    (hKeep : ∀ st st', entry st st' → I st → st.pendingPhysicalWrites = [] →
      HwStepKeepsCleared st st' st'.pendingPhysicalWrites)
    (hUser : HwUserLevel I) {x y : SystemState × SeLe4n.GhostMemory} (hRun : HwRun entry x y)
    (hI : I x.1) (hDr : x.1.pendingPhysicalWrites = []) (hC : hwCleared x.1 x.2) :
    I y.1 ∧ y.1.pendingPhysicalWrites = [] ∧ hwCleared y.1 y.2 :=
  hwCleared_run (HwEntryObligation.of_keeps hKeepI hKeep) hUser hRun hI hDr hC

end SeLe4n.Kernel
