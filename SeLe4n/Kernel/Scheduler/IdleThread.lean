-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Prelude
import SeLe4n.Kernel.Concurrency.Types
import SeLe4n.Model.Object.Types

/-!
# Per-core idle-thread identities

The per-core idle-thread *identifiers* (`idleThreadIdBase`, `idleThreadId`, and
their injectivity witnesses).  These live in the scheduler layer (rather than in
`Platform.Boot` where the WS-SM SM4.G *bootstrap* installs them) because the
per-core scheduler dispatcher — `scheduleEffectiveOnCore`
(`Scheduler/Operations/Core.lean`) — must reference `idleThreadId` to run a
core's idle thread when nothing else is runnable, and the dispatcher is
*upstream* of `Platform.Boot` in the import graph.

The idle *TCB* lives here too since `v0.35.68` — `createIdleThread` (the
dispatched form) and `readyIdleThread` (the stored form), with their field
lemmas — because the kernel model's idle store (`storeIdleThreadOnCore`,
`Scheduler/Operations/IdleStore.lean`) builds the TCB it stores, and that
operation is what the production boot now *runs*: `Platform.Boot.storeIdleThread`
is the kernel-model store on the intermediate state's `state`, so the module
holding the TCB has to sit upstream of both.  Only the boot *installers*
(`installIdleThread`, `bootFromPlatformWithIdleThreads`, `storeIdleThread`)
remain in `Platform.Boot`, where the `IntermediateState` / `Builder` machinery
they carry witnesses through is; the SM5.E theorems
(`Scheduler/Operations/PerCoreIdle.lean`) consume all of it.

The capability predicate `capTargetsReservedKernelObject` (PR #889 review round
2) lives here too, because both consumers of the reservation — the syscall
resolution in `Kernel/API.lean` and the boot validation in `Platform.Boot` —
sit downstream of this module and must decide the same question.
-/

namespace SeLe4n.Kernel

open SeLe4n.Kernel.Concurrency (CoreId)

/-- **WS-SM SM4.G** (plan §3.7): reserved base ObjId for per-core idle
    threads.  The idle thread for core `c` lives at the `ObjId`
    `idleThreadIdBase + c.val`.  WS-SX SX53.3 part 3.7.4.12 (the dense id
    layout, where an object's id is its index in the object store): the value
    sits just above the lower label's id range `[2, 0x7002)` and below the
    interrupt nodes and the upper label's range, so on the canonical
    platforms the per-core idle range
    `[idleThreadIdBase, idleThreadIdBase + numCores)` is disjoint from the
    config objects and every id stays below `maxObjects`.

    The boot-install theorems (`bootFromPlatformWithIdleThreads_all_cores_have_idle`
    and the scheduler-bundle theorems) hold **unconditionally** — the idle TCB
    is installed regardless of the base config, because `createObject`'s insert
    is overwriting.  The disjointness is what guarantees the install does not
    *clobber* a config object: `idleSlotsFreshAt` is the freshness precondition,
    `bootFromPlatformWithIdleThreads_preserves_platform_objects` proves the
    install is purely additive under it, and
    `idleSlotsFreshAt_of_initialObjects_below_base` discharges freshness for any
    config whose objects live below `idleThreadIdBase` (the canonical case).
    The bound is **not** assumed for arbitrary configs. -/
def idleThreadIdBase : Nat := 0x7146

/-- **WS-SM SM4.G** (plan §3.7): the per-core idle thread's `ThreadId`.  Idle
    threads are injective in the core (`idleThreadId_injective`), so the
    per-core idle objects never alias one another. -/
noncomputable def idleThreadId (c : CoreId) : SeLe4n.ThreadId :=
  SeLe4n.ThreadId.ofNat (idleThreadIdBase + c.val)

/-- `idleThreadId` as it runs: the core's index added to the base word, with
no `Nat` addition. -/
@[inline] def idleThreadIdImpl (c : CoreId) : SeLe4n.ThreadId := ⟨0x7146 + UInt32.ofNat c.val⟩

@[csimp] theorem idleThreadId_eq_impl : @idleThreadId = @idleThreadIdImpl := by
  funext c
  unfold idleThreadId idleThreadIdImpl SeLe4n.ThreadId.ofNat idleThreadIdBase
  congr 1
  apply UInt32.toNat_inj.mp
  have h0 : (0x7146 : UInt32).toNat = 0x7146 := rfl
  have := c.isLt
  have hc := SeLe4n.Kernel.Concurrency.numCores_le_max
  unfold SeLe4n.Kernel.Concurrency.maxCoreCount at hc
  simp only [UInt32.toNat_ofNat', UInt32.toNat_add, h0]
  omega

/-- An idle thread's id fits a word: the base and the core count are small. -/
theorem idleThreadIdNat_lt (c : CoreId) : idleThreadIdBase + c.val < 2 ^ 32 := by
  have := c.isLt
  have h := SeLe4n.Kernel.Concurrency.numCores_le_max
  unfold SeLe4n.Kernel.Concurrency.maxCoreCount at h
  unfold idleThreadIdBase; omega

/-- An idle thread's id, as a number. -/
theorem idleThreadId_val (c : CoreId) : (idleThreadId c).val = idleThreadIdBase + c.val :=
  SeLe4n.ThreadId.val_ofNat (idleThreadIdNat_lt c)

/-- **WS-SM SM4.G**: `idleThreadId` is injective in the core. -/
theorem idleThreadId_injective {c₁ c₂ : CoreId}
    (h : idleThreadId c₁ = idleThreadId c₂) : c₁ = c₂ := by
  have hv := congrArg SeLe4n.ThreadId.val h
  rw [idleThreadId_val, idleThreadId_val] at hv
  exact Fin.ext (Nat.add_left_cancel hv)

/-- **WS-SM SM4.G**: distinct cores get distinct idle-thread ids. -/
theorem idleThreadId_ne {c₁ c₂ : CoreId}
    (h : c₁ ≠ c₂) : idleThreadId c₁ ≠ idleThreadId c₂ :=
  fun hEq => h (idleThreadId_injective hEq)

/-- No idle thread is the reserved id, so a core running its idle thread holds a
link word that names it. -/
@[simp] theorem idleThreadId_ne_reserved (c : CoreId) : idleThreadId c ≠ ⟨0⟩ := by
  intro h
  have := congrArg SeLe4n.ThreadId.val h
  rw [idleThreadId_val] at this
  simp only [SeLe4n.ThreadId.val_mk, UInt32.toNat_zero, idleThreadIdBase] at this
  omega

/-- **WS-SM SM4.G**: distinct cores get distinct idle-thread `ObjId`s
    (the object-store key form of `idleThreadId_ne`). -/
theorem idleThreadId_toObjId_ne {c₁ c₂ : CoreId}
    (h : c₁ ≠ c₂) : (idleThreadId c₁).toObjId ≠ (idleThreadId c₂).toObjId :=
  fun hEq => idleThreadId_ne h (SeLe4n.ThreadId.toObjId_injective _ _ hEq)

/-- **WS-SX SX60.2**: core `c`'s idle scheduling context, seL4-MCS's
    `ksIdleThreadSC`: the ids just past the idle threads',
    `[idleThreadIdBase + numCores, idleThreadIdBase + 2 * numCores)`, kept for
    the kernel as the idle threads' are (`isIdleObjId`). -/
@[inline] def idleSchedContextId (c : CoreId) : SeLe4n.SchedContextId :=
  ⟨0x7146 + SeLe4n.Kernel.Concurrency.numCores.toUInt32 + UInt32.ofNat c.val⟩

/-- An idle context's id, as a number. -/
theorem idleSchedContextId_val (c : CoreId) :
    (idleSchedContextId c).val = idleThreadIdBase + SeLe4n.Kernel.Concurrency.numCores + c.val := by
  have hc := c.isLt
  have h := SeLe4n.Kernel.Concurrency.twoNumCores_le_max
  unfold SeLe4n.Kernel.Concurrency.maxCoreCount at h
  have e : SeLe4n.Kernel.Concurrency.numCores.toUInt32.toNat = SeLe4n.Kernel.Concurrency.numCores :=
    UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)
  have e2 : (UInt32.ofNat c.val).toNat = c.val :=
    UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)
  unfold idleSchedContextId idleThreadIdBase
  simp only [SeLe4n.SchedContextId.val_mk, UInt32.toNat_add, e, e2, UInt32.reduceToNat]
  omega

/-- **WS-SX SX60.2**: distinct cores' idle contexts take distinct object
    slots. -/
theorem idleSchedContextId_toObjId_injective {c₁ c₂ : CoreId}
    (h : (idleSchedContextId c₁).toObjId = (idleSchedContextId c₂).toObjId) : c₁ = c₂ := by
  have hv : (idleSchedContextId c₁).val = (idleSchedContextId c₂).val :=
    congrArg SeLe4n.ObjId.val h
  rw [idleSchedContextId_val, idleSchedContextId_val] at hv
  exact Fin.ext (by omega)

/-- No idle context is the reserved id. -/
@[simp] theorem idleSchedContextId_ne_reserved (c : CoreId) : idleSchedContextId c ≠ ⟨0⟩ := by
  intro h
  have := congrArg SeLe4n.SchedContextId.val h
  rw [idleSchedContextId_val] at this
  simp only [SeLe4n.SchedContextId.val_mk, UInt32.toNat_zero, idleThreadIdBase] at this
  omega

/-- An idle context's word is never the reserved `0`. -/
theorem idleSchedContextId_word_ne_zero (c : CoreId) : (idleSchedContextId c).word ≠ 0 :=
  fun h => idleSchedContextId_ne_reserved c (by cases hx : idleSchedContextId c; simp_all)

/-- **WS-SX SX60.2**: no idle context shares an object slot with an idle
    thread. -/
theorem idleSchedContextId_toObjId_ne_idleThreadId (c c' : CoreId) :
    (idleSchedContextId c).toObjId ≠ (idleThreadId c').toObjId := by
  intro h
  have hv : (idleSchedContextId c).val = (idleThreadId c').val :=
    congrArg SeLe4n.ObjId.val h
  rw [idleSchedContextId_val, idleThreadId_val] at hv
  have := c'.isLt
  omega

/-- **WS-RR RR5.4** (audit): is `tid` some core's idle thread?  Decides
    membership in the idle id range `[idleThreadIdBase, idleThreadIdBase + numCores)`,
    which `idleThreadId` enumerates exactly (`isIdleThreadId_iff`).

    The information-flow labeling guard excludes these ids from a deployment's
    declared separation witness (`separationWitnessAdmissible`,
    `InformationFlow/Policy.lean`): an idle thread is kernel-owned, issues no
    syscall and sends no message, so a labeling that differs only on idle threads
    separates nothing a flow decision can observe — the same reason the reserved
    sentinel is excluded. -/
noncomputable def isIdleThreadId (tid : SeLe4n.ThreadId) : Bool :=
  idleThreadIdBase ≤ tid.toNat && tid.toNat < idleThreadIdBase + SeLe4n.Kernel.Concurrency.numCores

/-- **WS-RR RR5.4** (audit): every per-core idle id is recognised. -/
theorem isIdleThreadId_idleThreadId (c : CoreId) : isIdleThreadId (idleThreadId c) = true := by
  have hc := c.isLt
  simp only [isIdleThreadId, SeLe4n.ThreadId.toNat, idleThreadId_val,
    Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- **WS-RR RR5.4** (audit): the recogniser is exact — it accepts precisely the
    ids `idleThreadId` produces, so excluding what it accepts excludes the idle
    threads and nothing else. -/
theorem isIdleThreadId_iff (tid : SeLe4n.ThreadId) :
    isIdleThreadId tid = true ↔ ∃ c : CoreId, tid = idleThreadId c := by
  constructor
  · intro h
    unfold isIdleThreadId SeLe4n.ThreadId.toNat at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨⟨tid.val - idleThreadIdBase, by omega⟩, ?_⟩
    apply SeLe4n.ThreadId.ext
    rw [idleThreadId_val]
    show tid.val = idleThreadIdBase + (tid.val - idleThreadIdBase)
    omega
  · rintro ⟨c, rfl⟩
    exact isIdleThreadId_idleThreadId c

/-- **WS-RR RR5.13** (PR #889 review): is `oid` some core's idle **object** slot,
    its idle thread's or (WS-SX SX60.2) its idle context's?  For the boot
    validator: a platform config may not place an object at an idle slot, or the
    idle store would overwrite it. -/
noncomputable def isIdleObjId (oid : SeLe4n.ObjId) : Bool :=
  idleThreadIdBase ≤ oid.toNat && oid.toNat < idleThreadIdBase + 2 * SeLe4n.Kernel.Concurrency.numCores

/-- **WS-RR RR5.13**: every idle thread's object slot is recognised. -/
theorem isIdleObjId_idleThreadId_toObjId (c : CoreId) :
    isIdleObjId (idleThreadId c).toObjId = true := by
  have hc := c.isLt
  have hv : (idleThreadId c).toObjId.toNat = idleThreadIdBase + c.val := idleThreadId_val c
  simp only [isIdleObjId, hv, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- **WS-SX SX60.2**: every idle context's object slot is recognised. -/
theorem isIdleObjId_idleSchedContextId_toObjId (c : CoreId) :
    isIdleObjId (idleSchedContextId c).toObjId = true := by
  have hc := c.isLt
  have hv : (idleSchedContextId c).toObjId.toNat =
      idleThreadIdBase + SeLe4n.Kernel.Concurrency.numCores + c.val := idleSchedContextId_val c
  simp only [isIdleObjId, hv, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- **WS-SX SX60.2**: a slot outside the idle objects' range holds no idle
    thread. -/
theorem isIdleThreadId_false_of_isIdleObjId {oid : SeLe4n.ObjId} (h : isIdleObjId oid = false) :
    isIdleThreadId ⟨oid.word⟩ = false := by
  have e : (⟨oid.word⟩ : SeLe4n.ThreadId).toNat = oid.toNat := rfl
  simp only [isIdleObjId, isIdleThreadId, e, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    Nat.not_le, Nat.not_lt] at h ⊢
  omega

/-- The word one past the last idle thread's id. -/
@[inline] def idleThreadIdEndWord (_ : Unit := ()) : UInt32 :=
  0x7146 + SeLe4n.Kernel.Concurrency.numCores.toUInt32

/-- **WS-SX SX60.2**: the word one past the last idle object's id (the idle
    contexts follow the idle threads). -/
@[inline] def idleObjIdEndWord (_ : Unit := ()) : UInt32 :=
  0x7146 + 2 * SeLe4n.Kernel.Concurrency.numCores.toUInt32

theorem idleObjIdEndWord_toNat :
    (idleObjIdEndWord ()).toNat = idleThreadIdBase + 2 * SeLe4n.Kernel.Concurrency.numCores := by
  have h := SeLe4n.Kernel.Concurrency.twoNumCores_le_max
  unfold SeLe4n.Kernel.Concurrency.maxCoreCount at h
  have e : SeLe4n.Kernel.Concurrency.numCores.toUInt32.toNat = SeLe4n.Kernel.Concurrency.numCores :=
    UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)
  unfold idleObjIdEndWord idleThreadIdBase
  rw [UInt32.toNat_add, UInt32.toNat_mul, e]
  show (0x7146 + 2 % 2 ^ 32 * _ % 2 ^ 32) % 2 ^ 32 = _
  omega

theorem idleThreadIdEndWord_toNat :
    (idleThreadIdEndWord ()).toNat = idleThreadIdBase + SeLe4n.Kernel.Concurrency.numCores := by
  have h := SeLe4n.Kernel.Concurrency.numCores_le_max
  unfold SeLe4n.Kernel.Concurrency.maxCoreCount at h
  have e : SeLe4n.Kernel.Concurrency.numCores.toUInt32.toNat = SeLe4n.Kernel.Concurrency.numCores :=
    UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)
  unfold idleThreadIdEndWord idleThreadIdBase
  rw [UInt32.toNat_add, e]
  show (0x7146 + _) % 2 ^ 32 = _
  omega

/-- **The idle window**: the ids reserved for idle threads whatever the core
count, `[idleThreadIdBase, idleThreadIdBase + maxCoreCount)`.  A platform
configuration is checked against the window rather than against the booted
core count, so the check does not depend on the count the boot reads. -/
def isIdleWindowThreadId (tid : SeLe4n.ThreadId) : Bool :=
  0x7146 ≤ tid.word && tid.word < 0x8146

/-- The idle window over an object id (`isIdleWindowThreadId`). -/
def isIdleWindowObjId (oid : SeLe4n.ObjId) : Bool :=
  isIdleWindowThreadId (⟨oid.word⟩ : SeLe4n.ThreadId)

/-- Every idle thread's id lies in the idle window. -/
theorem isIdleWindowThreadId_of_isIdleThreadId {tid : SeLe4n.ThreadId}
    (h : isIdleThreadId tid = true) : isIdleWindowThreadId tid = true := by
  have hN := SeLe4n.Kernel.Concurrency.numCores_le_max
  unfold SeLe4n.Kernel.Concurrency.maxCoreCount at hN
  unfold isIdleThreadId SeLe4n.ThreadId.toNat idleThreadIdBase at h
  unfold isIdleWindowThreadId
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le,
    UInt32.lt_iff_toNat_lt, UInt32.reduceToNat] at h ⊢
  have hv : tid.val = tid.word.toNat := rfl
  rw [hv] at h
  generalize SeLe4n.Kernel.Concurrency.numCores = n at h hN
  omega

/-- An id outside the idle window names no idle thread. -/
theorem isIdleThreadId_false_of_window {tid : SeLe4n.ThreadId}
    (h : isIdleWindowThreadId tid = false) : isIdleThreadId tid = false := by
  cases hI : isIdleThreadId tid
  · rfl
  · rw [isIdleWindowThreadId_of_isIdleThreadId hI] at h; exact absurd h (by decide)

/-- An object id outside the idle window is no idle slot. -/
theorem isIdleObjId_false_of_window {oid : SeLe4n.ObjId}
    (h : isIdleWindowObjId oid = false) : isIdleObjId oid = false := by
  have hN : SeLe4n.Kernel.Concurrency.numCores = 4 := rfl
  unfold isIdleWindowObjId isIdleWindowThreadId at h
  unfold isIdleObjId SeLe4n.ObjId.toNat SeLe4n.ObjId.val idleThreadIdBase
  rw [hN]
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt32.le_iff_toNat_le,
    UInt32.lt_iff_toNat_lt, UInt32.reduceToNat, Nat.not_le, Nat.not_lt] at h ⊢
  omega

/-- `isIdleThreadId` over the id's word (two word comparisons; no number is
built). -/
def isIdleThreadIdImpl (tid : SeLe4n.ThreadId) : Bool :=
  0x7146 ≤ tid.word && tid.word < idleThreadIdEndWord ()

@[csimp] theorem isIdleThreadId_eq_impl : @isIdleThreadId = @isIdleThreadIdImpl := by
  funext tid
  have he := idleThreadIdEndWord_toNat
  simp only [isIdleThreadId, isIdleThreadIdImpl, SeLe4n.ThreadId.toNat, SeLe4n.ThreadId.val,
    UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt, he]
  rfl

/-- `isIdleObjId` over the id's word. -/
def isIdleObjIdImpl (oid : SeLe4n.ObjId) : Bool :=
  0x7146 ≤ oid.word && oid.word < idleObjIdEndWord ()

@[csimp] theorem isIdleObjId_eq_impl : @isIdleObjId = @isIdleObjIdImpl := by
  funext oid
  have he := idleObjIdEndWord_toNat
  simp only [isIdleObjId, isIdleObjIdImpl, SeLe4n.ObjId.toNat,
    SeLe4n.ObjId.val, UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt, he]
  rfl

/-- WS-ZA ZA6.32: **an object the kernel keeps for itself** — a per-core idle
    TCB, or an interrupt node (seL4's `irq_node` slots, which no capability in
    user space names: a line's binding is reached only through its handler
    capability, `seL4_IRQHandler_SetNotification`). -/
@[inline] def isReservedKernelObjId (oid : SeLe4n.ObjId) : Bool :=
  isIdleObjId oid || SeLe4n.Model.isIrqNodeObjId SeLe4n.InterruptLineSet.capacity oid

/-- `isReservedKernelObjId` over the id's word: the interrupt-node range
`[0x7006, 0x7006 + 320)` and the idle range `[0x7146, 0x7146 + numCores)` are
one contiguous run, tested by two word comparisons (no number is built). -/
def isReservedKernelObjIdImpl (oid : SeLe4n.ObjId) : Bool :=
  0x7006 ≤ oid.word && oid.word < idleObjIdEndWord ()

@[csimp] theorem isReservedKernelObjId_eq_impl :
    @isReservedKernelObjId = @isReservedKernelObjIdImpl := by
  funext oid
  have h := oid.word.toNat_lt
  have he := idleObjIdEndWord_toNat
  unfold isReservedKernelObjId isReservedKernelObjIdImpl isIdleObjId
    SeLe4n.Model.isIrqNodeObjId SeLe4n.Model.irqNodeIdBase
    SeLe4n.InterruptLineSet.capacity
    SeLe4n.ObjId.toNat SeLe4n.ObjId.val
  simp only [UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt, he]
  unfold idleThreadIdBase
  by_cases h1 : 0x7006 ≤ oid.word.toNat <;> by_cases h2 : oid.word.toNat < 0x7146 <;>
    by_cases h3 : oid.word.toNat < 0x7146 + 2 * SeLe4n.Kernel.Concurrency.numCores <;>
    simp_all <;> omega

/-- PR #889 review round 2: does `cap` name a **kernel-reserved object** —
    a per-core idle TCB or (WS-ZA ZA6.32) an interrupt node
    (`isReservedKernelObjId`), as the object itself or as a CNode to index
    into?
    seL4 has no capability to its idle thread at all; here the idle threads are
    ordinary objects in the store, so the reservation has to be decided
    wherever user authority names an object.  `syscallResolveCap` refuses such
    a capability (`syscallResolveCap_ok_not_reserved`), so no syscall can act on
    an idle TCB through a capability a boot CNode or a transfer happened to
    carry — a `.tcbSuspend` on one would remove the core's only guaranteed
    runnable thread — and `PlatformConfig.wellFormed` refuses a config that
    references one (`idleSlotsReserved`).  Total over `CapTarget`, so a new
    target kind must say where it stands. -/
noncomputable def capTargetsReservedKernelObject (cap : SeLe4n.Model.Capability) : Bool :=
  match cap.target with
  | .object oid => isReservedKernelObjId oid
  | .replyCap _ => false
  | .auditTrail _ => false
  | .schedControl _ => false
  | .irqControl _ => false
  | .irqHandler _ => false
  | .asidControl _ => false
  | .asidPool p => isReservedKernelObjId p

/-- `capTargetsReservedKernelObject` on a target's two words, out of line: a
caller passes no capability. -/
@[noinline] def targetReservedW (tag word : UInt64) : Bool :=
  (tag == 0 || tag == 7) && word < 0x100000000 && isReservedKernelObjId ⟨word.toUInt32⟩

/-- `capTargetsReservedKernelObject` as compiled. -/
@[inline] def capTargetsReservedKernelObjectImpl (cap : SeLe4n.Model.Capability) : Bool :=
  targetReservedW cap.targetTag cap.targetWord

@[csimp] theorem capTargetsReservedKernelObject_eq_impl :
    @capTargetsReservedKernelObject = @capTargetsReservedKernelObjectImpl := by
  funext cap
  unfold capTargetsReservedKernelObject capTargetsReservedKernelObjectImpl targetReservedW
    SeLe4n.Model.Capability.target SeLe4n.Model.CapTarget.ofTagWords
  have hF := cap.targetWord_fits
  by_cases h0 : cap.targetTag = 0
  · simp [h0, hF (Or.inl h0)]
  · by_cases h8 : cap.targetTag = 7
    · simp [h8, hF (Or.inr (Or.inr h8))]
    · simp only [h0, h8, ite_false, Bool.false_and,
        (by simp [h0, h8] : (cap.targetTag == 0 || cap.targetTag == 7) = false)]
      repeat' split
      all_goals first
        | rfl
        | next heq => repeat' split at heq
                      all_goals cases heq

/-- PR #889 review round 2: on an object capability the predicate is the idle
    test of its target. -/
theorem capTargetsReservedKernelObject_object (oid : SeLe4n.ObjId)
    (rights : SeLe4n.Model.AccessRightSet) (badge : Option SeLe4n.Badge) :
    capTargetsReservedKernelObject (SeLe4n.Model.Capability.ofParts (.object oid) rights badge) =
      isReservedKernelObjId oid := by
  simp only [capTargetsReservedKernelObject, SeLe4n.Model.Capability.ofParts_target]

/-- WS-ZA ZA6.32: **no capability reaches an interrupt node** — a capability
    naming line `line`'s node is a reserved one, which the one resolution every invoked capability passes
    through refuses (`syscallResolveCap_ok_not_reserved`), the boot refuses in a
    configuration (`cnodeReferencesReservedIdleSlot`), and retype never creates
    (the carve's node-id refusal). -/
theorem capTargetsReservedKernelObject_irqNode (cap : SeLe4n.Model.Capability) {line : Nat}
    (hLine : line < SeLe4n.InterruptLineSet.capacity)
    (hNames : cap.target = .object (SeLe4n.Model.irqNodeId line)) :
    capTargetsReservedKernelObject cap = true := by
  have hN := SeLe4n.Model.isIrqNodeObjId_irqNodeId (count := SeLe4n.InterruptLineSet.capacity) hLine (by decide)
  simp [capTargetsReservedKernelObject, hNames, isReservedKernelObjId, hN]

/-- **WS-SX SX60.2**: a slot the recogniser rejects is no core's idle context
    slot. -/
theorem idleSchedContextId_toObjId_ne_of_not_isIdleObjId (oid : SeLe4n.ObjId)
    (h : isIdleObjId oid = false) (c : CoreId) : (idleSchedContextId c).toObjId ≠ oid := by
  intro hEq
  rw [← hEq, isIdleObjId_idleSchedContextId_toObjId] at h
  exact Bool.noConfusion h

/-- **WS-RR RR5.13**: a slot the recogniser rejects is no core's idle slot. -/
theorem idleThreadId_toObjId_ne_of_not_isIdleObjId (oid : SeLe4n.ObjId)
    (h : isIdleObjId oid = false) (c : CoreId) : (idleThreadId c).toObjId ≠ oid := by
  intro hEq
  rw [← hEq, isIdleObjId_idleThreadId_toObjId] at h
  exact Bool.noConfusion h

-- ============================================================================
-- The per-core idle TCB — its dispatched and its stored form (SM4.G / SM5.E.2;
-- moved here from `Platform.Boot` at v0.35.68, when the boot's idle install
-- became the kernel model's own store)
-- ============================================================================

/-- **WS-SM SM4.G** (plan §3.7) / **WS-SM SM5.E.2** (plan §3.5): the per-core
    idle thread control block.

    Idle threads are the lowest-priority threads each core runs when nothing
    else is runnable.  Fields: `priority := ⟨0⟩` (lowest, so any runnable user
    thread always outranks idle — idle never starves a higher-priority thread),
    `domain := ⟨0⟩` (the boot active domain, so `currentThreadInActiveDomain`
    holds when the idle thread is current), `threadState := .Running` (it is the
    running thread when scheduled), `tid := idleThreadId c` (the per-core
    identity), and — **SM5.E.2** — `cpuAffinity := some c`: the idle thread is
    **pinned to its own core**.

    The affinity binding is the SM5.E.2 improvement.  `createIdleThread`
    predates `TCB.cpuAffinity` (which landed at SM5.B.4); now that the field
    exists, binding the idle thread to `some c` is what makes
    `idleThread_core_locality`
    (`Scheduler/Operations/PerCoreIdle.lean`) a *substantive* theorem rather
    than a frame fact: a thread bound to `some c` is not admitted onto any other
    core `c' ≠ c` (`affinityAdmitsCore`), so core `c`'s idle thread can never
    appear on core `c'`'s run queue.  `cspaceRoot` / `vspaceRoot` are
    `ObjId.sentinel`: an idle thread runs in kernel context and holds no
    capabilities, so it has no CSpace/VSpace root (this is semantically
    faithful, and the scheduler invariants never read these fields).  All other
    fields take their structure defaults.

    This is the *dispatched* form: SM4.G's `installIdleThread`
    (`Platform.Boot`) points a core's current slot at it.  The production boot
    stores the *enqueued* form, `readyIdleThread`, below. -/
def createIdleThread (c : CoreId) : SeLe4n.Model.TCB :=
  { tid          := idleThreadId c
    priority     := ⟨0⟩
    domain       := ⟨0⟩
    spaceCaps := .ofVector (SeLe4n.Model.TCB.spaceCellsOf SeLe4n.ObjId.sentinel SeLe4n.ObjId.sentinel)
    ipcBuffer    := default
    threadState  := .Running
    cpuAffinity  := some c
    scBindingScCode := (idleSchedContextId c).word }

/-- **WS-RR RR5.11** (PR #889 review): the idle TCB as it is **stored** at boot —
    `createIdleThread c` with `threadState := .Ready`.

    `createIdleThread` is the *dispatched* form: SM4.G's `installIdleThread`
    points a core's current slot at it, so `.Running` is the state the
    classification infers for it (`inferThreadState`: current on some core).  The
    kernel model's idle store (`storeIdleThreadOnCore`) — and through it the
    production boot (`Platform.Boot.storeIdleThread`) — dispatches nothing and
    queues nothing (seL4 never queues an idle thread), and the classification
    infers `.Ready` for an idle thread its core is not running.  Storing the
    dispatched form at boot made every successful production boot
    violate `threadStateConsistent` on every core, which the harness never saw
    because `assertStateInvariantsFor` syncs the field before it checks it.  The
    stored field now says what the state says
    (`Platform.Boot.bootFromPlatformCheckedWithIdleThreads_idle_threadState`).

    Every other field is `createIdleThread`'s, so the store-side theorems that
    read priority, domain, affinity or id go through by `rfl` exactly as before. -/
def readyIdleThread (c : CoreId) : SeLe4n.Model.TCB :=
  { createIdleThread c with threadState := .Ready }

/-- WS-SM SM5.E.5 (plan §3.5, Theorem `idleThread_priority_zero`): the idle
    thread is priority `⟨0⟩` — the lowest schedulable priority.  Consequence: a
    runnable user thread (priority `> 0`, or even `0` with an earlier FIFO
    position) is never displaced by idle; idle is only selected when no
    higher-priority thread is eligible.  `rfl` from `createIdleThread`. -/
@[simp] theorem idleThread_priority_zero (c : CoreId) :
    (createIdleThread c).priority = ⟨0⟩ := rfl

/-- WS-SM SM5.E.5: the idle thread is in scheduling domain `⟨0⟩` (the boot
    active domain).  So when core `c`'s active domain is the boot domain (the RPi5
    v1.0.0 single-domain case, where `domainSchedule = []`), the idle thread is
    in-domain and hence an eligible selection candidate. -/
@[simp] theorem createIdleThread_domain_zero (c : CoreId) :
    (createIdleThread c).domain = ⟨0⟩ := rfl

/-- WS-SM SM5.E.2 (plan §3.5): the idle thread for core `c` is pinned to core
    `c` via `cpuAffinity = some c`.  This is the field that makes
    `idleThread_core_locality` substantive — `affinityAdmitsCore (createIdleThread
    c) c' = (c == c')`, so idle `c` is not admitted on any `c' ≠ c`. -/
@[simp] theorem createIdleThread_cpuAffinity (c : CoreId) :
    (createIdleThread c).cpuAffinity = some c := rfl

/-- WS-SM SM5.E.1: the idle thread's id is `idleThreadId c`. -/
@[simp] theorem createIdleThread_tid (c : CoreId) :
    (createIdleThread c).tid = idleThreadId c := rfl

/-- **WS-RR RR5.11** (PR #889 review): the **stored** idle TCB has
    `createIdleThread`'s priority, domain, affinity and id; only `threadState`
    differs (`.Ready`, `readyIdleThread_threadState`), because an idle thread in
    no current slot is what `inferThreadState` classifies `.Ready`.  Each is
    `rfl`, so every store-side theorem reads the
    field through these exactly as it read `createIdleThread`'s before. -/
@[simp] theorem readyIdleThread_priority (c : CoreId) :
    (readyIdleThread c).priority = ⟨0⟩ := rfl

@[simp] theorem readyIdleThread_domain (c : CoreId) :
    (readyIdleThread c).domain = ⟨0⟩ := rfl

@[simp] theorem readyIdleThread_cpuAffinity (c : CoreId) :
    (readyIdleThread c).cpuAffinity = some c := rfl

@[simp] theorem readyIdleThread_tid (c : CoreId) :
    (readyIdleThread c).tid = idleThreadId c := rfl

/-- **WS-RR RR5.11**: the stored idle TCB's state is `.Ready` — the fact the
    boot's consistency theorem rewrites with. -/
@[simp] theorem readyIdleThread_threadState (c : CoreId) :
    (readyIdleThread c).threadState = .Ready := rfl

/-- **WS-RR RR5.11**: the stored form differs from the dispatched form in the
    one field the state determines — the negative pin, so the two cannot silently
    collapse into one. -/
theorem readyIdleThread_ne_createIdleThread (c : CoreId) :
    readyIdleThread c ≠ createIdleThread c := by
  intro h
  have hState : SeLe4n.Model.ThreadState.Ready = SeLe4n.Model.ThreadState.Running :=
    congrArg SeLe4n.Model.TCB.threadState h
  cases hState

end SeLe4n.Kernel
