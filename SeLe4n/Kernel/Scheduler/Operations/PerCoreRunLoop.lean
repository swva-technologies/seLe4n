-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Scheduler.Operations.PerCoreTimerTick

/-!
# WS-SM SM5.I — Per-core run-loop steps (the verified driver cores)

The pure, verified decision cores the per-core kernel entries run against live
kernel state.  Two pieces live here:

* the timer-tick driver core's clock advance (`tickClockedState`); the step
  itself, `perCoreTimerTickTimeoutStep`, runs the tick with seL4-MCS's timeout
  fault and so lives beside that fault's delivery
  (`IPC/CrossCore/TimeoutTick.lean`, WS-SX SX69.1), driven by
  `Kernel.perCoreTimerTickEntry` (the `@[export lean_per_core_timer_tick]` seam
  the Rust CNTP ISR resolves).
* **`perCoreRescheduleStep`** — the `.reschedule`-SGI-receiver driver core
  (`Kernel.perCoreRescheduleEntry`, the `@[export lean_per_core_reschedule]` seam
  the Rust reschedule SGI handler resolves; also the body of the secondary-core
  bring-up entry `Kernel.secondaryKernelMain` — bring-up **is** the core's first
  reschedule).  It runs the **verified** `Kernel.handleRescheduleSgiOnCore`
  transition (SM5.C.5: budget-aware re-choose, preempt only when the candidate
  has a strictly higher priority than the current thread) and commits its result.  It emits no
  SGIs: a local dispatch wakes nothing remote.

This module holds the pure steps + their correctness theorems so each `BaseIO`
entry is a thin, side-effecting shell over a verified core (the SM5.F dispatch
pattern: pure decision core proven sound, `BaseIO` shell inert on the no-SGI
path).

## Fail-closed contract

Both steps decode the `UInt64` core id fail-closed: an out-of-range id
(`≥ numCores`) leaves the kernel state **unchanged** and, for the tick, raises
no flag.  Neither transition refuses on a valid core: the tick is total as
seL4's `timerTick` is (WS-ZA ZA6.2 — a current thread the store does not hold,
or a bound context it does not hold, is charged nothing), and the reschedule's
handler is its state form (`handleRescheduleSgiOnCore_eq_state`).  The Rust ISR
has already recorded the per-core tick and re-armed the per-core comparator (or
EOI'd the SGI) before calling in, so the out-of-range no-op still services the
interrupt.

## Runtime lock discipline

Each step runs under a kernel-entry lock, making its read-transition-commit
atomic against other cores.  **That lock is live as of SM5.I (v0.32.142)**:
`rust/sele4n-hal/src/kernel_entry.rs` holds it across every kernel entry that
commits state, which is what `IO.Ref.modifyGet` cannot supply on its own — it is
a read then a write, not a cross-core atomic, so without the bracket a tick
racing a syscall commit loses one transition whole (see
`Platform.FFI.modifyGetKernelState`).

It is held by the entry wrapper rather than by the trap handler itself, which is
the same exclusion at a slightly different seam: the per-core IRQ handler
(`trap.rs::handle_irq_per_core`) routes the timer PPI to
`timer::per_core_timer_tick_isr` and the `.reschedule` SGI to
`trap.rs::reschedule_sgi_handler`, and each ISR's bracket is immediately inside
it around its Lean call.  Until v0.32.142 this paragraph described the lock as
owed, and SMP was off by default for that reason; with the lock live the default
returns to decision #7's `smp_enabled: true`.  The finer-grained
`timerTickOnCoreLockSet` (SM5.D.3) cross-domain footprint over `LockKey`
(object-store ⊕ run-queue ⊕ replenish-queue write locks, ascending per plan §4.4 —
`timerTickOnCoreLockSet_pairwise_le`) certifies the 2PL acquisition order a future
per-object-locked migration consumes; the `LockKey`-level `withLockSet` bracket
itself is the SM3.C combinator's cross-domain extension (tracked).

## Build reachability

Staged via `SeLe4n/Platform/Staged.lean`; `Kernel.perCoreTimerTickEntry`,
`Kernel.perCoreRescheduleEntry` and `Kernel.secondaryKernelMain` consume it and
are themselves staged (the `@[export]` seams).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (numCores CoreId SgiKind bootCoreId)

/-- **WS-SM SM5.I** (single-authority clock): the boot-core-conditional machine
clock advance the run-loop step applies before the tick transition reads
`machine.timer`.  Exactly one core — the boot core — advances the shared clock,
once per tick; every other core's step reads the clock the boot core last
committed.  Factored as a named state function so the step's theorems can
frame it (`tickClockedState_objects`) and so the SGI/commit statements name
the state the tick actually ran against. -/
def tickClockedState (st : SystemState) (c : CoreId) : SystemState :=
  if c = bootCoreId then { st with machine := tick st.machine } else st

/-- **WS-SM SM5.I**: the clock advance never touches the object store. -/
@[simp] theorem tickClockedState_objects (st : SystemState) (c : CoreId) :
    (tickClockedState st c).objects = st.objects := by
  unfold tickClockedState; split <;> rfl

/-- The clock advance writes no ASID pool slot. -/
@[simp] theorem tickClockedState_asidPools (st : SystemState) (c : CoreId) :
    (tickClockedState st c).asidPools = st.asidPools := by
  unfold tickClockedState; split <;> rfl

/-- **WS-SM SM5.I**: the clock advance never touches the scheduler state. -/
@[simp] theorem tickClockedState_scheduler (st : SystemState) (c : CoreId) :
    (tickClockedState st c).scheduler = st.scheduler := by
  unfold tickClockedState; split <;> rfl

/-- **WS-SM SM5.I**: on the boot core the clock advances by exactly one. -/
theorem tickClockedState_bootCore_timer (st : SystemState) :
    (tickClockedState st bootCoreId).machine.timer = timeAdd st.machine.timer 1 := by
  unfold tickClockedState; rw [ite_eq_left rfl]; exact tick_timer_succ st.machine

/-- **WS-SM SM5.I**: on a non-boot core the clock is untouched (the
single-authority rule: only the boot core advances the shared clock). -/
theorem tickClockedState_nonBoot (st : SystemState) (c : CoreId)
    (hc : c ≠ bootCoreId) : tickClockedState st c = st := by
  unfold tickClockedState; rw [ite_eq_right hc]

/-- **WS-SM SM5.C.5** (the reschedule run-loop step): drive the verified
`.reschedule` SGI handler on core `coreId` against state `st`, returning the
post-handler state.  Fail-closed (see the module docstring): an out-of-range core
id or a `handleRescheduleSgiOnCore` error yields `st` unchanged.

The same step is the secondary-core bring-up semantics
(`Kernel.secondaryKernelMain`): a freshly-onlined core has
`currentOnCore c = none`, so `candidateOutranksCurrentOnCore` admits any
budget-eligible candidate and the handler dispatches the highest-priority
runnable thread — the core's idle thread when nothing else is enqueued
(`idleThreadId c` sits in core `c`'s run queue at priority 0 on the
idle-installing boot path) — or is the identity when the run queue is empty.
Bring-up is therefore literally the core's first reschedule, and its correctness
is the SM5.C.5 theorem set, not a bespoke bring-up proof. -/
noncomputable def perCoreRescheduleStep (st : SystemState) (coreId : UInt64) : SystemState :=
  if h : coreId.toNat < numCores then
    match handleRescheduleSgiOnCore st ⟨coreId.toNat, h⟩ with
    | .ok st' => st'
    | .error _ => st
  else st

/-- A core id word below the core count, as its index: the word is compared
as a word and narrowed before it becomes a number, so no conversion of a full
machine word to a `Nat` is compiled (`coreOfWordLt_val`). -/
@[inline] def coreOfWordLt (coreId : UInt64) (h : coreId < Concurrency.coreCountWord ()) : CoreId :=
  ⟨coreId.toUInt32.toNat, by
    have h4 : coreId.toNat < numCores := (Concurrency.lt_coreCountWord_iff coreId).mp h
    have hWord := Concurrency.numCores_lt_word32
    have : coreId.toUInt32.toNat = coreId.toNat := by
      rw [UInt64.toNat_toUInt32]; omega
    omega⟩

theorem coreOfWordLt_val (coreId : UInt64) (h : coreId < Concurrency.coreCountWord ()) :
    (coreOfWordLt coreId h).val = coreId.toNat := by
  have h4 : coreId.toNat < numCores := (Concurrency.lt_coreCountWord_iff coreId).mp h
  have hWord := Concurrency.numCores_lt_word32
  show coreId.toUInt32.toNat = coreId.toNat
  rw [UInt64.toNat_toUInt32]; omega

/-- **WS-ZA ZA6.1**: the compiled `perCoreRescheduleStep`: the handler's state
form (`handleRescheduleOnCoreState`), which never refuses, so nothing keeps the
pre-state for a refusal and the step writes the state in place.  The core id is
checked and narrowed as a word (`coreOfWordLt`). -/
def perCoreRescheduleStepImpl (st : SystemState) (coreId : UInt64) : SystemState :=
  if h : coreId < Concurrency.coreCountWord () then handleRescheduleOnCoreState st (coreOfWordLt coreId h)
  else st

@[csimp] theorem perCoreRescheduleStep_eq_impl :
    @perCoreRescheduleStep = @perCoreRescheduleStepImpl := by
  funext st coreId
  unfold perCoreRescheduleStep perCoreRescheduleStepImpl
  have hIff : coreId.toNat < numCores ↔ coreId < Concurrency.coreCountWord () :=
    (Concurrency.lt_coreCountWord_iff coreId).symm
  by_cases h : coreId < Concurrency.coreCountWord ()
  · rw [dite_eq_left (hIff.mpr h), dite_eq_left h, handleRescheduleSgiOnCore_eq_state]
    show handleRescheduleOnCoreState st _ = _
    congr 1
    exact Fin.ext (coreOfWordLt_val coreId h).symm
  · rw [dite_eq_right (fun e => h (hIff.mp e)), dite_eq_right h]

/-- **WS-SM SM5.C.5**: an out-of-range core id is a no-op (state unchanged). -/
theorem perCoreRescheduleStep_invalid_core (st : SystemState) (coreId : UInt64)
    (h : ¬ coreId.toNat < numCores) :
    perCoreRescheduleStep st coreId = st := by
  unfold perCoreRescheduleStep; rw [dite_eq_right h]

/-- **WS-SM SM5.C.5**: on a valid core, a successful reschedule is committed
verbatim. -/
theorem perCoreRescheduleStep_ok (st : SystemState) (coreId : UInt64)
    (h : coreId.toNat < numCores) (st' : SystemState)
    (hok : handleRescheduleSgiOnCore st ⟨coreId.toNat, h⟩ = .ok st') :
    perCoreRescheduleStep st coreId = st' := by
  unfold perCoreRescheduleStep; rw [dite_eq_left h, hok]

/-- **WS-SM SM5.C.5**: on a valid core, a reschedule error is a no-op (the Rust
handler has already EOI'd the SGI; the error short-circuits before any state
write). -/
theorem perCoreRescheduleStep_error (st : SystemState) (coreId : UInt64)
    (h : coreId.toNat < numCores) (e : KernelError)
    (herr : handleRescheduleSgiOnCore st ⟨coreId.toNat, h⟩ = .error e) :
    perCoreRescheduleStep st coreId = st := by
  unfold perCoreRescheduleStep; rw [dite_eq_left h, herr]

/-- **WS-SM SM5.C.5** (soundness): the reschedule step preserves the object-store
invariant `invExt` — unconditionally, on every path.  The success path lifts
`handleRescheduleSgiOnCore_preserves_objects_invExt`; the failure / out-of-range
paths return `st` unchanged. -/
theorem perCoreRescheduleStep_preserves_objects_invExt (st : SystemState)
    (coreId : UInt64) (hInv : st.objects.invExt) :
    (perCoreRescheduleStep st coreId).objects.invExt := by
  by_cases h : coreId.toNat < numCores
  · cases hR : handleRescheduleSgiOnCore st ⟨coreId.toNat, h⟩ with
    | error e => rw [perCoreRescheduleStep_error st coreId h e hR]; exact hInv
    | ok st' =>
        rw [perCoreRescheduleStep_ok st coreId h st' hR]
        exact handleRescheduleSgiOnCore_preserves_objects_invExt st _ st' hInv hR
  · rw [perCoreRescheduleStep_invalid_core st coreId h]; exact hInv

/-- **WS-SM SM5.C.5** (the substantive bring-up / dispatch witness): on a valid
core, when the budget-aware re-choose selects `tid` and `tid` outranks the
current thread (vacuously true at secondary bring-up, where
`currentOnCore c = none`), the committed state runs `tid` on that core.  This is
the scheduler-entry correctness witness the SM1.C.6 placeholder marker promised:
the entry does not merely return — it establishes `currentOnCore`. -/
theorem perCoreRescheduleStep_switches_current (st : SystemState)
    (coreId : UInt64) (h : coreId.toNat < numCores) (tid : SeLe4n.ThreadId)
    (st' : SystemState)
    (hc : chooseThreadEffectiveOnCore st ⟨coreId.toNat, h⟩ = .ok (some tid))
    (hout : candidateOutranksCurrentOnCore st ⟨coreId.toNat, h⟩ tid = true)
    (hSwOk : ∃ sSw, switchToThreadOnCore st ⟨coreId.toNat, h⟩ tid = .ok sSw)
    (hok : handleRescheduleSgiOnCore st ⟨coreId.toNat, h⟩ = .ok st') :
    (perCoreRescheduleStep st coreId).scheduler.currentOnCore ⟨coreId.toNat, h⟩
      = some tid := by
  rw [perCoreRescheduleStep_ok st coreId h st' hok]
  exact handleRescheduleSgiOnCore_switches_current st _ tid st' hc hout hSwOk hok

end SeLe4n.Kernel
