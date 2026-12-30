-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

/-!
# Exception levels, and the timer line each one is served by

The AArch64 exception levels the kernel's model distinguishes, the two-bit
level field the architecture writes them as (`CurrentEL[3:2]`, `SPSR.M[3:2]`),
and the one fact that depends on the level the kernel runs at: which interrupt
line its timer raises.

## Where the kernel runs

`boot.S` (WS-VZ VZ1.4) runs the kernel at EL2 as the host when the firmware
enters at EL2 on a core with the Virtualization Host Extensions
(`ID_AA64MMFR1_EL1.VH`), and at EL1 otherwise: on an EL1 entry, and on an EL2
entry without them, where it drops to EL1 as it always did.
`kernelLevelOf` states that choice.

## The timer's line

The kernel programs its timer through the `cntp_*` registers.  At EL1 they are
the EL1 physical timer, INTID 30; at EL2 with `HCR_EL2.E2H` set they are
redirected to the EL2 physical timer, INTID 26 (ARM ARM D11.2.4, and the Arm
Base System Architecture's PPI assignment).  `timerInterruptLineOfField` is the
one owner of both numbers: the HAL calls it through its export, at every
interrupt, on a core that may not have initialized Lean yet, so it takes and
returns words alone and reads no constant (`tests/BootTranslationAudit.lean`
refuses anything else, failing closed).  The model's `timerInterruptLine` is
the same function.
-/

namespace SeLe4n.Kernel.Architecture

/-- AG3-F / WS-VZ VZ1.3: an AArch64 exception level the kernel's model
distinguishes — EL0 (user), EL1 (the kernel without the host extensions) and
EL2 (the kernel as the host, `HCR_EL2.{E2H,TGE} = {1,1}`).  EL3 is the secure
monitor's: the kernel never runs there and `boot.S` halts on an EL3 entry. -/
inductive ExceptionLevel where
  | el0
  | el1
  | el2

/-- Compared only by proofs and specifications: the compiled kernel asks the
level field (`timerInterruptLineOfField`), never this instance, so it is kept
out of the image. -/
noncomputable instance : DecidableEq ExceptionLevel := fun a b =>
  match a, b with
  | .el0, .el0 | .el1, .el1 | .el2, .el2 => isTrue rfl
  | .el0, .el1 | .el0, .el2 | .el1, .el0 | .el1, .el2 | .el2, .el0 | .el2, .el1 =>
    isFalse (by intro h; cases h)

/-- The two-bit field the architecture writes a level as: `CurrentEL[3:2]` and
`SPSR_ELx.M[3:2]`. -/
noncomputable def ExceptionLevel.field : ExceptionLevel → UInt64
  | .el0 => 0
  | .el1 => 1
  | .el2 => 2

/-- The level a field names, if it names one the model has: `3` (EL3) is
none. -/
noncomputable def ExceptionLevel.ofField? (f : UInt64) : Option ExceptionLevel :=
  if f &&& 3 = 0 then some .el0
  else if f &&& 3 = 1 then some .el1
  else if f &&& 3 = 2 then some .el2
  else none

/-- Each level reads back from its own field. -/
theorem ExceptionLevel.ofField?_field (l : ExceptionLevel) : ExceptionLevel.ofField? l.field = some l := by
  cases l <;> decide

/-- WS-VZ VZ1.3: **the level the kernel runs at**, from the level the firmware
entered at and whether the core has the Virtualization Host Extensions — the
choice `boot.S`'s entry routine makes: stay at EL2 as the host when both hold,
run at EL1 otherwise. -/
noncomputable def kernelLevelOf (entry : ExceptionLevel) (hostExtensions : Bool) : ExceptionLevel :=
  if entry = .el2 ∧ hostExtensions = true then .el2 else .el1

/-- The kernel never runs at EL0. -/
theorem kernelLevelOf_ne_el0 (entry : ExceptionLevel) (vh : Bool) : kernelLevelOf entry vh ≠ .el0 := by
  unfold kernelLevelOf; split <;> simp

/-- An EL1 entry runs the kernel at EL1, whatever the core supports. -/
theorem kernelLevelOf_el1 (vh : Bool) : kernelLevelOf .el1 vh = .el1 := by
  simp [kernelLevelOf]

/-- An EL2 entry stays at EL2 exactly when the core has the host extensions. -/
theorem kernelLevelOf_el2 (vh : Bool) :
    kernelLevelOf .el2 vh = if vh then .el2 else .el1 := by
  cases vh <;> simp [kernelLevelOf]

/-- **The timer's interrupt line, by the level field the HAL reads off
`CurrentEL`**: 26 (the EL2 physical timer the `cntp_*` names reach under
`E2H`) at EL2, 30 (the EL1 physical timer) otherwise.  The HAL's seam: a word
in, a word out, no constant, no allocation. -/
@[export lean_timer_interrupt_line]
def timerInterruptLineOfField (field : UInt64) : UInt64 :=
  if field == 2 then 26 else 30

/-- WS-VZ VZ1.3: **the level the kernel runs at, from the `CurrentEL` word**
read once `boot.S` has chosen it (`AArch64.readCurrentLevel`): EL2 when the
level field (bits [3:2]) reads 2, EL1 otherwise.  The kernel runs at no other
level, so the read is EL1 or EL2; after an EL2 entry on a core without the host
extensions it is EL1, the level the drop left the core at, not the entry
level. -/
@[inline] def ExceptionLevel.ofRunningLevelWord (word : UInt64) : ExceptionLevel :=
  if (word >>> 2) &&& 3 == 2 then .el2 else .el1

/-- The timer's interrupt line at a level the kernel can run at. -/
noncomputable def timerInterruptLine (l : ExceptionLevel) : UInt64 :=
  timerInterruptLineOfField l.field

theorem timerInterruptLine_el1 : timerInterruptLine .el1 = 30 := by decide

theorem timerInterruptLine_el2 : timerInterruptLine .el2 = 26 := by decide

/-- The timer's line is a private peripheral interrupt (INTIDs 16–31) at every
level: each core has its own. -/
theorem timerInterruptLine_ppi (l : ExceptionLevel) :
    16 ≤ (timerInterruptLine l).toNat ∧ (timerInterruptLine l).toNat < 32 := by
  cases l <;> decide

/-- WS-VZ VZ1.3: **the timer line the model takes at the recorded level is
the line the HAL takes**: for every `CurrentEL` word, the line at the level
`ofRunningLevelWord` records is `timerInterruptLineOfField` of the word's level
field, the export the HAL calls with that field
(`rust/sele4n-hal/src/gic.rs`, `timer_interrupt_line`). -/
theorem timerInterruptLine_ofRunningLevelWord (word : UInt64) :
    timerInterruptLine (ExceptionLevel.ofRunningLevelWord word) =
      timerInterruptLineOfField ((word >>> 2) &&& 3) := by
  unfold ExceptionLevel.ofRunningLevelWord timerInterruptLine timerInterruptLineOfField
  split <;> simp_all [ExceptionLevel.field]

end SeLe4n.Kernel.Architecture
