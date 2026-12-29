-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Machine

/-!
# A thread's registers in seL4's order (WS-SX SX74.1)

seL4's `seL4_UserContext` on AArch64 (17.0.0, `registerset.c`) lists a thread's
registers in two runs: the **frame registers** (`frameRegisters`, seventeen) —
`FaultIP`, `SP_EL0`, `SPSR_EL1`, `x0`–`x8`, `x16`, `x17`, `x18`, `x29`, `x30` —
then the **general-purpose registers** (`gpRegisters`, nineteen) — `x9`–`x15`,
`x19`–`x28`, `TPIDR_EL0`, `TPIDRRO_EL0`.  `ReadRegisters`, `WriteRegisters`
and `CopyRegisters` move registers in that order, so user register `i` is a
fixed word of the saved context (`userRegisterWord`).

The user's program counter is `FaultIP` (word 35), never `ELR_EL1` (word 32):
a write sets `FaultIP` and then the program counter from it (seL4's
`setNextPC(getRestartPC(thread))`), so the thread resumes at the address
written.  A written `SPSR_EL1` keeps its condition flags only
(`sanitiseUserPstate`, seL4's `sanitiseRegister`, the HAL's
`sanitise_user_spsr`), so no write can move a thread out of EL0.
-/

namespace SeLe4n.Kernel.Architecture.UserContext

open SeLe4n.Kernel.Architecture (contextWordCount trapFramePstateWord)

/-- seL4's `n_frameRegisters` on AArch64. -/
def frameRegisterCount : Nat := 17

/-- seL4's `n_gpRegisters` on AArch64. -/
def gpRegisterCount : Nat := 19

/-- The registers a `seL4_UserContext` holds: `n_frameRegisters +
n_gpRegisters`. -/
def userRegisterCount : Nat := frameRegisterCount + gpRegisterCount

/-- **The saved-context word user register `i` is** (seL4's `frameRegisters`
then `gpRegisters`); `i` past the last names no register (`none`). -/
def userRegisterWord? (i : Nat) : Option Nat :=
  match i with
  | 0 => some 35 | 1 => some 31 | 2 => some 33
  | 3 => some 0 | 4 => some 1 | 5 => some 2 | 6 => some 3 | 7 => some 4
  | 8 => some 5 | 9 => some 6 | 10 => some 7 | 11 => some 8
  | 12 => some 16 | 13 => some 17 | 14 => some 18 | 15 => some 29 | 16 => some 30
  | 17 => some 9 | 18 => some 10 | 19 => some 11 | 20 => some 12 | 21 => some 13
  | 22 => some 14 | 23 => some 15
  | 24 => some 19 | 25 => some 20 | 26 => some 21 | 27 => some 22 | 28 => some 23
  | 29 => some 24 | 30 => some 25 | 31 => some 26 | 32 => some 27 | 33 => some 28
  | 34 => some 34 | 35 => some 36
  | _ => none

/-- **The user register a saved-context word is**, the inverse of
`userRegisterWord?`; `ELR_EL1` (word 32), which seL4's context keeps as
`NextIP` and no user register names, is `none`. -/
def userRegisterOfWord? (k : Nat) : Option Nat :=
  match k with
  | 35 => some 0 | 31 => some 1 | 33 => some 2
  | 0 => some 3 | 1 => some 4 | 2 => some 5 | 3 => some 6 | 4 => some 7
  | 5 => some 8 | 6 => some 9 | 7 => some 10 | 8 => some 11
  | 16 => some 12 | 17 => some 13 | 18 => some 14 | 29 => some 15 | 30 => some 16
  | 9 => some 17 | 10 => some 18 | 11 => some 19 | 12 => some 20 | 13 => some 21
  | 14 => some 22 | 15 => some 23
  | 19 => some 24 | 20 => some 25 | 21 => some 26 | 22 => some 27 | 23 => some 28
  | 24 => some 29 | 25 => some 30 | 26 => some 31 | 27 => some 32 | 28 => some 33
  | 34 => some 34 | 36 => some 35
  | _ => none

/-- Every user register is a word of the context, and that word is that
register. -/
theorem userRegisterOfWord?_userRegisterWord? (i : Nat) (h : i < userRegisterCount) :
    ∃ k, userRegisterWord? i = some k ∧ k < contextWordCount ∧
      userRegisterOfWord? k = some i := by
  unfold userRegisterCount frameRegisterCount gpRegisterCount at h
  unfold contextWordCount
  match i, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _
  | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _
  | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _
  | 31, _ | 32, _ | 33, _ | 34, _ | 35, _ => exact ⟨_, rfl, by decide, rfl⟩
  | n + 36, h => exact absurd h (by omega)

/-- Every word of the context but `ELR_EL1` is a user register, and only
those. -/
theorem userRegisterWord?_userRegisterOfWord? (k i : Nat) (h : userRegisterOfWord? k = some i) :
    i < userRegisterCount ∧ userRegisterWord? i = some k := by
  unfold userRegisterCount frameRegisterCount gpRegisterCount
  unfold userRegisterOfWord? at h
  split at h <;> first | (cases h; exact ⟨by decide, rfl⟩) | cases h

/-- **The `SPSR_EL1` a write may leave in a thread's context**: the condition
flags of the value written and nothing else, so the thread resumes at EL0t with
every exception unmasked — seL4's `sanitiseRegister` for `SPSR_EL1`, at the
mask the HAL's `sanitise_user_spsr` applies on every user resume (the HAL
keeps no `PMODE_FIRQ`: this kernel takes no FIQ). -/
@[inline] def sanitiseUserPstate (v : UInt64) : UInt64 :=
  v &&& 0xF000_0000

/-- Sanitising twice is sanitising once. -/
theorem sanitiseUserPstate_idem (v : UInt64) :
    sanitiseUserPstate (sanitiseUserPstate v) = sanitiseUserPstate v := by
  unfold sanitiseUserPstate
  rw [UInt64.and_assoc, UInt64.and_self]

/-- **User register `i` of a context** (`0` past the last). -/
@[inline] def userRegister (rf : SeLe4n.RegisterFile) (i : Nat) : UInt64 :=
  match userRegisterWord? i with
  | some k => rf.word k
  | none => 0

/-- **A context with its first `n` user registers replaced by `vals`** — seL4's
`setRegister(dest, r, sanitiseRegister(r, v, archInfo))` for each, with
`SPSR_EL1` sanitised — and then **its program counter set to its restart PC**
(`setNextPC(getRestartPC(dest))`), so the thread resumes at the `FaultIP`
written.  `ELR_EL1` is written only by that last step. -/
def writeUserRegisters (rf : SeLe4n.RegisterFile) (n : Nat) (vals : Nat → UInt64) :
    SeLe4n.RegisterFile :=
  let rf' := SeLe4n.RegisterFile.ofWords fun k =>
    match userRegisterOfWord? k with
    | some i =>
      if i < n then (if k = trapFramePstateWord then sanitiseUserPstate (vals i) else vals i)
      else rf.word k
    | none => rf.word k
  { rf' with pc := rf'.faultIp }

/-- **seL4's `CopyRegisters` on contexts**: the frame registers of `src` into
`dest` when `frame` holds, then `dest`'s program counter set to its restart
PC; the general-purpose registers when `integer` holds.  seL4 copies words
it reads from a context, which hold no unsanitised `SPSR_EL1`, so the copy
applies no mask beyond the source's own. -/
def copyUserRegisters (src dest : SeLe4n.RegisterFile) (frame integer : Bool) :
    SeLe4n.RegisterFile :=
  let rf' := SeLe4n.RegisterFile.ofWords fun k =>
    match userRegisterOfWord? k with
    | some i =>
      if (frame && decide (i < frameRegisterCount)) ||
          (integer && decide (frameRegisterCount ≤ i)) then src.word k
      else dest.word k
    | none => dest.word k
  if frame then { rf' with pc := rf'.faultIp } else rf'

/-- **seL4's `updateRestartPC`** (`suspend` of a running thread): the restart PC
becomes the program counter, so a later restart resumes the thread where it
was rather than re-issuing the system call it last made. -/
@[inline] def updateRestartPc (rf : SeLe4n.RegisterFile) : SeLe4n.RegisterFile :=
  { rf with faultIp := rf.pc }

end SeLe4n.Kernel.Architecture.UserContext
