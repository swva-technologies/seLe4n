-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.Fault

/-!
# A guest's exit messages and their reply (WS-VZ VZ2.2)

What the kernel tells a monitor when its guest stops for something the kernel
does not handle itself (D6), and what the monitor may answer (D7, P1).  An
exit is a fault message sent through the VCPU's bound thread's fault
endpoint: its label is the exit's tag, its words are the exit's.

**Tags** follow seL4's fault tags (P1): 6 is `VMFault`, and 7, 8 and 9 stay
reserved with seL4's meaning (`VGICMaintenance`, `VCPUFault`, `VPPIEvent`),
so a reader of seL4's table is never told a different layout under a number
seL4 uses.  A guest-memory exit is 10, a guest-instruction exit 11, a
maintenance exit 12, a virtual private-interrupt event 13.

**One layout** for a guest's memory and instruction exits (D7): the
syndrome (`ESR_EL2`), the guest physical address (0 where the exit has none)
and the value of the register the syndrome names (0 where it names none).
An `HVC` or `SMC` names no register, so its exit carries the call's
arguments `X0` to `X3` in that place (D7 as revised, Odo's test bench item
10), and no second kernel call is needed per argument.  A maintenance exit
carries the virtual interrupt whose end the guest signalled, a private
event the interrupt it is for.

**The reply** is the ordinary reply to a fault and takes no label: a flags
word (bit 0, advance the program counter by one instruction; bit 1, write
the named register, `X0` for a call) and the value to write.  It sets at
most that register and advances by zero or one instruction (D7).

Specification only: every definition is `noncomputable`; the Rust mirror is
`rust/sele4n-abi/src/exit.rs`, held to this one by
`tests/fixtures/hypervisor_interface.expected`.
-/

namespace SeLe4n.Kernel.Hypervisor

open SeLe4n.Kernel.Architecture

/-! The exit tags (P1), as fault labels after seL4's. -/
namespace ExitTag

/-- A stage-2 abort: the guest touched an address its guest space does not
map as it asked. -/
noncomputable def guestMemory : Nat := 10
/-- A trapped instruction: a system register access, `WFx` past its
deadline, `HVC` or `SMC` (D10). -/
noncomputable def guestInstruction : Nat := 11
/-- A maintenance interrupt the kernel does not absorb: the guest ended a
virtual interrupt the monitor asked to hear about (D9). -/
noncomputable def maintenance : Nat := 12
/-- A private virtual interrupt the monitor asked to see (VZ6.6). -/
noncomputable def privateInterrupt : Nat := 13

end ExitTag

/-- **Why a guest stopped**, as the monitor is told. -/
inductive GuestExit where
  /-- A stage-2 abort: syndrome, guest physical address, the named register's
  value. -/
  | memory (syndrome guestAddress value : UInt64)
  /-- A trapped instruction other than a call: syndrome and the named
  register's value. -/
  | instruction (syndrome value : UInt64)
  /-- An `HVC` or `SMC`: syndrome and the arguments `X0` to `X3`. -/
  | call (syndrome x0 x1 x2 x3 : UInt64)
  /-- A maintenance exit for virtual interrupt `intid`. -/
  | maintenance (intid : UInt64)
  /-- A private virtual-interrupt event for `intid`. -/
  | privateInterrupt (intid : UInt64)

/-- **Whether a syndrome is a call's**: its exception class (`ESR_EL2[31:26]`,
`extractExceptionClass`) is `HVC` from AArch64 (`0x16`) or `SMC` from AArch64
(`0x17`). -/
noncomputable def isCallSyndrome (syndrome : UInt64) : Bool :=
  extractExceptionClass syndrome == 0x16 || extractExceptionClass syndrome == 0x17

/-- **A well-formed exit**: a call's syndrome is a call's, and an
instruction exit's is not, so the syndrome alone says which layout follows. -/
def GuestExit.wellFormed : GuestExit → Prop
  | .instruction s _ => isCallSyndrome s = false
  | .call s _ _ _ _ => isCallSyndrome s = true
  | _ => True

/-- **An exit as a message**: its tag, the fault label, and its words. -/
structure ExitMessage where
  /-- The fault label. -/
  tag : Nat
  /-- The message words, from the first message register. -/
  words : List UInt64

/-- **The exit's message.** -/
noncomputable def GuestExit.encode : GuestExit → ExitMessage
  | .memory s a v => ⟨ExitTag.guestMemory, [s, a, v]⟩
  | .instruction s v => ⟨ExitTag.guestInstruction, [s, 0, v]⟩
  | .call s a0 a1 a2 a3 => ⟨ExitTag.guestInstruction, [s, 0, a0, a1, a2, a3]⟩
  | .maintenance i => ⟨ExitTag.maintenance, [i]⟩
  | .privateInterrupt i => ⟨ExitTag.privateInterrupt, [i]⟩

/-- **The exit a message names**, `encode`'s inverse: `none` for a message that
is no exit's encoding (another tag, another length, a call's syndrome with an
instruction's words or the reverse, or an instruction exit's address word
not 0). -/
noncomputable def ExitMessage.decode : ExitMessage → Option GuestExit
  | ⟨10, [s, a, v]⟩ => some (.memory s a v)
  | ⟨11, [s, z, v]⟩ =>
    if z = 0 ∧ isCallSyndrome s = false then some (.instruction s v) else none
  | ⟨11, [s, z, a0, a1, a2, a3]⟩ =>
    if z = 0 ∧ isCallSyndrome s = true then some (.call s a0 a1 a2 a3) else none
  | ⟨12, [i]⟩ => some (.maintenance i)
  | ⟨13, [i]⟩ => some (.privateInterrupt i)
  | _ => none

/-- **The monitor's answer to an exit** (D7): whether the guest's program
counter advances past the instruction, and the value to write to the
register the exit names (`X0` for a call), if any. -/
structure ExitReply where
  /-- Advance the program counter by one instruction. -/
  advance : Bool
  /-- The value written to the named register, or none. -/
  write : Option UInt64

/-- **The reply's two words**: the flags (bit 0 advance, bit 1 write) and the
value (0 when nothing is written). -/
noncomputable def ExitReply.encode (r : ExitReply) : List UInt64 :=
  [UInt64.ofNat ((if r.advance then 1 else 0) + (if r.write.isSome then 2 else 0)),
    r.write.getD 0]

/-- **The reply two words name**, `encode`'s inverse: `none` for any other
length, a flags word with a bit past bit 1, or a value with nothing to write
that is not 0; the kernel then does not resume the guest, as seL4 does not
restart a thread whose fault reply it cannot read. -/
noncomputable def ExitReply.decode : List UInt64 → Option ExitReply
  | [f, v] =>
    if f = 0 ∧ v = 0 then some ⟨false, none⟩
    else if f = 1 ∧ v = 0 then some ⟨true, none⟩
    else if f = 2 then some ⟨false, some v⟩
    else if f = 3 then some ⟨true, some v⟩
    else none
  | _ => none

end SeLe4n.Kernel.Hypervisor
