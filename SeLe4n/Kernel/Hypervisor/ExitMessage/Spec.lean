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
reserved with seL4's meaning, so the hypervisor's start at 10: a guest-memory
exit 10, a guest-instruction exit 11, a maintenance exit 12, a virtual
private-interrupt event 13, a hypervisor call (`HVC`) 14 and a secure monitor
call (`SMC`) 15.

**No constant words.**  A memory exit carries the syndrome (`ESR_EL2`), the
guest physical address and the value of the register the syndrome names (0
where it names none); an instruction exit the syndrome and that value.  A
call names no register: its tag says which instruction it was, and its words
are the call's arguments `X0` to `X3` (D7 as revised, Odo's test bench item
10).  Only a call with immediate 0 is a call exit, as the SMC Calling
Convention issues every call; any other immediate is an instruction exit
with the whole syndrome.  Every exit is at most four words, so it travels in
message registers alone.  A maintenance exit carries the virtual interrupt
whose end the guest signalled, a private event the interrupt it is for.

**The reply** is the ordinary reply to a fault and takes no label: a flags
word (bit 0, advance the program counter by one instruction; bits 1 to 4,
write `X0` to `X3`) and one word for each register written, in order.  A
memory or instruction exit's reply writes at most the named register (bit 1);
a call's writes any of `X0` to `X3`, which is what the SMC Calling Convention
returns (D7 as revised on 2026-12-30).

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
deadline, or a call with a nonzero immediate (D10). -/
noncomputable def guestInstruction : Nat := 11
/-- A maintenance interrupt the kernel does not absorb: the guest ended a
virtual interrupt the monitor asked to hear about (D9, VZ6.4). -/
noncomputable def maintenance : Nat := 12
/-- A private virtual interrupt the monitor asked to see (VZ6.6). -/
noncomputable def privateInterrupt : Nat := 13
/-- An `HVC #0`. -/
noncomputable def hypervisorCall : Nat := 14
/-- An `SMC #0`. -/
noncomputable def secureCall : Nat := 15

end ExitTag

/-- **Which call instruction trapped.** -/
inductive CallKind where
  /-- `HVC`, exception class `0x16`. -/
  | hypervisor
  /-- `SMC`, exception class `0x17`. -/
  | secure

/-- **Why a guest stopped**, as the monitor is told. -/
inductive GuestExit where
  /-- A stage-2 abort: syndrome, guest physical address, the named register's
  value. -/
  | memory (syndrome guestAddress value : UInt64)
  /-- A trapped instruction other than a call with immediate 0: syndrome and
  the named register's value. -/
  | instruction (syndrome value : UInt64)
  /-- An `HVC #0` or `SMC #0`: the arguments `X0` to `X3`. -/
  | call (kind : CallKind) (x0 x1 x2 x3 : UInt64)
  /-- A maintenance exit for virtual interrupt `intid`. -/
  | maintenance (intid : UInt64)
  /-- A private virtual-interrupt event for `intid`. -/
  | privateInterrupt (intid : UInt64)

/-- **Whether a syndrome is a call with immediate 0**: its exception class
(`ESR_EL2[31:26]`, `extractExceptionClass`) is `HVC` (`0x16`) or `SMC`
(`0x17`) from AArch64, and its immediate (`ESR_EL2[15:0]`) is 0.  Such a trap
is a call exit; any other is an instruction exit. -/
noncomputable def isCallSyndrome (syndrome : UInt64) : Bool :=
  (extractExceptionClass syndrome == 0x16 || extractExceptionClass syndrome == 0x17) &&
    (syndrome &&& 0xFFFF) == 0

/-- **A well-formed exit**: an instruction exit's syndrome is not a call
exit's, so each trap has exactly one exit. -/
def GuestExit.wellFormed : GuestExit → Prop
  | .instruction s _ => isCallSyndrome s = false
  | _ => True

/-- Whether an exit is a call's, whose reply may write `X0` to `X3`. -/
noncomputable def GuestExit.isCall : GuestExit → Bool
  | .call .. => true
  | _ => false

/-- **An exit as a message**: its tag, the fault label, and its words. -/
structure ExitMessage where
  /-- The fault label. -/
  tag : Nat
  /-- The message words, from the first message register. -/
  words : List UInt64

/-- **The exit's message.** -/
noncomputable def GuestExit.encode : GuestExit → ExitMessage
  | .memory s a v => ⟨ExitTag.guestMemory, [s, a, v]⟩
  | .instruction s v => ⟨ExitTag.guestInstruction, [s, v]⟩
  | .call .hypervisor a0 a1 a2 a3 => ⟨ExitTag.hypervisorCall, [a0, a1, a2, a3]⟩
  | .call .secure a0 a1 a2 a3 => ⟨ExitTag.secureCall, [a0, a1, a2, a3]⟩
  | .maintenance i => ⟨ExitTag.maintenance, [i]⟩
  | .privateInterrupt i => ⟨ExitTag.privateInterrupt, [i]⟩

/-- **The exit a message names**, `encode`'s inverse: `none` for a message that
is no exit's encoding (another tag, another length, or an instruction exit
whose syndrome is a call exit's). -/
noncomputable def ExitMessage.decode : ExitMessage → Option GuestExit
  | ⟨10, [s, a, v]⟩ => some (.memory s a v)
  | ⟨11, [s, v]⟩ => if isCallSyndrome s = false then some (.instruction s v) else none
  | ⟨12, [i]⟩ => some (.maintenance i)
  | ⟨13, [i]⟩ => some (.privateInterrupt i)
  | ⟨14, [a0, a1, a2, a3]⟩ => some (.call .hypervisor a0 a1 a2 a3)
  | ⟨15, [a0, a1, a2, a3]⟩ => some (.call .secure a0 a1 a2 a3)
  | _ => none

/-- **The monitor's answer to an exit** (D7): whether the guest's program
counter advances past the instruction, and the values written to `X0` to
`X3`.  For a memory or instruction exit, `x0` stands for the register the
syndrome names, and nothing else is written (`admissibleFor`). -/
structure ExitReply where
  /-- Advance the program counter by one instruction. -/
  advance : Bool
  /-- The value written to `X0` (the named register, for a non-call exit). -/
  x0 : Option UInt64
  /-- The value written to `X1`. -/
  x1 : Option UInt64
  /-- The value written to `X2`. -/
  x2 : Option UInt64
  /-- The value written to `X3`. -/
  x3 : Option UInt64

/-- **A reply the exit admits**: a call's may write any of `X0` to `X3`; any
other exit's at most the named register. -/
def ExitReply.admissibleFor (r : ExitReply) (e : GuestExit) : Prop :=
  e.isCall = true ∨ (r.x1 = none ∧ r.x2 = none ∧ r.x3 = none)

/-- The flags word's bit for an optional value. -/
noncomputable def flagBit (o : Option UInt64) (bit : Nat) : Nat :=
  if o.isSome then 2 ^ bit else 0

/-- **The reply's words**: the flags word (bit 0 advance, bit 1 + n write
`Xn`), then the value of each register written, in order. -/
noncomputable def ExitReply.encode (r : ExitReply) : List UInt64 :=
  UInt64.ofNat ((if r.advance then 1 else 0) + flagBit r.x0 1 + flagBit r.x1 2 +
      flagBit r.x2 3 + flagBit r.x3 4) ::
    (r.x0.toList ++ r.x1.toList ++ r.x2.toList ++ r.x3.toList)

/-- Bit `k` of a flags word. -/
noncomputable def flagSet (f : UInt64) (k : Nat) : Bool := f.toNat / 2 ^ k % 2 == 1

/-- Take one value off the words when the flag asks for one. -/
noncomputable def takeIf : Bool → List UInt64 → Option (Option UInt64 × List UInt64)
  | false, vs => some (none, vs)
  | true, v :: vs => some (some v, vs)
  | true, [] => none

/-- **The reply its words name**, `encode`'s inverse: `none` for a flags word
with a bit past bit 4, too few values for the flags, or a word left over; the
kernel then does not resume the guest, as seL4 does not restart a thread whose
fault reply it cannot read. -/
noncomputable def ExitReply.decode : List UInt64 → Option ExitReply
  | [] => none
  | f :: vs =>
    if f.toNat < 32 then
      match takeIf (flagSet f 1) vs with
      | none => none
      | some (w0, vs) =>
        match takeIf (flagSet f 2) vs with
        | none => none
        | some (w1, vs) =>
          match takeIf (flagSet f 3) vs with
          | none => none
          | some (w2, vs) =>
            match takeIf (flagSet f 4) vs with
            | none => none
            | some (w3, []) => some ⟨flagSet f 0, w0, w1, w2, w3⟩
            | some (_, _ :: _) => none
    else none

end SeLe4n.Kernel.Hypervisor
