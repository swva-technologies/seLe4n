-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Testing.Helpers
import SeLe4n.Kernel.Hypervisor.Interface.Theorems
import SeLe4n.Kernel.Hypervisor.ExitMessage.Theorems

/-!
# The hypervisor interface, Lean and Rust held to one table (WS-VZ VZ2)

Renders the interface the specification fixes (`Hypervisor/Interface`,
`Hypervisor/ExitMessage`) as text, line for line: each operation's label,
invoked capability types, required right, message words and extra
capabilities; the object tags; the capability targets with a sample word;
the capacities; the VCPU registers; the flag and rights words; and the
encoding of sample exits and replies.  The text must equal
`tests/fixtures/hypervisor_interface.expected`, and
`rust/sele4n-abi/tests/hypervisor_interface.rs` renders the Rust mirror the
same way and asserts the same bytes, so the two encodings agree.  The
round trips themselves are theorems (`GuestExit.decode_encode`,
`HypervisorCapTarget.ofTagWords_tagWord_word`, …); this suite checks the
decoders once more on the samples.
-/

open SeLe4n
open SeLe4n.Model
open SeLe4n.Kernel.Hypervisor
open SeLe4n.Testing

namespace SeLe4n.Testing.HypervisorInterface

private def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

private def joined (xs : List String) : String :=
  if xs.isEmpty then "-" else String.intercalate "," xs

private def yesNo (b : Bool) : String := if b then "yes" else "no"

private def objectName : HypervisorObjectType → String
  | .guestSpace => "guestSpace" | .vcpu => "vcpu" | .deviceSpace => "deviceSpace"

private def capName : InterfaceCapType → String
  | .kernel (.object (some .pageTable)) => "pageTable"
  | .kernel (.object (some .frame)) => "frame"
  | .kernel (.object (some .notification)) => "notification"
  | .kernel (.object (some .tcb)) => "tcb"
  | .kernel (.object (some .cnode)) => "cnode"
  | .kernel .irqHandler => "irqHandler"
  | .kernel _ => "unnamed"
  | .object t => objectName t
  | .interruptLine => "interruptLine"
  | .deviceControl => "deviceControl"
  | .deviceGroup => "deviceGroup"

private def argName : ArgWord → String
  | .guestAddress => "guestAddress" | .deviceAddress => "deviceAddress"
  | .mapRights => "mapRights" | .attributes => "attributes"
  | .doorbellIndex => "doorbellIndex" | .rangeSize => "rangeSize"
  | .routeIndex => "routeIndex" | .virtualInterrupt => "virtualInterrupt"
  | .priority => "priority" | .group => "group" | .registerMask => "registerMask"
  | .deadline => "deadline" | .level => "level" | .groupIndex => "groupIndex"
  | .destIndex => "destIndex" | .destDepth => "destDepth"

private def rightName : Option AccessRight → String
  | none => "none" | some .read => "read" | some .write => "write" | some .grant => "grant"
  | some _ => "other"

private def opName : HypervisorOp → String
  | .guestTableMap => "guestTableMap" | .guestTableUnmap => "guestTableUnmap"
  | .guestFrameMap => "guestFrameMap" | .guestUnmap => "guestUnmap"
  | .doorbellRegister => "doorbellRegister" | .doorbellUnregister => "doorbellUnregister"
  | .interruptRouteSet => "interruptRouteSet" | .interruptRouteClear => "interruptRouteClear"
  | .vcpuBind => "vcpuBind" | .vcpuUnbind => "vcpuUnbind"
  | .vcpuReadRegisters => "vcpuReadRegisters" | .vcpuWriteRegisters => "vcpuWriteRegisters"
  | .vcpuInject => "vcpuInject" | .vcpuLinkInterrupt => "vcpuLinkInterrupt"
  | .vcpuUnlinkInterrupt => "vcpuUnlinkInterrupt" | .vcpuSetDeadline => "vcpuSetDeadline"
  | .vcpuAcknowledgeEvent => "vcpuAcknowledgeEvent" | .interruptLineMint => "interruptLineMint"
  | .interruptLineSet => "interruptLineSet" | .deviceGroupIssue => "deviceGroupIssue"
  | .deviceGroupBind => "deviceGroupBind" | .deviceGroupUnbind => "deviceGroupUnbind"
  | .deviceFrameMap => "deviceFrameMap" | .deviceFrameUnmap => "deviceFrameUnmap"

private def registerName : VcpuRegister → String
  | .sctlr => "sctlr" | .ttbr0 => "ttbr0" | .ttbr1 => "ttbr1" | .tcr => "tcr"
  | .mair => "mair" | .amair => "amair" | .contextidr => "contextidr" | .actlr => "actlr"
  | .cpacr => "cpacr" | .afsr0 => "afsr0" | .afsr1 => "afsr1" | .esr => "esr"
  | .far => "far" | .isr => "isr" | .vbar => "vbar" | .tpidrEl1 => "tpidrEl1"
  | .vmpidr => "vmpidr" | .spEl1 => "spEl1" | .elrEl1 => "elrEl1" | .spsrEl1 => "spsrEl1"
  | .cntvCtl => "cntvCtl" | .cntvCval => "cntvCval" | .cntvoff => "cntvoff"
  | .cntkctl => "cntkctl" | .par => "par" | .csselr => "csselr"

private def opLine (op : HypervisorOp) : String :=
  s!"op {opName op} label={op.label} on={joined (op.invokedOn.map capName)} " ++
  s!"right={rightName op.requiredRight} args={joined (op.args.map argName)} " ++
  s!"trailing={yesNo op.trailingValues} extras={joined (op.extraCaps.map capName)} " ++
  s!"returns={if op.returnsMessage then "message" else "unit"}"

/-- The sample targets, also the Rust test's. -/
private def sampleTargets : List (String × HypervisorCapTarget) :=
  [("interruptLine", .interruptLine 0xdeadbeef 40),
   ("deviceControl", .deviceControl 3),
   ("deviceGroup", .deviceGroup 2 0x12345678)]

/-- EC 0x16 (HVC64) at bits 26–31. -/
private def hvc : UInt64 := 0x58000000
/-- EC 0x17 (SMC64). -/
private def smc : UInt64 := 0x5c000000
/-- EC 0x24 (lower-level data abort) with ISV set. -/
private def dabt : UInt64 := 0x91000000

/-- The sample exits, also the Rust test's. -/
private def sampleExits : List (String × GuestExit) :=
  [("memory", .memory dabt 0x40001000 7),
   ("instruction", .instruction 0x60000000 0xffffffffffffffff),
   ("hvc", .call hvc 0x84000000 1 2 3),
   ("smc", .call smc 0xffffffffffffffff 0 0 0),
   ("maintenance", .maintenance 40),
   ("privateInterrupt", .privateInterrupt 27)]

/-- The sample replies, also the Rust test's. -/
private def sampleReplies : List ExitReply :=
  [⟨false, none⟩, ⟨true, none⟩, ⟨false, some 0⟩, ⟨true, some 0xffffffffffffffff⟩]

private def words (ws : List UInt64) : String := joined (ws.map fun w => hex w.toNat)

/-- **The table**, line for line. -/
def interfaceLines : List String :=
  ["# The hypervisor interface: written by tests/HypervisorInterfaceSuite.lean,",
   "# read by rust/sele4n-abi/tests/hypervisor_interface.rs"] ++
  HypervisorOp.all.map opLine ++
  [HypervisorObjectType.guestSpace, .vcpu, .deviceSpace].map
    (fun t => s!"objectType {objectName t} tag={t.tag}") ++
  sampleTargets.map
    (fun (n, t) => s!"capTarget {n} tag={t.tagWord.toNat} word={hex t.word.toNat}") ++
  [s!"capacity doorbells={maxDoorbells} routes={maxInterruptRoutes} overflow={maxOverflowInterrupts}"] ++
  VcpuRegister.all.map
    (fun r => s!"register {registerName r} index={r.index} writable={yesNo r.writable}") ++
  [s!"flags debugged={hex (GuestSpaceFlags.word ⟨true⟩).toNat} plain={hex (GuestSpaceFlags.word ⟨false⟩).toNat}",
   s!"rights read={hex (MapRights.word ⟨true, false, false⟩).toNat} readWrite={hex (MapRights.word ⟨true, true, false⟩).toNat} all={hex (MapRights.word ⟨true, true, true⟩).toNat}"] ++
  sampleExits.map
    (fun (n, e) => s!"exit {n} tag={e.encode.tag} words={words e.encode.words}") ++
  sampleReplies.map
    (fun r => s!"reply advance={yesNo r.advance} write={match r.write with | some v => hex v.toNat | none => "none"} words={words r.encode}")

/-- The decoders read every sample back. -/
def decodersReadSamples : Bool :=
  sampleExits.all (fun (_, e) => (e.encode.decode.map (·.encode.words)) == some e.encode.words) &&
  sampleReplies.all (fun r => ((ExitReply.decode r.encode).map ExitReply.encode) == some r.encode) &&
  sampleTargets.all (fun (_, t) =>
    ((HypervisorCapTarget.ofTagWords t.tagWord t.word).map (·.word)) == some t.word) &&
  HypervisorOp.all.all (fun op => (HypervisorOp.ofLabel? op.label).map HypervisorOp.label == some op.label)

end SeLe4n.Testing.HypervisorInterface

open SeLe4n.Testing.HypervisorInterface in
def main : IO Unit := do
  expectCond "hypervisor-interface" "the decoders read every sample back" decodersReadSamples
  checkSharedFixture "WS-VZ VZ2 hypervisor interface" "tests/fixtures/hypervisor_interface.expected"
    "rust/sele4n-abi/tests/hypervisor_interface.rs" interfaceLines
