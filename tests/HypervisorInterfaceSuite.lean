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
the capacities; the VCPU registers; the flag, rights, doorbell-match,
injection-flag and interrupt-state words; and the encoding of sample exits
and replies.  The text must equal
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
  | .kernel (.object (some .untyped)) => "untyped"
  | .kernel .irqHandler => "irqHandler"
  | .kernel _ => "unnamed"
  | .object t => objectName t
  | .interruptLine => "interruptLine"
  | .deviceControl => "deviceControl"
  | .deviceGroup => "deviceGroup"
  | .sharedRegion => "sharedRegion"

private def argName : ArgWord → String
  | .guestAddress => "guestAddress" | .deviceAddress => "deviceAddress"
  | .mapRights => "mapRights" | .attributes => "attributes"
  | .doorbellIndex => "doorbellIndex" | .doorbellMatch => "doorbellMatch"
  | .matchValue => "matchValue" | .routeIndex => "routeIndex"
  | .virtualInterrupt => "virtualInterrupt" | .priority => "priority" | .group => "group"
  | .injectFlags => "injectFlags" | .registerMask => "registerMask"
  | .deadline => "deadline" | .enable => "enable" | .level => "level"
  | .groupIndex => "groupIndex" | .destIndex => "destIndex" | .destDepth => "destDepth"

private def rightName : Option AccessRight → String
  | none => "none" | some .read => "read" | some .write => "write" | some .grant => "grant"
  | some _ => "other"

private def opName : HypervisorOp → String
  | .guestTableMap => "guestTableMap" | .guestTableUnmap => "guestTableUnmap"
  | .guestFrameMap => "guestFrameMap" | .guestFrameUnmap => "guestFrameUnmap"
  | .guestFrameShare => "guestFrameShare"
  | .doorbellRegister => "doorbellRegister" | .doorbellUnregister => "doorbellUnregister"
  | .interruptRouteSet => "interruptRouteSet" | .interruptRouteClear => "interruptRouteClear"
  | .vcpuBind => "vcpuBind" | .vcpuUnbind => "vcpuUnbind"
  | .vcpuReadRegisters => "vcpuReadRegisters" | .vcpuWriteRegisters => "vcpuWriteRegisters"
  | .vcpuInject => "vcpuInject" | .vcpuQueryInterrupt => "vcpuQueryInterrupt"
  | .vcpuWithdrawInterrupt => "vcpuWithdrawInterrupt" | .vcpuLinkInterrupt => "vcpuLinkInterrupt"
  | .vcpuUnlinkInterrupt => "vcpuUnlinkInterrupt" | .vcpuSetDeadline => "vcpuSetDeadline"
  | .vcpuWatchPrivate => "vcpuWatchPrivate"
  | .vcpuAcknowledgeEvent => "vcpuAcknowledgeEvent" | .interruptLineMint => "interruptLineMint"
  | .interruptLineSet => "interruptLineSet" | .deviceGroupIssue => "deviceGroupIssue"
  | .deviceGroupBind => "deviceGroupBind" | .deviceGroupUnbind => "deviceGroupUnbind"
  | .deviceFrameMap => "deviceFrameMap" | .deviceFrameUnmap => "deviceFrameUnmap"
  | .untypedReclaim => "untypedReclaim"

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
  s!"extraRights={joined (op.extraCapRights.map rightName)} " ++
  s!"returns={if op.returnsMessage then "message" else "unit"}"

/-- The sample targets, also the Rust test's. -/
private def sampleTargets : List (String × HypervisorCapTarget) :=
  [("interruptLine", .interruptLine 0xdeadbeef 40),
   ("deviceControl", .deviceControl 3),
   ("deviceGroup", .deviceGroup 2 0x12345678),
   ("sharedRegion", .sharedRegion 0x89abcdef)]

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
   ("callExitInstruction", .instruction (hvc + 1) 0),
   ("hvc", .call .hypervisor 0x84000000 1 2 3),
   ("smc", .call .secure 0xffffffffffffffff 0 0 0),
   ("maintenance", .maintenance 40),
   ("privateInterrupt", .privateInterrupt 27)]

/-- The sample replies, also the Rust test's. -/
private def sampleReplies : List ExitReply :=
  [⟨false, none, none, none, none⟩, ⟨true, none, none, none, none⟩,
   ⟨false, some 0, none, none, none⟩, ⟨true, some 0xffffffffffffffff, none, none, none⟩,
   ⟨true, none, some 1, none, some 3⟩, ⟨false, some 4, some 5, some 6, some 7⟩]

private def optWord : Option UInt64 → String
  | some v => hex v.toNat
  | none => "-"

/-- The sample doorbell matches, also the Rust test's. -/
private def sampleMatches : List DoorbellMatch :=
  [⟨0, false⟩, ⟨2, true⟩, ⟨3, true⟩]

/-- The sample injection flags, also the Rust test's. -/
private def sampleInjectFlags : List InjectFlags :=
  [⟨false, 0⟩, ⟨true, 0⟩, ⟨true, 5⟩, ⟨false, 7⟩]

/-- Every interrupt state. -/
private def interruptStates : List (String × InterruptState) :=
  [("absent", .absent), ("pending", .pending), ("active", .active),
   ("activePending", .activePending)]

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
    (fun r => s!"reply advance={yesNo r.advance} x0={optWord r.x0} x1={optWord r.x1} x2={optWord r.x2} x3={optWord r.x3} words={words r.encode}") ++
  sampleMatches.map
    (fun m => s!"doorbellMatch width={m.width} value={yesNo m.matchValue} word={hex m.word.toNat}") ++
  sampleInjectFlags.map
    (fun f => s!"injectFlags notify={yesNo f.notifyOnEnd} source={f.source.val} word={hex f.word.toNat}") ++
  interruptStates.map (fun (n, st) => s!"interruptState {n} word={hex st.word.toNat}")

/-- The decoders read every sample back. -/
def decodersReadSamples : Bool :=
  sampleExits.all (fun (_, e) => (e.encode.decode.map (·.encode.words)) == some e.encode.words) &&
  sampleReplies.all (fun r => ((ExitReply.decode r.encode).map ExitReply.encode) == some r.encode) &&
  sampleMatches.all (fun m => (DoorbellMatch.ofWord? m.word).map (·.word) == some m.word) &&
  sampleInjectFlags.all (fun f => (InjectFlags.ofWord? f.word).map (·.word) == some f.word) &&
  interruptStates.all (fun (_, st) => (InterruptState.ofWord? st.word).map (·.word) == some st.word) &&
  (DoorbellMatch.ofWord? 4).isNone && (DoorbellMatch.ofWord? 0x200).isNone &&
  (InjectFlags.ofWord? 2).isNone && (InjectFlags.ofWord? 0x800).isNone &&
  (ExitMessage.decode ⟨11, [hvc, 0]⟩).isNone &&
  sampleTargets.all (fun (_, t) =>
    ((HypervisorCapTarget.ofTagWords t.tagWord t.word).map (·.word)) == some t.word) &&
  HypervisorOp.all.all (fun op => (HypervisorOp.ofLabel? op.label).map HypervisorOp.label == some op.label)

end SeLe4n.Testing.HypervisorInterface

open SeLe4n.Testing.HypervisorInterface in
def main : IO Unit := do
  expectCond "hypervisor-interface" "the decoders read every sample back" decodersReadSamples
  checkSharedFixture "WS-VZ VZ2 hypervisor interface" "tests/fixtures/hypervisor_interface.expected"
    "rust/sele4n-abi/tests/hypervisor_interface.rs" interfaceLines
