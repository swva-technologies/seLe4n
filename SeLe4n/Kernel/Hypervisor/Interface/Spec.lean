-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.SyscallSelect

/-!
# The hypervisor interface (WS-VZ VZ2.1 and VZ2.4)

Every operation the kernel will offer a virtual machine monitor, designed
whole before any of it is dispatched (D2): its invocation label, the
capability it is invoked on, the right that capability must carry, the
message words it reads and the extra capabilities it names; the object kinds
it adds (`guestSpace`, `vcpu`, `deviceSpace`) and their type tags; the
capability targets that name no object (a virtual interrupt line, a
translation unit's control, a group of requesters, a shared region); the
words an operation decodes (a doorbell's match, an injection's flags, the
state an interrupt query answers); the guest space's
creation flags; the VCPU registers a monitor reads and writes; and the fixed
capacities of P6.  The exit and reply messages are the unit
`Hypervisor/ExitMessage`.

**Types only, nothing dispatched.**  The operations are their own
enumeration, `HypervisorOp`, beside `OperationId`; the object kinds are
`HypervisorObjectType`, beside `KernelObjectType`; the targets are
`HypervisorCapTarget`, beside `CapTarget`.  None of the kernel's matches over
those types sees them yet.  The change that adds the object kinds, after the
32-bit object id window (`HYPERVISOR_SUPPORT_PLAN.md` §4), joins each to the
type beside it, so the kernel's matches are edited once.  What this unit
fixes now is the numbering, and the theorems hold it apart from what the
kernel already uses: no label is one `OperationId.label?` answers
(`HypervisorOp.label_ne_operationLabel`), every object tag past the last
`KernelObjectType.toNat`, every target tag past the last `CapTarget.tagWord`.

Labels run from 67, one past `tcbSetAffinity`'s 66, the last label in use
(SX74.1's register operations take seL4's own TCB labels 2, 3 and 4), to 97,
skipping 91 and 92, which WS-SX SX77.2's untyped description and slot query
take.  The
VCPU registers are numbered as seL4's `seL4_VCPUReg` for aarch64 (indices 0
to 23), so a monitor ported from seL4 names them by the same numbers; two
that seL4 does not switch follow.

Specification only: every definition is `noncomputable`, so nothing here is
compiled into the kernel image; `rust/sele4n-types/src/hypervisor.rs`
mirrors it, and `tests/HypervisorInterfaceSuite.lean` and the Rust tests hold
both to `tests/fixtures/hypervisor_interface.expected`.
-/

namespace SeLe4n.Kernel.Hypervisor

open SeLe4n.Model

-- ============================================================================
-- §1  Object kinds
-- ============================================================================

/-- **The object kinds the hypervisor adds** (D3, D14).  A guest space is a
guest's second translation stage with its VMID, doorbells and interrupt
routes; a VCPU holds a virtual CPU's EL1 state, its virtual interrupt
interface and its overflow set; a device space is what the devices of the
groups bound to it may reach (VZ2.4). -/
inductive HypervisorObjectType where
  /-- A guest's address space: a stage-2 root table and its VMID (D3, D5). -/
  | guestSpace
  /-- A virtual CPU (D6, D9). -/
  | vcpu
  /-- What a translation unit lets its bound groups reach (D14, VZ2.4). -/
  | deviceSpace

/-- **The retype type tag of each kind**, after `KernelObjectType.toNat`'s
last (10, the ASID pool, which no tag decodes to): 11, 12, 13. -/
noncomputable def HypervisorObjectType.tag : HypervisorObjectType → Nat
  | .guestSpace => 11
  | .vcpu => 12
  | .deviceSpace => 13

/-- The kind a retype tag names, `tag`'s inverse. -/
noncomputable def HypervisorObjectType.ofTag? : Nat → Option HypervisorObjectType
  | 11 => some .guestSpace
  | 12 => some .vcpu
  | 13 => some .deviceSpace
  | _ => none

/-- **A guest space's creation flags** (D10 as revised, Odo X12): whether the
VM is created debugged, fixed for the VM's life.  `MDCR_EL2.TDE` is clear
unless it is, so an undebugged guest's own `BRK`, watchpoint and
single-step exceptions stay in the guest.  The retype of a guest space reads
the flags from the word seL4's `Untyped_Retype` reads as the object size,
which a guest space, being of fixed size, has no other use for. -/
structure GuestSpaceFlags where
  /-- The VM's debug exceptions are routed to the monitor. -/
  debugged : Bool

/-- The flags as a word: bit 0 is `debugged`; every other bit is 0. -/
noncomputable def GuestSpaceFlags.word (f : GuestSpaceFlags) : UInt64 :=
  if f.debugged then 1 else 0

/-- The flags a word names: `none` for a word with any bit past bit 0 set,
which the retype refuses (`invalidArgument`), so a later flag is never read
as an earlier one. -/
noncomputable def GuestSpaceFlags.ofWord? (w : UInt64) : Option GuestSpaceFlags :=
  if w = 0 then some ⟨false⟩ else if w = 1 then some ⟨true⟩ else none

-- ============================================================================
-- §2  Virtual interrupt identifiers and capacities
-- ============================================================================

/-- **A valid virtual interrupt identifier**: below 1020, as the GIC
architecture numbers them (1020 to 1023 are special). -/
def virtualIntIdValid (intid : Nat) : Prop := intid < 1020

/-- A private virtual interrupt (a PPI, 16 to 31): one VCPU's own, injected
on the VCPU or delivered as its event (VZ6.6). -/
def virtualIntIdPrivate (intid : Nat) : Prop := 16 ≤ intid ∧ intid < 32

/-- A shared virtual interrupt (an SPI, 32 to 1019): the VM's, routed to one
of its VCPUs by the guest space's routes and raised by a line capability
(D8). -/
def virtualIntIdShared (intid : Nat) : Prop := 32 ≤ intid ∧ intid < 1020

/-- **P6: doorbells a guest space holds.** -/
noncomputable def maxDoorbells : Nat := 32

/-- **P6: interrupt routes a guest space holds.** -/
noncomputable def maxInterruptRoutes : Nat := 64

/-- **P6: virtual interrupts a VCPU's overflow set holds**, beyond its list
registers. -/
noncomputable def maxOverflowInterrupts : Nat := 32

-- ============================================================================
-- §3  Capability targets that name no object
-- ============================================================================

/-- **The capability targets the hypervisor adds.**  Each is one tag word and
one machine word, as every `CapTarget` is, so a slot holds it unchanged when
it joins `CapTarget`.  The object kinds of §1 are named by ordinary object
capabilities and need no target of their own. -/
inductive HypervisorCapTarget where
  /-- **A virtual interrupt line** (D8): one shared virtual interrupt `intid`
  of the VM whose guest space has the 32-bit object code `space` (the width
  the object id window gives every id).  Its one operation raises or lowers
  that interrupt and nothing else. -/
  | interruptLine (space : UInt32) (intid : UInt16)
  /-- **A translation unit's control** (VZ2.4, D13): minted once per unit at
  boot and held by the root task, as `IRQControl` is; the authority to issue
  the unit's groups.  `unit` is the unit's index in the deployment's list. -/
  | deviceControl (unit : UInt16)
  /-- **A group of requesters** (VZ2.4, P11): group `group` of translation
  unit `unit`, the requesters the unit cannot tell apart, issued whole. -/
  | deviceGroup (unit : UInt16) (group : UInt32)
  /-- **A shared region** (D4, P4): the authority to map the guest-memory
  frame with the 32-bit object code `frame` into one more guest space.  The
  frame's holder issues it with the grant right (`guestFrameShare`); it owns
  the one mapping made through it, and deleting it removes that mapping. -/
  | sharedRegion (frame : UInt32)

/-- **A target's constructor word**, after `CapTarget.tagWord`'s last (6, the
ASID control; 7 is unused): 8, 9, 10, 11. -/
noncomputable def HypervisorCapTarget.tagWord : HypervisorCapTarget → UInt64
  | .interruptLine _ _ => 8
  | .deviceControl _ => 9
  | .deviceGroup _ _ => 10
  | .sharedRegion _ => 11

/-- **A target's one word**: the low 32 bits the space code, the group or the
frame code, the 16 bits above them the interrupt or the unit. -/
noncomputable def HypervisorCapTarget.word : HypervisorCapTarget → UInt64
  | .interruptLine space intid => UInt64.ofNat (space.toNat + intid.toNat * 2 ^ 32)
  | .deviceControl unit => UInt64.ofNat unit.toNat
  | .deviceGroup unit group => UInt64.ofNat (group.toNat + unit.toNat * 2 ^ 32)
  | .sharedRegion frame => UInt64.ofNat frame.toNat

/-- The low 32 bits of a target word. -/
noncomputable def lowHalf (w : UInt64) : UInt32 := UInt32.ofNat (w.toNat % 2 ^ 32)

/-- Bits 32 to 47 of a target word. -/
noncomputable def highField (w : UInt64) : UInt16 := UInt16.ofNat (w.toNat / 2 ^ 32 % 2 ^ 16)

/-- **The target constructor word `k` and word `w` name**, `tagWord` and
`word`'s inverse: `none` for a constructor word that is not one of these, or a
word with a bit set that its constructor does not use. -/
noncomputable def HypervisorCapTarget.ofTagWords (k w : UInt64) : Option HypervisorCapTarget :=
  if k = 8 then
    if w.toNat < 2 ^ 48 then some (.interruptLine (lowHalf w) (highField w)) else none
  else if k = 9 then
    if w.toNat < 2 ^ 16 then some (.deviceControl (UInt16.ofNat w.toNat)) else none
  else if k = 10 then
    if w.toNat < 2 ^ 48 then some (.deviceGroup (highField w) (lowHalf w)) else none
  else if k = 11 then
    if w.toNat < 2 ^ 32 then some (.sharedRegion (lowHalf w)) else none
  else none

/-- **A well-formed target**: a line names a shared virtual interrupt. -/
def HypervisorCapTarget.wellFormed : HypervisorCapTarget → Prop
  | .interruptLine _ intid => virtualIntIdShared intid.toNat
  | .deviceControl _ | .deviceGroup _ _ | .sharedRegion _ => True

-- ============================================================================
-- §4  VCPU registers
-- ============================================================================

/-- **The VCPU registers a monitor reads and writes**: a guest's EL1 state the
world switch saves and restores (VZ4.9) and its virtual timer.  Indices 0 to
23 are seL4's `seL4_VCPUReg` numbering for aarch64, in its order; `par` and
`csselr`, which a guest's own `AT` and cache-size reads change and seL4 does
not switch, follow.  The guest's general-purpose registers, program counter
and PSTATE are its bound thread's, read and written as any thread's (WS-SX
SX74.1), as in seL4.  VZ4.5's register-set gate holds this list to the set
the world switch actually switches. -/
inductive VcpuRegister where
  /-- `SCTLR_EL1`. -/
  | sctlr
  /-- `TTBR0_EL1`. -/
  | ttbr0
  /-- `TTBR1_EL1`. -/
  | ttbr1
  /-- `TCR_EL1`. -/
  | tcr
  /-- `MAIR_EL1`. -/
  | mair
  /-- `AMAIR_EL1`. -/
  | amair
  /-- `CONTEXTIDR_EL1` (seL4's `CIDR`). -/
  | contextidr
  /-- `ACTLR_EL1`. -/
  | actlr
  /-- `CPACR_EL1`. -/
  | cpacr
  /-- `AFSR0_EL1`. -/
  | afsr0
  /-- `AFSR1_EL1`. -/
  | afsr1
  /-- `ESR_EL1`. -/
  | esr
  /-- `FAR_EL1`. -/
  | far
  /-- `ISR_EL1`, read only. -/
  | isr
  /-- `VBAR_EL1`. -/
  | vbar
  /-- `TPIDR_EL1`. -/
  | tpidrEl1
  /-- `VMPIDR_EL2`: the multiprocessor id the guest reads. -/
  | vmpidr
  /-- `SP_EL1`. -/
  | spEl1
  /-- `ELR_EL1`. -/
  | elrEl1
  /-- `SPSR_EL1`. -/
  | spsrEl1
  /-- `CNTV_CTL_EL0`, the virtual timer's control. -/
  | cntvCtl
  /-- `CNTV_CVAL_EL0`, the virtual timer's compare value. -/
  | cntvCval
  /-- `CNTVOFF_EL2`, the VCPU's counter offset (D6). -/
  | cntvoff
  /-- `CNTKCTL_EL1`. -/
  | cntkctl
  /-- `PAR_EL1`, written by the guest's address translation instructions. -/
  | par
  /-- `CSSELR_EL1`, the guest's cache size selection. -/
  | csselr

/-- A register's index: its bit in a register mask and its place in a batch. -/
noncomputable def VcpuRegister.index : VcpuRegister → Nat
  | .sctlr => 0 | .ttbr0 => 1 | .ttbr1 => 2 | .tcr => 3 | .mair => 4 | .amair => 5
  | .contextidr => 6 | .actlr => 7 | .cpacr => 8 | .afsr0 => 9 | .afsr1 => 10
  | .esr => 11 | .far => 12 | .isr => 13 | .vbar => 14 | .tpidrEl1 => 15
  | .vmpidr => 16 | .spEl1 => 17 | .elrEl1 => 18 | .spsrEl1 => 19 | .cntvCtl => 20
  | .cntvCval => 21 | .cntvoff => 22 | .cntkctl => 23 | .par => 24 | .csselr => 25

/-- The number of VCPU registers. -/
noncomputable def vcpuRegisterCount : Nat := 26

/-- Every VCPU register, in index order. -/
noncomputable def VcpuRegister.all : List VcpuRegister :=
  [.sctlr, .ttbr0, .ttbr1, .tcr, .mair, .amair, .contextidr, .actlr, .cpacr, .afsr0,
    .afsr1, .esr, .far, .isr, .vbar, .tpidrEl1, .vmpidr, .spEl1, .elrEl1, .spsrEl1,
    .cntvCtl, .cntvCval, .cntvoff, .cntkctl, .par, .csselr]

/-- Whether a monitor may write the register: every one but `ISR_EL1`, which
the hardware computes. -/
noncomputable def VcpuRegister.writable : VcpuRegister → Bool
  | .isr => false
  | _ => true

/-- **The registers a mask names**, in index order: bit `i` names the register
of index `i`.  A read or write of a batch names it by one mask word, and the
values follow in this order (VZ4.6 validates a write). -/
noncomputable def VcpuRegister.ofMask (mask : UInt64) : List VcpuRegister :=
  VcpuRegister.all.filter fun r => (mask.toNat / 2 ^ r.index) % 2 = 1

/-- **A mask a read accepts**: no bit at or past `vcpuRegisterCount`. -/
def readMaskValid (mask : UInt64) : Prop := mask.toNat < 2 ^ vcpuRegisterCount

/-- **A mask a write accepts**: a read's, naming no read-only register. -/
def writeMaskValid (mask : UInt64) : Prop :=
  readMaskValid mask ∧ ∀ r ∈ VcpuRegister.ofMask mask, r.writable = true

-- ============================================================================
-- §5  Mapping rights
-- ============================================================================

/-- **The rights a guest or device mapping is asked for**: bit 0 read, bit 1
write, bit 2 execute.  A guest mapping of RAM may hold all three (D4); a
device mapping is read-only or read-write and never executable (D14.7); a
guest mapping of a device frame is never executable either.  The frame
capability's own rights mask the request, as seL4's `maskVMRights` masks
`Page_Map`'s. -/
structure MapRights where
  /-- The mapping may be read. -/
  read : Bool
  /-- The mapping may be written. -/
  write : Bool
  /-- The mapping may be executed (by a guest only). -/
  execute : Bool

/-- The rights as a word. -/
noncomputable def MapRights.word (r : MapRights) : UInt64 :=
  UInt64.ofNat ((if r.read then 1 else 0) + (if r.write then 2 else 0) +
    (if r.execute then 4 else 0))

/-- The rights a word names: `none` for a word with any bit past bit 2. -/
noncomputable def MapRights.ofWord? (w : UInt64) : Option MapRights :=
  if w.toNat < 8 then
    some ⟨w.toNat % 2 = 1, w.toNat / 2 % 2 = 1, w.toNat / 4 % 2 = 1⟩
  else none

/-- **The rights a device mapping accepts** (D14.7): read-only or read-write,
never execute and never write alone. -/
def MapRights.deviceAdmissible (r : MapRights) : Prop :=
  r.read = true ∧ r.execute = false

-- ============================================================================
-- §6  The words operations decode
-- ============================================================================

/-- **How a doorbell matches a guest store** (D8 as refined, 2026-12-30): an
access width of `2 ^ widthLog2` bytes (1, 2, 4 or 8), and optionally the value
written.  The queues of one virtio-mmio device share one notify address and
are told apart by the value written (the queue index), so each queue's entry
names its value, as Linux's `ioeventfd` with `KVM_IOEVENTFD_FLAG_DATAMATCH`
does.  The match value is its own message word. -/
structure DoorbellMatch where
  /-- The access width's base-2 logarithm, below 4. -/
  widthLog2 : Fin 4
  /-- Whether the entry matches only stores of its match value. -/
  matchValue : Bool

/-- The match as a word: bits 0 and 1 the width's logarithm, bit 8 whether a
value is matched; every other bit 0. -/
noncomputable def DoorbellMatch.word (m : DoorbellMatch) : UInt64 :=
  UInt64.ofNat (m.widthLog2.val + (if m.matchValue then 256 else 0))

/-- The match a word names: `none` for a word with a bit set outside bits 0, 1
and 8, which the registration refuses (`invalidArgument`). -/
noncomputable def DoorbellMatch.ofWord? (w : UInt64) : Option DoorbellMatch :=
  if w.toNat % 256 < 4 ∧ w.toNat < 512 then
    some ⟨⟨w.toNat % 4, Nat.mod_lt _ (by decide)⟩, w.toNat / 256 = 1⟩
  else none

/-- The access width in bytes. -/
noncomputable def DoorbellMatch.width (m : DoorbellMatch) : Nat := 2 ^ m.widthLog2.val

/-- **A registered doorbell entry**, as the conflict rule reads it: its guest
address, its match and, when the match names one, the value. -/
structure DoorbellEntry where
  /-- The guest physical address, aligned to the width. -/
  address : Nat
  /-- The width and whether a value is matched. -/
  «match» : DoorbellMatch
  /-- The value matched; read only when the match names one. -/
  value : UInt64

/-- An entry's address is aligned to its width, which the registration
checks. -/
def DoorbellEntry.aligned (e : DoorbellEntry) : Prop := e.address % e.match.width = 0

/-- **Two entries conflict**, so the second registration is refused: their
byte ranges overlap, unless both name the same address and width and each
matches a value and the values differ.  Entries that do not conflict are
never both matched by one store (`DoorbellEntry.matches_unique`). -/
def DoorbellEntry.conflict (a b : DoorbellEntry) : Prop :=
  (a.address < b.address + b.match.width ∧ b.address < a.address + a.match.width) ∧
    ¬ (a.address = b.address ∧ a.match.widthLog2 = b.match.widthLog2 ∧
      a.match.matchValue = true ∧ b.match.matchValue = true ∧ a.value ≠ b.value)

/-- **A guest store matches an entry**: it writes the entry's address with the
entry's width and, if the entry matches a value, writes that value. -/
def DoorbellEntry.matches (e : DoorbellEntry) (address width : Nat) (value : UInt64) : Prop :=
  address = e.address ∧ width = e.match.width ∧ (e.match.matchValue = true → value = e.value)

/-- **An injection's flags** (VZ6.3, VZ6.4): whether the monitor is told, by a
maintenance exit, when the guest ends the interrupt, and the source VCPU of a
software-generated interrupt (identifiers 0 to 15), which a GICv2 list
register carries in its CPU field and the guest reads from `GICC_IAR`. -/
structure InjectFlags where
  /-- Ask for a maintenance exit when the guest ends the interrupt. -/
  notifyOnEnd : Bool
  /-- A software-generated interrupt's source VCPU, 0 to 7; 0 for any other. -/
  source : Fin 8

/-- The flags as a word: bit 0 `notifyOnEnd`, bits 8 to 10 `source`; every
other bit 0. -/
noncomputable def InjectFlags.word (f : InjectFlags) : UInt64 :=
  UInt64.ofNat ((if f.notifyOnEnd then 1 else 0) + f.source.val * 256)

/-- The flags a word names: `none` for a word with a bit set outside bits 0
and 8 to 10, which the injection refuses. -/
noncomputable def InjectFlags.ofWord? (w : UInt64) : Option InjectFlags :=
  if w.toNat % 256 < 2 ∧ w.toNat < 2048 then
    some ⟨w.toNat % 2 = 1, ⟨w.toNat / 256 % 8, Nat.mod_lt _ (by decide)⟩⟩
  else none

/-- **A virtual interrupt's state**, as the query answers it (VZ6.3): from the
list registers and the overflow set, where an identifier is never present
twice.  The GIC's own encoding of a list register's state field. -/
inductive InterruptState where
  /-- In neither the list registers nor the overflow set. -/
  | absent
  /-- Pending, not yet acknowledged by the guest. -/
  | pending
  /-- Acknowledged, not yet ended. -/
  | active
  /-- Active, and pending again. -/
  | activePending

/-- The state as the one word the query answers: 0, 1, 2, 3. -/
noncomputable def InterruptState.word : InterruptState → UInt64
  | .absent => 0 | .pending => 1 | .active => 2 | .activePending => 3

/-- The state a word names, `word`'s inverse. -/
noncomputable def InterruptState.ofWord? (w : UInt64) : Option InterruptState :=
  if w = 0 then some .absent else if w = 1 then some .pending
  else if w = 2 then some .active else if w = 3 then some .activePending else none

-- ============================================================================
-- §7  The operations
-- ============================================================================

/-- **Every operation of the hypervisor interface** (VZ2.1 and VZ2.4; the
plan's §6.1).  Each is selected, once dispatched, by its label on the
capability type it is invoked on, as every labelled `OperationId` is
(`Syscall.selectOperation`). -/
inductive HypervisorOp where
  /-- Install a page table as a stage-2 intermediate table at a guest address
  (on the table, with the guest space). -/
  | guestTableMap
  /-- Take a stage-2 intermediate table out (on the table). -/
  | guestTableUnmap
  /-- Map a frame at a guest address with stage-2 rights (on the frame or a
  shared region, with the guest space; D4, P4). -/
  | guestFrameMap
  /-- Remove the guest mapping the invoked frame or shared region owns, as
  `Page_Unmap` and the native unmap are invoked on the frame. -/
  | guestFrameUnmap
  /-- Issue a shared region for the invoked guest-memory frame into an empty
  slot (D4, P4): the authority to map it into one more guest space. -/
  | guestFrameShare
  /-- Bind doorbell `index` to a guest address, a width and optionally a value
  (`DoorbellMatch`), and to the notification extra capability 0 names, with
  that capability's badge (D8). -/
  | doorbellRegister
  /-- Free doorbell `index`. -/
  | doorbellUnregister
  /-- Route a shared virtual interrupt to the VCPU extra capability 0 names,
  in route `index`. -/
  | interruptRouteSet
  /-- Clear route `index`. -/
  | interruptRouteClear
  /-- Bind the VCPU, the thread extra capability 0 names and the guest space
  extra capability 1 names, in one step. -/
  | vcpuBind
  /-- Undo the VCPU's binding. -/
  | vcpuUnbind
  /-- Read the VCPU registers a mask names. -/
  | vcpuReadRegisters
  /-- Write the VCPU registers a mask names, from the words after it. -/
  | vcpuWriteRegisters
  /-- Place a virtual interrupt (identifier, priority, group, `InjectFlags`)
  in a list register or the overflow set (D6, D9). -/
  | vcpuInject
  /-- Answer a virtual interrupt's `InterruptState` (VZ6.3). -/
  | vcpuQueryInterrupt
  /-- Take back a virtual interrupt still pending (VZ6.3); refused once the
  guest has acknowledged it. -/
  | vcpuWithdrawInterrupt
  /-- Inject the physical line of the interrupt handler extra capability 0
  names hardware-linked, as a virtual interrupt (D9). -/
  | vcpuLinkInterrupt
  /-- Undo a hardware link, giving the line back to its handler capability. -/
  | vcpuUnlinkInterrupt
  /-- Set the VCPU's one deadline (D6), 0 for none. -/
  | vcpuSetDeadline
  /-- Ask (1) or stop asking (0) to see a private virtual interrupt as an
  event exit (VZ6.6); one not asked for stays in the kernel. -/
  | vcpuWatchPrivate
  /-- Re-arm a private virtual interrupt the monitor asked to see (VZ6.6). -/
  | vcpuAcknowledgeEvent
  /-- Mint a line capability for one shared virtual interrupt of the VCPU's
  VM into an empty slot (D8). -/
  | interruptLineMint
  /-- Raise (level 1) or lower (level 0) the line's interrupt. -/
  | interruptLineSet
  /-- Issue group `index` of a translation unit into an empty slot (VZ2.4). -/
  | deviceGroupIssue
  /-- Bind the group extra capability 0 names to a device space or a guest
  space (VZ2.4, D17); a group bound elsewhere is moved, cut off first. -/
  | deviceGroupBind
  /-- Unbind the group extra capability 0 names. -/
  | deviceGroupUnbind
  /-- Map a frame at a device address in the device space extra capability 0
  names (on the frame; D14). -/
  | deviceFrameMap
  /-- Remove the frame's device mapping (on the frame, whose capability
  records it, D14.2). -/
  | deviceFrameUnmap
  /-- Merge an untyped's children back into it when none holds an object
  (VZ5.22); numbered here so the workstream's labels are assigned in one
  place. -/
  | untypedReclaim

/-- **The invocation label of each operation**: 67 to 90 and 93 to 97, after
the last label in use (66); 91 and 92 are WS-SX SX77.2's untyped description
and slot query. -/
noncomputable def HypervisorOp.label : HypervisorOp → Nat
  | .guestTableMap => 67 | .guestTableUnmap => 68 | .guestFrameMap => 69
  | .guestFrameUnmap => 70 | .guestFrameShare => 71 | .doorbellRegister => 72
  | .doorbellUnregister => 73 | .interruptRouteSet => 74 | .interruptRouteClear => 75
  | .vcpuBind => 76 | .vcpuUnbind => 77 | .vcpuReadRegisters => 78
  | .vcpuWriteRegisters => 79 | .vcpuInject => 80 | .vcpuQueryInterrupt => 81
  | .vcpuWithdrawInterrupt => 82 | .vcpuLinkInterrupt => 83 | .vcpuUnlinkInterrupt => 84
  | .vcpuSetDeadline => 85 | .vcpuWatchPrivate => 86 | .vcpuAcknowledgeEvent => 87
  | .interruptLineMint => 88 | .interruptLineSet => 89 | .deviceGroupIssue => 90
  | .deviceGroupBind => 93 | .deviceGroupUnbind => 94 | .deviceFrameMap => 95
  | .deviceFrameUnmap => 96 | .untypedReclaim => 97

/-- The operation a label names, `label`'s inverse. -/
noncomputable def HypervisorOp.ofLabel? : Nat → Option HypervisorOp
  | 67 => some .guestTableMap | 68 => some .guestTableUnmap | 69 => some .guestFrameMap
  | 70 => some .guestFrameUnmap | 71 => some .guestFrameShare | 72 => some .doorbellRegister
  | 73 => some .doorbellUnregister | 74 => some .interruptRouteSet
  | 75 => some .interruptRouteClear | 76 => some .vcpuBind | 77 => some .vcpuUnbind
  | 78 => some .vcpuReadRegisters | 79 => some .vcpuWriteRegisters | 80 => some .vcpuInject
  | 81 => some .vcpuQueryInterrupt | 82 => some .vcpuWithdrawInterrupt
  | 83 => some .vcpuLinkInterrupt | 84 => some .vcpuUnlinkInterrupt
  | 85 => some .vcpuSetDeadline | 86 => some .vcpuWatchPrivate
  | 87 => some .vcpuAcknowledgeEvent | 88 => some .interruptLineMint
  | 89 => some .interruptLineSet | 90 => some .deviceGroupIssue
  | 93 => some .deviceGroupBind | 94 => some .deviceGroupUnbind | 95 => some .deviceFrameMap
  | 96 => some .deviceFrameUnmap | 97 => some .untypedReclaim
  | _ => none

/-- Every operation, in label order. -/
noncomputable def HypervisorOp.all : List HypervisorOp :=
  [.guestTableMap, .guestTableUnmap, .guestFrameMap, .guestFrameUnmap, .guestFrameShare,
    .doorbellRegister, .doorbellUnregister, .interruptRouteSet, .interruptRouteClear,
    .vcpuBind, .vcpuUnbind, .vcpuReadRegisters, .vcpuWriteRegisters, .vcpuInject,
    .vcpuQueryInterrupt, .vcpuWithdrawInterrupt, .vcpuLinkInterrupt, .vcpuUnlinkInterrupt,
    .vcpuSetDeadline, .vcpuWatchPrivate, .vcpuAcknowledgeEvent, .interruptLineMint,
    .interruptLineSet, .deviceGroupIssue, .deviceGroupBind, .deviceGroupUnbind,
    .deviceFrameMap, .deviceFrameUnmap, .untypedReclaim]

/-- **The type of a capability an operation is invoked on or names**: one the
kernel has today (`CapType`), an object capability to a kind of §1, or a
target of §3. -/
inductive InterfaceCapType where
  /-- A capability type the kernel has today. -/
  | kernel (t : CapType)
  /-- An object capability to a hypervisor object. -/
  | object (t : HypervisorObjectType)
  /-- A virtual interrupt line. -/
  | interruptLine
  /-- A translation unit's control. -/
  | deviceControl
  /-- A group of requesters. -/
  | deviceGroup
  /-- A shared region. -/
  | sharedRegion

/-- **One message word an operation reads**, by what it means.  Words are read
in the order an operation lists them, from `x2` and then the IPC buffer, as
every invocation's are. -/
inductive ArgWord where
  /-- A guest physical address (39 bits, D5). -/
  | guestAddress
  /-- A device address in a device space. -/
  | deviceAddress
  /-- A `MapRights` word. -/
  | mapRights
  /-- Mapping attributes: 0 in this version, every other value refused, so a
  later attribute (WS-UR's uncached RAM) is never read from an old caller. -/
  | attributes
  /-- A doorbell's index, below `maxDoorbells`: the caller names the entry, so
  no operation searches the table. -/
  | doorbellIndex
  /-- A `DoorbellMatch` word. -/
  | doorbellMatch
  /-- The value a doorbell matches, read only when its match names one. -/
  | matchValue
  /-- An interrupt route's index, below `maxInterruptRoutes`. -/
  | routeIndex
  /-- A virtual interrupt identifier. -/
  | virtualInterrupt
  /-- A virtual interrupt's priority (the GIC's eight bits). -/
  | priority
  /-- A virtual interrupt's group (0 or 1). -/
  | group
  /-- An `InjectFlags` word. -/
  | injectFlags
  /-- A VCPU register mask. -/
  | registerMask
  /-- A counter value, 0 for none. -/
  | deadline
  /-- 1 to ask for a private interrupt's events, 0 to stop. -/
  | enable
  /-- A line's level: 0 lowers it, 1 raises it. -/
  | level
  /-- A translation unit's group index. -/
  | groupIndex
  /-- The destination slot's index in the CNode extra capability 0 names, as
  `IRQControl_Get` reads it. -/
  | destIndex
  /-- The destination's depth. -/
  | destDepth

/-- `CapType` of an object capability to a kernel object of kind `k`. -/
noncomputable def kernelObject (k : KernelObjectType) : InterfaceCapType :=
  .kernel (.object (some k))

/-- **The capability types an operation is invoked on.**  The guest frame map
and unmap take a frame or a shared region; the group bind and unbind take a
device space or a guest space (D17); every other operation takes one. -/
noncomputable def HypervisorOp.invokedOn : HypervisorOp → List InterfaceCapType
  | .guestTableMap | .guestTableUnmap => [kernelObject .pageTable]
  | .guestFrameMap | .guestFrameUnmap => [kernelObject .frame, .sharedRegion]
  | .guestFrameShare => [kernelObject .frame]
  | .doorbellRegister | .doorbellUnregister | .interruptRouteSet
  | .interruptRouteClear => [.object .guestSpace]
  | .vcpuBind | .vcpuUnbind | .vcpuReadRegisters | .vcpuWriteRegisters | .vcpuInject
  | .vcpuQueryInterrupt | .vcpuWithdrawInterrupt | .vcpuLinkInterrupt
  | .vcpuUnlinkInterrupt | .vcpuSetDeadline | .vcpuWatchPrivate | .vcpuAcknowledgeEvent
  | .interruptLineMint => [.object .vcpu]
  | .interruptLineSet => [.interruptLine]
  | .deviceGroupIssue => [.deviceControl]
  | .deviceGroupBind | .deviceGroupUnbind => [.object .deviceSpace, .object .guestSpace]
  | .deviceFrameMap | .deviceFrameUnmap => [kernelObject .frame]
  | .untypedReclaim => [kernelObject .untyped]

/-- **The right the invoked capability must carry**, by the kernel's rule
(`operationRequiredRight`): an operation that writes kernel state carries the
write right, and a read the read right.  The frame maps and unmaps take none,
as `Page_Map` and `Page_Unmap` take none: the frame capability's rights mask
the mapping's instead (`MapRights`).  The share takes the grant right, since
it hands authority over the frame to another holder.  The reclaim takes none,
as `Untyped_Retype` takes none. -/
noncomputable def HypervisorOp.requiredRight : HypervisorOp → Option AccessRight
  | .guestFrameMap | .guestFrameUnmap | .deviceFrameMap | .deviceFrameUnmap
  | .untypedReclaim => none
  | .guestFrameShare => some .grant
  | .vcpuReadRegisters | .vcpuQueryInterrupt => some .read
  | _ => some .write

/-- **The message words an operation reads**, in order.  `vcpuWriteRegisters`
reads one value after its mask for each register the mask names
(`trailingValues`), and those are not listed here. -/
noncomputable def HypervisorOp.args : HypervisorOp → List ArgWord
  | .guestTableMap => [.guestAddress]
  | .guestTableUnmap | .guestFrameUnmap => []
  | .guestFrameMap => [.guestAddress, .mapRights, .attributes]
  | .guestFrameShare => [.destIndex, .destDepth]
  | .doorbellRegister => [.doorbellIndex, .guestAddress, .doorbellMatch, .matchValue]
  | .doorbellUnregister => [.doorbellIndex]
  | .interruptRouteSet => [.routeIndex, .virtualInterrupt]
  | .interruptRouteClear => [.routeIndex]
  | .vcpuBind | .vcpuUnbind => []
  | .vcpuReadRegisters | .vcpuWriteRegisters => [.registerMask]
  | .vcpuInject => [.virtualInterrupt, .priority, .group, .injectFlags]
  | .vcpuQueryInterrupt | .vcpuWithdrawInterrupt => [.virtualInterrupt]
  | .vcpuLinkInterrupt => [.virtualInterrupt, .priority]
  | .vcpuUnlinkInterrupt => []
  | .vcpuSetDeadline => [.deadline]
  | .vcpuWatchPrivate => [.virtualInterrupt, .enable]
  | .vcpuAcknowledgeEvent => [.virtualInterrupt]
  | .interruptLineMint => [.virtualInterrupt, .destIndex, .destDepth]
  | .interruptLineSet => [.level]
  | .deviceGroupIssue => [.groupIndex, .destIndex, .destDepth]
  | .deviceGroupBind | .deviceGroupUnbind => []
  | .deviceFrameMap => [.deviceAddress, .mapRights, .attributes]
  | .deviceFrameUnmap | .untypedReclaim => []

/-- Whether the words after the listed ones are register values, one for each
register the mask names. -/
noncomputable def HypervisorOp.trailingValues : HypervisorOp → Bool
  | .vcpuWriteRegisters => true
  | _ => false

/-- **The extra capabilities an operation names**, in order. -/
noncomputable def HypervisorOp.extraCaps : HypervisorOp → List InterfaceCapType
  | .guestTableMap | .guestFrameMap => [.object .guestSpace]
  | .guestFrameShare | .interruptLineMint | .deviceGroupIssue => [kernelObject .cnode]
  | .doorbellRegister => [kernelObject .notification]
  | .interruptRouteSet => [.object .vcpu]
  | .vcpuBind => [kernelObject .tcb, .object .guestSpace]
  | .vcpuLinkInterrupt | .vcpuUnlinkInterrupt => [.kernel .irqHandler]
  | .deviceGroupBind | .deviceGroupUnbind => [.deviceGroup]
  | .deviceFrameMap => [.object .deviceSpace]
  | _ => []

/-- **The right each extra capability must carry**, in `extraCaps`' order:
the write right for an object the operation changes or binds (a guest space,
a VCPU, a thread, a group, a device space) and for a notification it will
signal (seL4's send right); none for a destination CNode, which seL4's
`lookupTargetSlot` reads with no right, and none for an IRQ handler, which
seL4 checks for none. -/
noncomputable def HypervisorOp.extraCapRights : HypervisorOp → List (Option AccessRight)
  | .guestTableMap | .guestFrameMap | .doorbellRegister | .interruptRouteSet
  | .deviceGroupBind | .deviceGroupUnbind | .deviceFrameMap => [some .write]
  | .vcpuBind => [some .write, some .write]
  | .guestFrameShare | .interruptLineMint | .deviceGroupIssue | .vcpuLinkInterrupt
  | .vcpuUnlinkInterrupt => [none]
  | _ => []

/-- Whether a successful call answers message words: the register read one
per register the mask names, the query one (`InterruptState.word`); every
other operation answers none. -/
noncomputable def HypervisorOp.returnsMessage : HypervisorOp → Bool
  | .vcpuReadRegisters | .vcpuQueryInterrupt => true
  | _ => false

/-- **The most message words an operation reads**: its listed words, and for a
register write one value for every register.  At most `vcpuRegisterCount + 1`,
inside seL4's 120 message registers (`maxMessageWords_le`). -/
noncomputable def HypervisorOp.maxMessageWords (op : HypervisorOp) : Nat :=
  op.args.length + (if op.trailingValues then vcpuRegisterCount else 0)

end SeLe4n.Kernel.Hypervisor
