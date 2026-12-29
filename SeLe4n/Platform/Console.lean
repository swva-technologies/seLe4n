-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Platform.Contract

/-!
# Who holds the board's console

A board's console is a device like any other, and the shipped kernel treats it
as one: it does not drive it after boot, and the boot hands its page to a user
program as a device untyped, with its interrupt issued through the interrupt
control capability like any other line.  seL4 does the same with printing
configured out (`CONFIG_PRINTING`).  A debug build keeps the console as a
kernel device instead, so the kernel can report what it is doing.

**One setting decides both halves.**  The HAL's Cargo feature
`kernel_console` decides whether the image carries any console code, and it
passes the same decision to the Lean boot entry as one word
(`consoleWordKept`, `consoleWordHandedOver`; `lean_entry::CONSOLE_KEPT`).  The
boot entry boots the shipped binding on `consoleWordHandedOver` and
`ConsoleKept` of it on `consoleWordKept`, and halts on any other word, so the
printing and the boot's `kernelDevices` cannot disagree.

**Generic over the board.**  A board's binding is the shipped one, with the
console handed out: its `kernelDevices` leave the console out, its boot root
does not map it, and its deployment gives the root task a device untyped over
the console's page.  `ConsoleBinding` names what a debug build adds back — the
console's page and the boot root that maps it — and `ConsoleKept` is that
debug binding for any board that provides one.
-/

namespace SeLe4n.Platform

/-- The word a debug image passes: the kernel keeps the console. -/
@[inline] def consoleWordKept : UInt8 := 1

/-- The word a shipped image passes: the boot hands the console out. -/
@[inline] def consoleWordHandedOver : UInt8 := 0

/-- **What a debug build adds back to a board's binding.**  The console's
    page, a whole number of pages because a mapping is a page and the debug
    build's clearance (`Boot.untypedClearOfKernelDevices`) keeps every untyped
    off the whole of it; its interrupt line; and the boot root that maps it
    with the kernel's own pages, which must keep off the labeling's witnesses
    as the shipped root does. -/
class ConsoleBinding (platform : Type) [PlatformBinding platform] where
  /-- The console's register page, as a device region of whole pages. -/
  console : SeLe4n.MemoryRegion
  /-- The console's page is whole pages. -/
  consoleWholePages :
    console.base.toNat % SeLe4n.pageBytes = 0 ∧ console.size % SeLe4n.pageBytes = 0 ∧
      0 < console.size
  /-- The console's interrupt line. -/
  consoleInterrupt : Nat
  /-- The boot root of the debug build: the shipped root and the console. -/
  keptBootVSpaceRoot : Option BootVSpaceRootEntry
  /-- The debug root keeps off the labeling's witnesses, as
      `PlatformBinding.witnessesOffBootVSpaceRoot` says of the shipped one. -/
  keptWitnessesOff :
    keptBootVSpaceRoot.all (fun root =>
      (PlatformBinding.deploymentLabeling (platform := platform)).separatedLower.toNat !=
          root.id.toNat &&
        (PlatformBinding.deploymentLabeling (platform := platform)).separatedUpper.toNat !=
          root.id.toNat) = true

/-- A machine configuration with the console among the devices the kernel
    drives. -/
@[inline] def keepConsole (console : SeLe4n.MemoryRegion) (mc : SeLe4n.MachineConfig) :
    SeLe4n.MachineConfig :=
  { mc with kernelDevices := mc.kernelDevices ++ [console] }

/-- Keeping the console changes nothing but the kernel's devices. -/
theorem keepConsole_declaredCoreCount (console : SeLe4n.MemoryRegion) (mc : SeLe4n.MachineConfig) :
    (keepConsole console mc).declaredCoreCount = mc.declaredCoreCount := rfl

/-- Keeping the console leaves the machine configuration's well-formedness
    alone: it reads the memory map, not the kernel's devices. -/
theorem keepConsole_wellFormed (console : SeLe4n.MemoryRegion) (mc : SeLe4n.MachineConfig) :
    (keepConsole console mc).wellFormed = mc.wellFormed := rfl

/-- Keeping the console leaves the interrupt lines alone. -/
theorem keepConsole_interruptLineCount (console : SeLe4n.MemoryRegion)
    (mc : SeLe4n.MachineConfig) :
    (keepConsole console mc).interruptLineCount = mc.interruptLineCount := rfl

/-- The console is a device the kernel drives once kept. -/
theorem console_mem_keepConsole (console : SeLe4n.MemoryRegion) (mc : SeLe4n.MachineConfig) :
    console ∈ (keepConsole console mc).kernelDevices := by
  simp [keepConsole]

/-- **A deployment's memory partitions with the console's page in the boot
    label's memory** (the first partition): the label whose untyped the boot
    hands over the console in (`Boot.untypedLabelled`).  The page is device
    memory, so no RAM untyped of any label meets it. -/
def withConsolePartition (console : SeLe4n.MemoryRegion) :
    List (List (Nat × Nat)) → List (List (Nat × Nat))
  | [] => [[(console.base.toNat, console.size)]]
  | lower :: rest => (lower ++ [(console.base.toNat, console.size)]) :: rest

/-- **The debug build's binding of a board**: the board's own, with the
    console kept as a kernel device and mapped by the kernel's boot root. -/
structure ConsoleKept (platform : Type) : Type where

/-- `ConsoleKept p` is `p`'s binding with the console added back: among the
    kernel's devices on every configuration it binds, and in its boot root.
    Everything else — the cores, the labeling, the id ranges, the memory
    partitions, the root server — is `p`'s. -/
instance consoleKeptBinding (platform : Type) [PlatformBinding platform]
    [ConsoleBinding platform] : PlatformBinding (ConsoleKept platform) :=
  { (inferInstance : PlatformBinding platform) with
    name := PlatformBinding.name (platform := platform) ++ " (console kept)"
    machineConfig := keepConsole (ConsoleBinding.console (platform := platform))
      (PlatformBinding.machineConfig (platform := platform))
    declaredCoreCountAgrees := PlatformBinding.declaredCoreCountAgrees (platform := platform)
    bindMachineConfig := fun board => keepConsole (ConsoleBinding.console (platform := platform))
      (PlatformBinding.bindMachineConfig (platform := platform) board)
    bindMachineConfig_declaredCoreCount :=
      PlatformBinding.bindMachineConfig_declaredCoreCount (platform := platform)
    bootVSpaceRoot := ConsoleBinding.keptBootVSpaceRoot (platform := platform)
    witnessesOffBootVSpaceRoot := ConsoleBinding.keptWitnessesOff (platform := platform) }

/-- **In a debug build the console is a kernel device on every configuration
    the binding installs**, so the boot's clearance keeps every untyped off
    it (`Boot.untypedClearOfKernelDevices`, over its whole pages). -/
theorem consoleKept_console_mem (platform : Type) [PlatformBinding platform]
    [ConsoleBinding platform] (board : SeLe4n.MachineConfig) :
    ConsoleBinding.console (platform := platform) ∈
      (PlatformBinding.bindMachineConfig (platform := ConsoleKept platform) board).kernelDevices :=
  console_mem_keepConsole _ _

end SeLe4n.Platform
