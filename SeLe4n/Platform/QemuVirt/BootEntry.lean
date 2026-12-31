-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Platform.FFI
import SeLe4n.Platform.QemuVirt.Contract

/-!
# QEMU `virt` — the device-tree boot (WS-BP BP8.1)

The `virt` image's counterpart of `Platform.FFI.bootAndInitialiseRPi5FromDtbOrHalt`:
parse the firmware's device tree with the verified parser, check the board
against this binding, map its RAM outside the kernel's extent, and boot — or
halt every PE.

The *checks* are the RPi5 bridge's own predicates, not copies of them:
`Boot.deviceTreeCoversMachineConfig` for the RAM and
`Boot.deviceTreeCoversMmioRegions` for the devices, so "does this board match
the binding" has one answer for both boards and differs only in the binding it
is asked about.  What differs is the binding's shape: `virt` is one fixed
configuration, so the initial objects are a list rather than a function of a
RAM variant, and the RAM the boot maps is `qemuVirtBootRamExtensions` whatever
the account.

The refusal type is the RPi5 bridge's (`Platform.FFI.DeviceTreeBootRefusal`):
an unparseable blob and a board that is not this image's are the same two
refusals on either board.
-/

namespace SeLe4n.Platform.QemuVirt

open SeLe4n.Platform.Boot
open SeLe4n.Platform.FFI

/-- The pure half: parse the blob, check the board — the RAM the binding
    declares and the three MMIO windows, each as the device it must be — and
    produce the configuration the checked boot runs on.  The device tree does
    not describe the hardware the kernel programs: `bindPlatformConfig` binds
    the binding's own machine configuration. -/
def qemuVirtPlatformConfigFromDtb (blob : ByteArray) (initialObjects : List ObjectEntry)
    (bootVSpaceRoot : Option BootVSpaceRootEntry) :
    Except DeviceTreeBootRefusal PlatformConfig :=
  match SeLe4n.Platform.DeviceTree.fromDtbFull blob qemuVirtMachineConfig.physicalAddressWidth with
  | .error e => .error (.unparseableBlob e)
  | .ok dt =>
      if deviceTreeCoversMachineConfig dt qemuVirtMachineConfig
          && deviceTreeCoversMmioRegions dt qemuVirtRequiredMmioWindows then
        .ok (PlatformConfig.fromDeviceTree dt initialObjects bootVSpaceRoot)
      else
        .error .boardDoesNotMatchBinding

/-- The checked platform boot at the `virt` binding — the platform a
    definition, not an argument the exported entry could vary. -/
@[inline] def bootAndInitialiseQemuVirt (config : PlatformConfig) : BaseIO (Except String SeLe4n.Model.SystemState) :=
  bootAndInitialisePlatform QemuVirtPlatform (some completePhysicalWrites) config

/-- The `virt` boot is the generic one at this binding. -/
theorem bootAndInitialiseQemuVirt_eq (config : PlatformConfig) :
    bootAndInitialiseQemuVirt config =
      bootAndInitialisePlatform QemuVirtPlatform (some completePhysicalWrites) config := rfl

/-- The `virt` boot with its failure handled: a refused boot halts every PE. -/
def bootAndInitialiseQemuVirtOrHalt (config : PlatformConfig) : BaseIO Unit := do
  match ← bootAndInitialiseQemuVirt config with
  | .ok _ => pure ()
  | .error _ => ffiFatalHaltAll FatalCode.bootRefused

/-- **A boot that commits and returns `.ok` never halts**: the halting boot is
    its commit (`Platform.FFI.bootAndInitialiseRPi5OrHalt_of_ok`). -/
theorem bootAndInitialiseQemuVirtOrHalt_of_ok {config : PlatformConfig} {a c : BaseIO Unit}
    {r : BaseIO UInt64} {b : UInt64 → BaseIO Unit} {z : UInt64 → SeLe4n.Model.SystemState}
    (h : bootAndInitialiseQemuVirt config =
      (do a; let w ← r; b w; c; pure (Except.ok (z w)))) :
    bootAndInitialiseQemuVirtOrHalt config = (do a; let w ← r; b w; c) := by
  unfold bootAndInitialiseQemuVirtOrHalt
  rw [h]
  rfl

/-- The debug build's `virt` boot: the checked boot at the binding that keeps
    the console (`ConsoleKept QemuVirtPlatform`), its failure handled. -/
def bootAndInitialiseQemuVirtConsoleKeptOrHalt (config : PlatformConfig) : BaseIO Unit := do
  match ← bootAndInitialisePlatform (ConsoleKept QemuVirtPlatform) (some completePhysicalWrites)
      config with
  | .ok _ => pure ()
  | .error _ => ffiFatalHaltAll FatalCode.bootRefused

/-- The shipped `virt` device-tree boot: an accepted board's RAM outside the
    kernel's extent is mapped first, while every secondary is still parked,
    then the deployment is installed; a refused blob halts every PE. -/
def bootAndInitialiseQemuVirtHandedOverFromDtbOrHalt (blob : ByteArray)
    (initialObjects : List ObjectEntry) (bootVSpaceRoot : Option BootVSpaceRootEntry) :
    BaseIO Unit :=
  match qemuVirtPlatformConfigFromDtb blob initialObjects bootVSpaceRoot with
  | .error _ => ffiFatalHaltAll FatalCode.deviceTreeRefused
  | .ok config => do
      extendBootRamMap qemuVirtBootRamExtensions
      bootAndInitialiseQemuVirtOrHalt config

/-- The debug build's `virt` device-tree boot: the same board check, at the
    binding that keeps the console. -/
def bootAndInitialiseQemuVirtConsoleKeptFromDtbOrHalt (blob : ByteArray)
    (initialObjects : List ObjectEntry) (bootVSpaceRoot : Option BootVSpaceRootEntry) :
    BaseIO Unit :=
  match qemuVirtPlatformConfigFromDtb blob initialObjects bootVSpaceRoot with
  | .error _ => ffiFatalHaltAll FatalCode.deviceTreeRefused
  | .ok config => do
      extendBootRamMap qemuVirtBootRamExtensions
      bootAndInitialiseQemuVirtConsoleKeptOrHalt config

/-- **The `virt` hardware boot's only correct call** — what
    `lean_kernel_main_qemu_virt` (`QemuVirt.kernelMain`) is, and what
    `SeLe4n/Testing/BootEntryContract.lean` holds that entry to.  The console
    word selects the shipped boot or the debug one, as on the Raspberry Pi 5
    (`Platform.FFI.bootAndInitialiseRPi5FromDtbOrHalt`); any other word halts
    every PE. -/
def bootAndInitialiseQemuVirtFromDtbOrHalt (blob : ByteArray) (console : UInt8)
    (initialObjects : Bool → List ObjectEntry) (bootVSpaceRoot : Option BootVSpaceRootEntry) :
    BaseIO Unit :=
  if console = consoleWordHandedOver then
    bootAndInitialiseQemuVirtHandedOverFromDtbOrHalt blob (initialObjects false) bootVSpaceRoot
  else if console = consoleWordKept then
    bootAndInitialiseQemuVirtConsoleKeptFromDtbOrHalt blob (initialObjects true) bootVSpaceRoot
  else
    ffiFatalHaltAll FatalCode.consoleModeRefused

/-- A console word the HAL never writes boots nothing. -/
theorem bootAndInitialiseQemuVirtFromDtbOrHalt_consoleRefused (blob : ByteArray)
    (console : UInt8) (initialObjects : Bool → List ObjectEntry)
    (bootVSpaceRoot : Option BootVSpaceRootEntry)
    (h₀ : console ≠ consoleWordHandedOver) (h₁ : console ≠ consoleWordKept) :
    bootAndInitialiseQemuVirtFromDtbOrHalt blob console initialObjects bootVSpaceRoot =
      ffiFatalHaltAll FatalCode.consoleModeRefused := by
  unfold bootAndInitialiseQemuVirtFromDtbOrHalt
  rw [ite_eq_right h₀, ite_eq_right h₁]

/-- A refused blob boots nothing — every PE halts (the shipped word's path). -/
theorem bootAndInitialiseQemuVirtFromDtbOrHalt_refused (blob : ByteArray)
    (initialObjects : Bool → List ObjectEntry)
    (bootVSpaceRoot : Option BootVSpaceRootEntry) (e : DeviceTreeBootRefusal)
    (h : qemuVirtPlatformConfigFromDtb blob (initialObjects false) bootVSpaceRoot = .error e) :
    bootAndInitialiseQemuVirtFromDtbOrHalt blob consoleWordHandedOver initialObjects
        bootVSpaceRoot =
      ffiFatalHaltAll FatalCode.deviceTreeRefused := by
  unfold bootAndInitialiseQemuVirtFromDtbOrHalt bootAndInitialiseQemuVirtHandedOverFromDtbOrHalt
  rw [ite_eq_left rfl, h]

/-- An accepted board maps its RAM and boots through the checked entry, and
    nothing else (the shipped word's path). -/
theorem bootAndInitialiseQemuVirtFromDtbOrHalt_accepted (blob : ByteArray)
    (initialObjects : Bool → List ObjectEntry)
    (bootVSpaceRoot : Option BootVSpaceRootEntry) (config : PlatformConfig)
    (h : qemuVirtPlatformConfigFromDtb blob (initialObjects false) bootVSpaceRoot = .ok config) :
    bootAndInitialiseQemuVirtFromDtbOrHalt blob consoleWordHandedOver initialObjects
        bootVSpaceRoot =
      (do
        extendBootRamMap qemuVirtBootRamExtensions
        bootAndInitialiseQemuVirtOrHalt config) := by
  unfold bootAndInitialiseQemuVirtFromDtbOrHalt bootAndInitialiseQemuVirtHandedOverFromDtbOrHalt
  rw [ite_eq_left rfl, h]

/-- An accepted configuration is the device tree's account around the caller's
    half — and the account covered this binding's RAM and devices. -/
theorem qemuVirtPlatformConfigFromDtb_ok_eq_fromDeviceTree (blob : ByteArray)
    (initialObjects : List ObjectEntry)
    (bootVSpaceRoot : Option BootVSpaceRootEntry) (config : PlatformConfig)
    (h : qemuVirtPlatformConfigFromDtb blob initialObjects bootVSpaceRoot = .ok config) :
    ∃ dt, (deviceTreeCoversMachineConfig dt qemuVirtMachineConfig
        && deviceTreeCoversMmioRegions dt qemuVirtRequiredMmioWindows) = true ∧
      config = PlatformConfig.fromDeviceTree dt initialObjects bootVSpaceRoot := by
  unfold qemuVirtPlatformConfigFromDtb at h
  split at h
  · cases h
  · rename_i dt _
    split at h
    · rename_i hCov
      cases h
      exact ⟨dt, hCov, rfl⟩
    · cases h

/-- A board whose device tree does not cover the binding's RAM and devices is
    refused, whatever else the blob says. -/
theorem qemuVirtPlatformConfigFromDtb_refuses_foreign_board (blob : ByteArray)
    (initialObjects : List ObjectEntry)
    (bootVSpaceRoot : Option BootVSpaceRootEntry) (dt : SeLe4n.Platform.DeviceTree)
    (hParse : SeLe4n.Platform.DeviceTree.fromDtbFull blob
      qemuVirtMachineConfig.physicalAddressWidth = .ok dt)
    (hCov : (deviceTreeCoversMachineConfig dt qemuVirtMachineConfig
        && deviceTreeCoversMmioRegions dt qemuVirtRequiredMmioWindows) = false) :
    qemuVirtPlatformConfigFromDtb blob initialObjects bootVSpaceRoot =
      .error .boardDoesNotMatchBinding := by
  unfold qemuVirtPlatformConfigFromDtb
  rw [hParse]
  simp only [hCov, Bool.false_eq_true, ↓reduceIte]

end SeLe4n.Platform.QemuVirt
