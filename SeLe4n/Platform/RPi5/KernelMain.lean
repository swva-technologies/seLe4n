-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Platform.RPi5.Deployment

/-!
# Raspberry Pi 5 — the hardware boot entry (WS-BP BP4.1, BP4.4)

`rust_boot_main` calls `lean_kernel_main(dtb, console)` once, on the boot
core, after the library initializer (`rust/sele4n-hal/src/lean_entry.rs`).  This
module is that symbol.

`console` is the image's console setting (`lean_entry::CONSOLE_KEPT`, the HAL's
`kernel_console` feature): `consoleWordHandedOver` from a shipped image, which
boots the deployment that hands the console's page to the root task, and
`consoleWordKept` from a debug image, which boots the binding that keeps it
(`ConsoleKept RPi5Platform`); any other word halts every PE
(`kernelMain_consoleRefused`).

The argument is the firmware's flattened device tree, copied by the HAL into a
Lean `ByteArray` (WS-BP BP4.3; an unreadable pointer is handed over as the empty
array, which the parser refuses).  The entry is the device-tree boot with its
failure handled, `Platform.FFI.bootAndInitialiseRPi5FromDtbOrHalt`, applied to
that blob and to BP3's deployment — whose objects are a function of the variant
the parse selects (WS-BP BP4.7) — and nothing else.  That is not a style
choice: `SeLe4n/Testing/BootEntryContract.lean` requires exactly this program,
decided by the elaborator, so an entry that sequenced another action around the
boot, installed state beside it, or booted a blob it did not receive would fail
to build.

What the device tree decides is whether this is a Raspberry Pi 5 and which RAM
variant it is.  A blob the verified parser refuses, or a board that does not
cover the binding's RAM and MMIO, halts every PE (`kernelMain_refuses`).  An
accepted board boots the deployment on the variant its account selects, and
nothing on that path can halt (`kernelMain_installs`): the deployment is proved
to boot on every member of the family (`bootAndInitialiseRPi5_rpi5PlatformConfigFor`),
and the variant validated and the variant installed are one value
(`rpi5PlatformConfigFromDtb_ok_binds_detected_variant`).
-/

namespace SeLe4n.Platform.RPi5

/-- The hardware boot entry: `lean_kernel_main`.

`dtb` is the firmware's device tree and `console` the image's console
setting, at the type `BootEntryContract.expectedBootEntryType` pins
(`ByteArray → UInt8 → BaseIO Unit`); the HAL owns the copy and hands its one
reference over. -/
@[export lean_kernel_main]
def kernelMain (dtb : ByteArray) (console : UInt8) : BaseIO Unit :=
  Platform.FFI.bootAndInitialiseRPi5FromDtbOrHalt dtb console rpi5InitialObjectsFor
    rpi5ConsoleKeptInitialObjectsFor none

/-- **A console word the HAL never writes boots nothing**: every PE halts
before the device tree is read. -/
theorem kernelMain_consoleRefused (dtb : ByteArray) (console : UInt8)
    (h₀ : console ≠ consoleWordHandedOver) (h₁ : console ≠ consoleWordKept) :
    kernelMain dtb console =
      Platform.FFI.ffiFatalHaltAll Platform.FFI.FatalCode.consoleModeRefused :=
  Platform.FFI.bootAndInitialiseRPi5FromDtbOrHalt_consoleRefused _ _ _ _ _ h₀ h₁

/-- **A debug image boots the binding that keeps the console**, on the debug
deployment, which hands out no untyped over it. -/
theorem kernelMain_kept (dtb : ByteArray) :
    kernelMain dtb consoleWordKept =
      Platform.FFI.bootAndInitialiseRPi5ConsoleKeptFromDtbOrHalt dtb
        rpi5ConsoleKeptInitialObjectsFor none :=
  Platform.FFI.bootAndInitialiseRPi5FromDtbOrHalt_kept _ _ _ _

/-- **WS-BP BP4.4**: a device tree the bridge refuses — unparseable, or a board
that is not the one this image was built for — boots nothing: every PE halts. -/
theorem kernelMain_refuses (dtb : ByteArray) (e : Platform.FFI.DeviceTreeBootRefusal)
    (h : Platform.FFI.rpi5PlatformConfigFromDtb dtb rpi5InitialObjectsFor none =
      .error e) :
    kernelMain dtb consoleWordHandedOver =
      Platform.FFI.ffiFatalHaltAll Platform.FFI.FatalCode.deviceTreeRefused :=
  Platform.FFI.bootAndInitialiseRPi5FromDtbOrHalt_unparseable dtb rpi5InitialObjectsFor
    rpi5ConsoleKeptInitialObjectsFor none e h

/-- **WS-BP BP4.4**: a device tree the bridge accepts installs the deployment's
boot state on the variant the board's account selects, and the binding's
labeling context, and nothing else — the physical writes the boot owes performed
first and the state installed with its ledger drained (WS-SX SX5.3, D15) and
with the level the kernel runs at, read off `CurrentEL`, recorded (WS-VZ
VZ1.3) — the halting boot's halt arm is never taken
on it (`bootAndInitialiseRPi5OrHalt_rpi5PlatformConfigFor`, over every
account).  **WS-BP BP4.6**: first it maps that configuration's RAM outside the
kernel's reserved extent (since BP7.10, the first gigabyte's part the firmware
reported as well as the variant's above it) — the same configuration the
installed state is of.  **WS-BP BP4.7**: and the installed state's objects are
that configuration's too (`rpi5InitialObjectsFor`), so the RAM just mapped is
the RAM the root task's untypeds describe (`rpi5RootTaskUntypeds_regions`,
`rpi5DeploymentBootStateAt_untypedInstalled`). -/
theorem kernelMain_installs (dtb : ByteArray) (config : Platform.Boot.PlatformConfig)
    (h : Platform.FFI.rpi5PlatformConfigFromDtb dtb rpi5InitialObjectsFor none =
      .ok config) :
    kernelMain dtb consoleWordHandedOver =
      (do
        Platform.FFI.extendBootRamMap
          (rpi5BootRamExtensions (rpi5VariantFor config.machineConfig))
        Platform.FFI.completePhysicalWrites
          (rpi5DeploymentBootStateAt (rpi5VariantFor config.machineConfig)).state.drainedPhysicalWrites
        let level ← SeLe4n.Kernel.Architecture.AArch64.readCurrentLevel
        Platform.FFI.initialiseKernelState
          ((Platform.Boot.drainBootPhysicalWrites
            (rpi5DeploymentBootStateAt (rpi5VariantFor config.machineConfig))).state.withKernelLevel
              (SeLe4n.Kernel.Architecture.ExceptionLevel.ofRunningLevelWord level))
        Platform.FFI.initialiseKernelLabelingContext
          (PlatformBinding.labeling (platform := RPi5Platform))) := by
  unfold kernelMain
  rw [Platform.FFI.bootAndInitialiseRPi5FromDtbOrHalt_accepted dtb rpi5InitialObjectsFor
      rpi5ConsoleKeptInitialObjectsFor none config h,
    rpi5PlatformConfigFromDtb_deployment_ok dtb config h,
    bootAndInitialiseRPi5OrHalt_rpi5PlatformConfigFor]
  have e : (rpi5PlatformConfigFor config.machineConfig).machineConfig = config.machineConfig := rfl
  rw [e]
  rfl

/-- **WS-BP BP4.4**: ...and the state it installs satisfies the proof-layer
invariant bundle, whichever variant the device tree selected and whatever level
the kernel runs at (WS-VZ VZ1.3: `level` is the `CurrentEL` word the install
reads). -/
theorem kernelMain_installs_invariantBundle (config : Platform.Boot.PlatformConfig)
    (level : UInt64) :
    SeLe4n.Kernel.Architecture.proofLayerInvariantBundle
      ((Platform.Boot.drainBootPhysicalWrites
        (rpi5DeploymentBootStateAt (rpi5VariantFor config.machineConfig))).state.withKernelLevel
          (SeLe4n.Kernel.Architecture.ExceptionLevel.ofRunningLevelWord level)) :=
  SeLe4n.Kernel.Architecture.proofLayerInvariantBundle_withKernelLevel _
    (rpi5DeploymentBootStateAt_invariantBridge _ (rpi5VariantFor_admissible _))

end SeLe4n.Platform.RPi5
