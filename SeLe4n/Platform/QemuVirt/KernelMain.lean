-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Platform.QemuVirt.Deployment

/-!
# QEMU `virt` — the hardware boot entry (WS-BP BP8.1)

`rust_boot_main` on an image built with `board_qemu_virt` calls
`lean_kernel_main_qemu_virt(dtb, console)` once, on the boot core, after the library
initializer — where the RPi5 image calls `lean_kernel_main`
(`rust/sele4n-hal/src/lean_entry.rs` selects the one its board names, by
`cfg`).  Both entries are in every archive, because both modules are in the
library root; the HAL's `cfg` decides which one a given image calls.

The entry is the `virt` device-tree boot with its failure handled, on the
firmware's blob and this deployment, and nothing else —
`SeLe4n/Testing/BootEntryContract.lean` holds it to exactly that program, as it
holds `lean_kernel_main` to the RPi5's.
-/

namespace SeLe4n.Platform.QemuVirt

/-- The `virt` hardware boot entry: `lean_kernel_main_qemu_virt`.  `console`
    is the image's console setting (`lean_entry::CONSOLE_KEPT`). -/
@[export lean_kernel_main_qemu_virt]
def kernelMain (dtb : ByteArray) (console : UInt8) : BaseIO Unit :=
  bootAndInitialiseQemuVirtFromDtbOrHalt dtb console qemuVirtInitialObjectsForConsole none

/-- A console word the HAL never writes boots nothing. -/
theorem kernelMain_consoleRefused (dtb : ByteArray) (console : UInt8)
    (h₀ : console ≠ consoleWordHandedOver) (h₁ : console ≠ consoleWordKept) :
    kernelMain dtb console =
      Platform.FFI.ffiFatalHaltAll Platform.FFI.FatalCode.consoleModeRefused :=
  bootAndInitialiseQemuVirtFromDtbOrHalt_consoleRefused _ _ _ _ h₀ h₁

/-- A device tree the bridge refuses boots nothing: every PE halts. -/
theorem kernelMain_refuses (dtb : ByteArray) (e : Platform.FFI.DeviceTreeBootRefusal)
    (h : qemuVirtPlatformConfigFromDtb dtb qemuVirtInitialObjects none =
      .error e) :
    kernelMain dtb consoleWordHandedOver =
      Platform.FFI.ffiFatalHaltAll Platform.FFI.FatalCode.deviceTreeRefused :=
  bootAndInitialiseQemuVirtFromDtbOrHalt_refused dtb qemuVirtInitialObjectsForConsole none e h

/-- A device tree the bridge accepts maps the board's RAM outside the kernel's
    extent, then installs the deployment's boot state, with the level the kernel
    runs at read off `CurrentEL` and recorded (WS-VZ VZ1.3), and the binding's
    labeling, and nothing else (the boot's owed physical writes are performed
    first and the installed state is the drained one, design D15) — the halt arm is never taken on it. -/
theorem kernelMain_installs (dtb : ByteArray) (config : Platform.Boot.PlatformConfig)
    (h : qemuVirtPlatformConfigFromDtb dtb qemuVirtInitialObjects none =
      .ok config) :
    kernelMain dtb consoleWordHandedOver =
      (do
        Platform.FFI.extendBootRamMap qemuVirtBootRamExtensions
        Platform.FFI.completePhysicalWrites
          qemuVirtDeploymentBootState.state.drainedPhysicalWrites
        let level ← SeLe4n.Kernel.Architecture.AArch64.readCurrentLevel
        Platform.FFI.initialiseKernelState
          ((Platform.Boot.drainBootPhysicalWrites qemuVirtDeploymentBootState).state.withKernelLevel
            (SeLe4n.Kernel.Architecture.ExceptionLevel.ofRunningLevelWord level))
        Platform.FFI.initialiseKernelLabelingContext
          (PlatformBinding.labeling (platform := QemuVirtPlatform))) := by
  unfold kernelMain
  rw [bootAndInitialiseQemuVirtFromDtbOrHalt_accepted dtb qemuVirtInitialObjectsForConsole none
      config h,
    qemuVirtPlatformConfigFromDtb_deployment_ok dtb config h,
    bootAndInitialiseQemuVirtOrHalt_qemuVirtPlatformConfigFor]

end SeLe4n.Platform.QemuVirt
