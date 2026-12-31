-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Platform.Contract
import SeLe4n.Platform.Console
import SeLe4n.Platform.QemuVirt.Board
import SeLe4n.Platform.RPi5.RuntimeContract
import SeLe4n.Platform.RPi5.VSpaceBoot

/-!
# QEMU `virt` — platform binding (WS-BP BP8.1)

The `PlatformBinding` the Lean-linked `virt` image boots under.  It is the
Raspberry Pi 5's binding with the board's address map changed and nothing
else: four Cortex-A76 PEs in one inner-shareable cluster, the confined
two-domain labeling at the same boundary and witnesses, and a kernel boot root
that identity-maps this board's kernel image and devices.

The kernel boot root's builder and checks
(`RPi5.VSpaceBoot.insertIdentity`, `bootSafeVSpaceRootCheck`) are **shared**
with the RPi5 binding rather than copied, because they read no board constant;
so is the runtime contract (`RPi5.rpi5RuntimeContract`, whose memory predicate
reads the *installed* map, `st.machine.memoryMap`), which no binding carries.  The boot and
interrupt contracts are this board's, because they read its SPI count.
-/

namespace SeLe4n.Platform.QemuVirt

open SeLe4n.Platform.RPi5.VSpaceBoot

/-- Marker type for the QEMU `virt` platform. -/
structure QemuVirtPlatform where

/-- The kernel's text base in the model boot root: `_start`, at the RAM base
    plus the Image header's `text_offset` (`0x8_0000`), where QEMU loads the
    image and the derived link script puts `ORIGIN(RAM)`. -/
@[inline] def qemuVirtKernelTextBase : SeLe4n.PAddr := SeLe4n.PAddr.ofNat (qemuVirtRamBase + 0x8_0000)

/-- The kernel's data base in the model boot root — the text base plus the
    RPi5 layout's `kernelTextSize`. -/
@[inline] def qemuVirtKernelDataBase : SeLe4n.PAddr :=
  SeLe4n.PAddr.ofNat (qemuVirtKernelTextBase.toNat + kernelTextSize)

/-- The kernel stack base in the model boot root. -/
@[inline] def qemuVirtKernelStackBase : SeLe4n.PAddr := SeLe4n.PAddr.ofNat (qemuVirtRamBase + 0x20_0000)

/-- The `virt` kernel boot root: ASID 0, five identity mappings — kernel text
    RX, data RW, stack RW, and the GIC distributor and the GIC CPU interface as
    device memory — built with the RPi5 root's own builder.  **Not the
    console**, which the shipped boot hands out; the debug build's root,
    `qemuVirtConsoleKeptBootVSpaceRoot`, maps it too. -/
def qemuVirtBootVSpaceRoot : SeLe4n.Model.VSpaceRoot :=
  emptyBootRoot
    |> (insertIdentity · qemuVirtKernelTextBase permsTextRX)
    |> (insertIdentity · qemuVirtKernelDataBase permsDataRW)
    |> (insertIdentity · qemuVirtKernelStackBase permsDataRW)
    |> (insertIdentity · qemuVirtGicDistributorBase permsMmioRW)
    |> (insertIdentity · qemuVirtGicCpuInterfaceBase permsMmioRW)

/-- The debug build's `virt` boot root: the shipped one and the PL011. -/
def qemuVirtConsoleKeptBootVSpaceRoot : SeLe4n.Model.VSpaceRoot :=
  emptyBootRoot
    |> (insertIdentity · qemuVirtKernelTextBase permsTextRX)
    |> (insertIdentity · qemuVirtKernelDataBase permsDataRW)
    |> (insertIdentity · qemuVirtKernelStackBase permsDataRW)
    |> (insertIdentity · qemuVirtUartBase permsMmioRW)
    |> (insertIdentity · qemuVirtGicDistributorBase permsMmioRW)
    |> (insertIdentity · qemuVirtGicCpuInterfaceBase permsMmioRW)

/-- The boot root's translations are a boot root's
    (`Platform.bootRootTranslationsSafe`): each insert maps a base below `2^40`
    to itself with a W^X-compliant permission constant. -/
theorem qemuVirtBootVSpaceRoot_translationsSafe :
    SeLe4n.Platform.bootRootTranslationsSafe qemuVirtBootVSpaceRoot := by
  refine ⟨⟨VAddr.ofNat qemuVirtGicCpuInterfaceBase.toNat, ?_⟩, ?_⟩
  · simp [qemuVirtBootVSpaceRoot, insertIdentity]
  · intro v p perms h
    simp only [qemuVirtBootVSpaceRoot, insertIdentity, SeLe4n.Model.VSpaceRoot.mappings_withMappings,
      SeLe4n.GhostMap.get?_insert, emptyBootRoot_mappingsVacant v] at h
    repeat' split at h
    all_goals first
      | (rename_i hv; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; subst hv
         exact ⟨by decide, by decide, by decide, by decide⟩)
      | (cases h)

/-- The debug root's translations are a boot root's too. -/
theorem qemuVirtConsoleKeptBootVSpaceRoot_translationsSafe :
    SeLe4n.Platform.bootRootTranslationsSafe qemuVirtConsoleKeptBootVSpaceRoot := by
  refine ⟨⟨VAddr.ofNat qemuVirtGicCpuInterfaceBase.toNat, ?_⟩, ?_⟩
  · simp [qemuVirtConsoleKeptBootVSpaceRoot, insertIdentity]
  · intro v p perms h
    simp only [qemuVirtConsoleKeptBootVSpaceRoot, insertIdentity,
      SeLe4n.Model.VSpaceRoot.mappings_withMappings, SeLe4n.GhostMap.get?_insert,
      emptyBootRoot_mappingsVacant v] at h
    repeat' split at h
    all_goals first
      | (rename_i hv; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; subst hv
         exact ⟨by decide, by decide, by decide, by decide⟩)
      | (cases h)

/-- **WS-UC UC8: the pages the `virt` boot root maps** — the kernel's text,
    data and stack pages and the interrupt controller's register pages, which
    the boot refuses an untyped over. -/
def qemuVirtBootRootPages : List PAddr :=
  [qemuVirtKernelTextBase, qemuVirtKernelDataBase, qemuVirtKernelStackBase,
    qemuVirtGicDistributorBase, qemuVirtGicCpuInterfaceBase]

/-- The pages the debug root maps: the shipped root's and the console's. -/
def qemuVirtConsoleKeptBootRootPages : List PAddr :=
  [qemuVirtKernelTextBase, qemuVirtKernelDataBase, qemuVirtKernelStackBase, qemuVirtUartBase,
    qemuVirtGicDistributorBase, qemuVirtGicCpuInterfaceBase]

/-- **WS-UC UC8**: every page the `virt` boot root maps is listed. -/
theorem qemuVirtBootVSpaceRoot_window (v : VAddr) (p : PAddr) (perms : SeLe4n.Model.PagePermissions)
    (h : qemuVirtBootVSpaceRoot.mappings.get? v = some (p, perms)) : p ∈ qemuVirtBootRootPages := by
  simp only [qemuVirtBootVSpaceRoot, insertIdentity, SeLe4n.Model.VSpaceRoot.mappings_withMappings,
    SeLe4n.GhostMap.get?_insert, emptyBootRoot_mappingsVacant v] at h
  repeat' split at h
  all_goals first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
       simp [qemuVirtBootRootPages])
    | (cases h)

/-- Every page the debug root maps is listed. -/
theorem qemuVirtConsoleKeptBootVSpaceRoot_window (v : VAddr) (p : PAddr)
    (perms : SeLe4n.Model.PagePermissions)
    (h : qemuVirtConsoleKeptBootVSpaceRoot.mappings.get? v = some (p, perms)) :
    p ∈ qemuVirtConsoleKeptBootRootPages := by
  simp only [qemuVirtConsoleKeptBootVSpaceRoot, insertIdentity,
    SeLe4n.Model.VSpaceRoot.mappings_withMappings, SeLe4n.GhostMap.get?_insert,
    emptyBootRoot_mappingsVacant v] at h
  repeat' split at h
  all_goals first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
       simp [qemuVirtConsoleKeptBootRootPages])
    | (cases h)

/-- The boot root passes the kernel boot root's safety check. -/
theorem qemuVirtBootVSpaceRoot_bootSafeCheck :
    bootSafeVSpaceRootCheck qemuVirtBootVSpaceRoot = true :=
  (bootSafeVSpaceRootCheck_iff _).mpr
    ⟨by decide, rfl, SeLe4n.Model.TableEntries.fresh_entryIs ()⟩

/-- The debug root passes it too. -/
theorem qemuVirtConsoleKeptBootVSpaceRoot_bootSafeCheck :
    bootSafeVSpaceRootCheck qemuVirtConsoleKeptBootVSpaceRoot = true :=
  (bootSafeVSpaceRootCheck_iff _).mpr
    ⟨by decide, rfl, SeLe4n.Model.TableEntries.fresh_entryIs ()⟩

/-- The reserved id of the `virt` boot root — `1`, the smallest non-sentinel
    id, as on the RPi5, so the deployment's object layout is the same on both
    boards. -/
def qemuVirtBootVSpaceRootObjId : SeLe4n.ObjId := SeLe4n.ObjId.ofNat 1

/-- The binding's boot root entry. -/
def qemuVirtBootVSpaceRootEntry : SeLe4n.Platform.BootVSpaceRootEntry where
  id := qemuVirtBootVSpaceRootObjId
  root := qemuVirtBootVSpaceRoot
  hEpochs := emptyBootRoot_epochsVacant
  hTranslations := qemuVirtBootVSpaceRoot_translationsSafe
  window := qemuVirtBootRootPages
  hWindow := qemuVirtBootVSpaceRoot_window

/-- The debug build's boot root entry, at the same reserved id. -/
def qemuVirtConsoleKeptBootVSpaceRootEntry : SeLe4n.Platform.BootVSpaceRootEntry where
  id := qemuVirtBootVSpaceRootObjId
  root := qemuVirtConsoleKeptBootVSpaceRoot
  hEpochs := emptyBootRoot_epochsVacant
  hTranslations := qemuVirtConsoleKeptBootVSpaceRoot_translationsSafe
  window := qemuVirtConsoleKeptBootRootPages
  hWindow := qemuVirtConsoleKeptBootVSpaceRoot_window

/-- The index the untrusted domain begins at — the deployment's labeling
    boundary. -/
def qemuVirtUpperDomainBase : Nat := 0x8200

/-- The lower separation witness: `2`, the first slot the boot root leaves
    free, below the boundary and the idle-thread slots. -/
def qemuVirtLowerWitnessIndex : Nat := 2

/-- **WS-SX SX62.1**: the id of the root task's scheduling context — the
    configured context the boot starts the lower witness on.  The first id of
    the boot domain the deployment leaves free: after the root task's and the
    exerciser's objects, the root server's pages (`qemuVirtRootServerFirstObjId`,
    four ids) and the console's untyped; the id the Raspberry Pi 5 deployment
    and the allocation exerciser use too. -/
def qemuVirtRootTaskSchedContextIndex : Nat := 16

/-- **WS-SX SX62.1**: the id of the untrusted thread's scheduling context —
    the first id of the untrusted domain after its thread, CNode, VSpace and
    untyped, so its label is the thread's. -/
def qemuVirtUntrustedSchedContextIndex : Nat := qemuVirtUpperDomainBase + 4

theorem qemuVirtLowerWitnessIndex_admissible :
    SeLe4n.Kernel.separationWitnessAdmissible (SeLe4n.ThreadId.ofNat qemuVirtLowerWitnessIndex) = true := by
  decide

theorem qemuVirtLowerWitnessIndex_below_boundary :
    qemuVirtLowerWitnessIndex < SeLe4n.Kernel.separationBoundary qemuVirtUpperDomainBase := by
  decide

/-- The idle threads and the boot root sit below the boundary. -/
theorem qemuVirtUpperDomainBase_clears_boot :
    SeLe4n.Kernel.idleThreadIdBase + SeLe4n.Kernel.Concurrency.numCores ≤ qemuVirtUpperDomainBase ∧
    qemuVirtBootVSpaceRootObjId.toNat < qemuVirtUpperDomainBase := by
  have := SeLe4n.Kernel.Concurrency.numCores_le_max
  unfold SeLe4n.Kernel.Concurrency.maxCoreCount at this
  refine ⟨?_, by decide⟩
  unfold SeLe4n.Kernel.idleThreadIdBase qemuVirtUpperDomainBase
  omega

theorem qemuVirtUpperDomainBase_clear :
    SeLe4n.Kernel.idleThreadIdBase + SeLe4n.Kernel.Concurrency.maxCoreCount ≤ qemuVirtUpperDomainBase := by
  decide

/-- The `virt` boot contract: the object store is empty at boot, and the
    interrupt range fits the GICv2's 1020 INTIDs. -/
def qemuVirtBootContract : SeLe4n.Kernel.Architecture.BootBoundaryContract :=
  { objectTypeMetadataConsistent := (default : SeLe4n.Model.SystemState).objects.size = 0
    objectStoreEmptyAtBoot := (default : SeLe4n.Model.SystemState).objects.size = 0
    irqRangeValid := qemuVirtGicSpiCount + 32 ≤ 1020 }

/-- The `virt` interrupt contract: INTIDs `0 … 287`, and a supported line is
    mapped when a handler capability for it has been issued, which puts the line
    in the IRQSignal state (`st.irqSignalLines`). -/
def qemuVirtInterruptContract : SeLe4n.Kernel.Architecture.InterruptBoundaryContract :=
  { irqLineSupported := fun irq => irq.toNat < qemuVirtGicSpiCount + 32
    irqHandlerMapped := fun st irq =>
      irq.toNat < qemuVirtGicSpiCount + 32 → st.irqSignalLines.mem irq.toNat = true
    irqLineSupportedDecidable := by intro irq; infer_instance
    irqHandlerMappedDecidable := by intro st irq; infer_instance }

/-- **WS-SX SX5.1**: the root task's IPC buffer address — the first page of the
    512 GiB window under level-0 index 2 of its address space, a window the
    allocation exerciser's scenarios never map into (theirs is index 1, the
    HAL's `FRAME_VADDR`).  `rust/sele4n-hal/src/smp_exercisers.rs` names it
    `ROOT_IPC_BUFFER`. -/
def qemuVirtRootTaskIpcBufferVAddr : SeLe4n.VAddr := SeLe4n.VAddr.ofNat (2 <<< 39)

/-- **WS-SX SX5.1**: the first of the root server's four object ids, the first
    above the boot objects. -/
def qemuVirtRootServerFirstObjId : SeLe4n.ObjId := ⟨11⟩

/-- **WS-SX SX5.1**: the root CNode slot of the root task's IPC buffer frame —
    seL4's `seL4_CapInitThreadIPCBuffer`, slot 10 — the three tables' in the
    slots after it. -/
def qemuVirtRootServerFrameSlot : Nat := 10

/-- **WS-ZA ZA6.4**: the first of the root task's scheduling-control slots, core
    `c`'s at `16 + c`: the root-server stage puts one scheduling-control
    capability per core there, as seL4-MCS's `create_sched_control_caps`. -/
def qemuVirtSchedControlSlotBase : Nat := 16

/-- **WS-SX SX5.1 (D13, D14)**: the root server's reservation with its frame
    capability at root CNode slot `frameSlot`: the root task's four pages cut
    from the one extension the boot maps, directly below its region map
    (`rootServerReservationOf`), object ids from `qemuVirtRootServerFirstObjId`,
    and the buffer at `qemuVirtRootTaskIpcBufferVAddr`. -/
def qemuVirtRootServerAt (frameSlot : Nat) : Option SeLe4n.Platform.RootServerReservation :=
  SeLe4n.Platform.rootServerReservationOf qemuVirtBootRamExtensions
    (SeLe4n.ThreadId.ofNat qemuVirtLowerWitnessIndex) qemuVirtRootTaskIpcBufferVAddr qemuVirtRootServerFirstObjId
    (SeLe4n.Slot.ofNat frameSlot) (SeLe4n.Slot.ofNat qemuVirtSchedControlSlotBase)

/-- The QEMU `virt` platform binding. -/
instance qemuVirtPlatformBinding : SeLe4n.Platform.PlatformBinding QemuVirtPlatform where
  name := "QEMU virt (GICv2 / Cortex-A76 / ARM64)"
  machineConfig := qemuVirtMachineConfig
  bootContract := qemuVirtBootContract
  interruptContract := qemuVirtInterruptContract
  bootVSpaceRoot := some qemuVirtBootVSpaceRootEntry
  rootServerFor := fun _ => qemuVirtRootServerAt qemuVirtRootServerFrameSlot
  objIdRanges := confinedObjIdRanges qemuVirtLowerWitnessIndex qemuVirtUpperDomainBase
  memoryPartitionsFor := fun _ =>
    SeLe4n.Platform.withConsolePartition qemuVirtConsolePage
      (SeLe4n.Platform.confinedMemoryPartitions
        (SeLe4n.Platform.untypedExtentsOf qemuVirtBootRamExtensions))
  coreCount := SeLe4n.Kernel.Concurrency.numCores
  coreCountPos := SeLe4n.Kernel.Concurrency.numCores_pos
  coreCountLe := Nat.le_refl _
  declaredCoreCountAgrees := rfl
  bindMachineConfig_declaredCoreCount := fun _ => rfl
  bootCoreId := ⟨0, SeLe4n.Kernel.Concurrency.numCores_pos⟩
  sharingDomain := .inner
  deploymentLabeling :=
    SeLe4n.Kernel.confinedDeploymentLabeling qemuVirtUpperDomainBase qemuVirtLowerWitnessIndex
      qemuVirtLowerWitnessIndex_admissible qemuVirtLowerWitnessIndex_below_boundary
  -- WS-SX SX62.1: each witness starts on a configured context of its own label.
  initialContexts := (SeLe4n.SchedContextId.ofNat qemuVirtRootTaskSchedContextIndex,
    SeLe4n.SchedContextId.ofNat qemuVirtUntrustedSchedContextIndex)
  labelingConstant := SeLe4n.Platform.confinedObjIdRanges_labelingConstant
    (b := qemuVirtUpperDomainBase) (fun _ => rfl) (fun _ => rfl) (by decide) (by decide)
  witnessesOffBootVSpaceRoot := by
    rw [SeLe4n.Kernel.confinedDeploymentLabeling_separatedUpper qemuVirtUpperDomainBase_clear (by decide)]
    decide

/-- **The `virt` console**, for the debug build's binding
    (`ConsoleKept QemuVirtPlatform`): the PL011's page, its interrupt, and the
    boot root that maps it. -/
instance qemuVirtConsoleBinding : SeLe4n.Platform.ConsoleBinding QemuVirtPlatform where
  console := qemuVirtConsolePage
  consoleWholePages := by decide
  consoleInterrupt := qemuVirtConsoleInterrupt
  keptBootVSpaceRoot := some qemuVirtConsoleKeptBootVSpaceRootEntry
  keptWitnessesOff := by decide

/-- The binding installs its own machine configuration for every account — a
    fixed configuration, so the account selects nothing. -/
theorem qemuVirt_bindMachineConfig (board : SeLe4n.MachineConfig) :
    SeLe4n.Platform.PlatformBinding.bindMachineConfig (platform := QemuVirtPlatform) board =
      qemuVirtMachineConfig := rfl

/-- The binding declares every model core. -/
theorem qemuVirt_cores_eq_allCores :
    SeLe4n.Platform.PlatformBinding.declaredCores (platform := QemuVirtPlatform) =
      SeLe4n.Kernel.Concurrency.allCores :=
  SeLe4n.Platform.PlatformBinding.declaredCores_eq_allCores_of_full rfl

/-- What the `virt` boot installs as its labeling: the confined production
    context at this deployment's boundary. -/
theorem qemuVirt_deploymentLabeling :
    SeLe4n.Platform.PlatformBinding.labeling (platform := QemuVirtPlatform) =
      SeLe4n.Kernel.confinedLabelingContext qemuVirtUpperDomainBase qemuVirtLowerWitnessIndex
        qemuVirtLowerWitnessIndex_admissible qemuVirtLowerWitnessIndex_below_boundary := rfl

/-- The witnesses the `virt` boot declares. -/
theorem qemuVirt_deploymentLabeling_separatedThreads :
    (SeLe4n.Platform.PlatformBinding.labeling (platform := QemuVirtPlatform)).separatedThreads =
      some ((SeLe4n.ThreadId.ofNat qemuVirtLowerWitnessIndex), (SeLe4n.ThreadId.ofNat qemuVirtUpperDomainBase)) := by
  rw [qemuVirt_deploymentLabeling]
  simp [SeLe4n.Kernel.confinedLabelingContext_eq_deploymentLabelingContext,
    SeLe4n.Kernel.deploymentLabelingContext,
    SeLe4n.Kernel.confinedDeploymentLabeling_separatedUpper qemuVirtUpperDomainBase_clear (by decide)]
  rfl

end SeLe4n.Platform.QemuVirt
