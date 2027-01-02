-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Platform.Contract
import SeLe4n.Platform.Sim.RuntimeContract
import SeLe4n.Platform.Sim.BootContract
import SeLe4n.Platform.Sim.ProofHooks
-- WS-RC R3 (DEEP-BOOT-01): the simulation's minimal boot VSpaceRoot
-- (a single read-only identity mapping) and its boot-safety predicate
-- live inside this module.  The reusable W^X / asid / paddr predicates
-- are imported from RPi5.VSpaceBoot — they are platform-neutral
-- well-formedness shapes despite being defined alongside the RPi5
-- canonical root.
import SeLe4n.Platform.RPi5.VSpaceBoot
import SeLe4n.Kernel.Architecture.VSpace
import SeLe4n.Model.Object.Structures

/-!
# Simulation Platform Binding

> **STATUS: production binding** (typeclass instance reachable from
> `SeLe4n.lean`).  The simulation `PlatformBinding` instance composed
> here is in the production import chain; the substantive simulation
> path is exercised by `SeLe4n.Testing.MainTraceHarness` and the test
> tier suites.  See `docs/spec/SELE4N_SPEC.md` §8.15 for the activation
> roadmap.

Composed `PlatformBinding` instance for the simulation target. This is the
platform used by trace harnesses, negative-state suites, and development
testing. It bundles trivially-true boot and interrupt contracts.

## Machine configuration

The simulation platform declares an idealized 64-bit machine with:
- 64-bit registers and 48-bit virtual / 52-bit physical addressing
- 4 KiB pages
- 16-bit ASID space (65536 entries)
- A single 256 MiB RAM region starting at physical address 0

These values match common ARM64 defaults and enable the trace harness to
exercise scheduler, IPC, and VSpace paths without hitting artificial bounds.
-/

namespace SeLe4n.Platform.Sim

open SeLe4n
open SeLe4n.Kernel.Architecture
open SeLe4n.Model

-- ============================================================================
-- WS-RC R3 (DEEP-BOOT-01) — Simulation boot VSpaceRoot
-- ============================================================================

/-- **WS-RC R3 (DEEP-BOOT-01)**: Reserved ObjId for the simulation
    boot VSpaceRoot.  Same numeric value as `rpi5BootVSpaceRootObjId`
    by convention — the boot VSpace ObjId is platform-reserved on
    every platform binding.  `ObjId.ofNat 1` is the smallest
    non-sentinel ObjId (`ObjId.sentinel = ⟨0⟩` per Prelude.lean
    H-06/WS-E3 is reserved as "unallocated").  The
    `bootVSpaceRootObjIdDistinct` runtime gate in `Platform.Boot`
    rejects configs whose `initialObjects` collide with this ObjId. -/
def simBootVSpaceRootObjId : SeLe4n.ObjId := SeLe4n.ObjId.ofNat 1

/-- **WS-SX SX60.1**: the simulation bindings' initial contexts — the
    scheduling contexts the boot configures and binds to the labeling's two
    witnesses: the lower one's just below the separation boundary, the upper
    one's just above its witness, each in its thread's domain and past every id
    a simulation fixture places. -/
noncomputable def simInitialContextIndices : Nat × Nat :=
  (SeLe4n.Kernel.simSeparationBoundary - 1, SeLe4n.Kernel.simSeparationBoundary + 1)

/-- The two contexts as identifiers, the bindings' `initialContexts`. -/
noncomputable def simInitialContexts : SeLe4n.SchedContextId × SeLe4n.SchedContextId :=
  (.ofNat simInitialContextIndices.1, .ofNat simInitialContextIndices.2)

/-- **WS-RC R3**: Minimal page-permissions used by the simulation boot
    VSpaceRoot — a read-only, non-executable, kernel-only entry.
    Non-cacheable to keep the simulation hardware-agnostic. -/
private noncomputable def simBootPerms : PagePermissions :=
  { read := true, write := false, execute := false, user := false, cacheable := false }

/-- **WS-RC R3**: Simulation boot VSpaceRoot — a minimal VSpaceRoot at
    ASID 0 with a single read-only identity mapping at virtual /
    physical address `0x1000`.  Satisfies `bootSafeVSpaceRoot` (asid
    bounded, no table) and a boot root's translation facts (W^X
    compliant, non-empty, paddr < 2^40, vaddr canonical) but
    does not exercise any hardware-specific MMIO regions because the
    simulation harness runs entirely in software.

    Structurally parallel to RPi5's `rpi5BootVSpaceRoot` so the
    simulation `PlatformBinding` instance can also exercise the
    `installBootVSpaceRoot` path during gated boot, providing
    end-to-end parity for the trace harness without depending on
    BCM2712 device addresses. -/
noncomputable def simBootVSpaceRoot : VSpaceRoot :=
  SeLe4n.Platform.RPi5.VSpaceBoot.emptyBootRoot
    |> (SeLe4n.Platform.RPi5.VSpaceBoot.insertIdentity · (PAddr.ofNat 0x1000) simBootPerms)

/-- **WS-RC R3**: The simulation boot VSpaceRoot is in ASID 0. -/
theorem simBootVSpaceRoot_asid : simBootVSpaceRoot.asid = ASID.ofNat 0 := rfl

/-- **WS-RC R3**: The simulation boot root passes the boot-safety predicate:
    ASID 0, no table page, no top-level entry. -/
theorem simBootVSpaceRoot_bootSafe :
    SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeVSpaceRoot simBootVSpaceRoot :=
  ⟨Nat.zero_le _, rfl, TableEntries.fresh_entryIs ()⟩

/-- **WS-RC R3**: The simulation boot root passes the runtime-decidable
    boot-safety check (Bool form). -/
theorem simBootVSpaceRoot_bootSafeCheck :
    SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeVSpaceRootCheck simBootVSpaceRoot = true :=
  (SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeVSpaceRootCheck_iff _).mpr
    simBootVSpaceRoot_bootSafe

/-- **WS-RC R3 / third-audit hardening**: the simulation boot root's one
    translation is a boot root's (`Platform.bootRootTranslationsSafe`):
    read-only and non-executable, at `0x1000` on both sides. -/
theorem simBootVSpaceRoot_translationsSafe :
    SeLe4n.Platform.bootRootTranslationsSafe simBootVSpaceRoot := by
  refine ⟨⟨VAddr.ofNat 0x1000, ?_⟩, ?_⟩
  · simp only [simBootVSpaceRoot, SeLe4n.Platform.RPi5.VSpaceBoot.insertIdentity,
      VSpaceRoot.mappings_withMappings, SeLe4n.GhostMap.get?_insert]
    rw [ite_eq_left (by decide)]; rfl
  · intro v p perms h
    simp only [simBootVSpaceRoot, SeLe4n.Platform.RPi5.VSpaceBoot.insertIdentity,
      VSpaceRoot.mappings_withMappings, SeLe4n.GhostMap.get?_insert,
      SeLe4n.Platform.RPi5.VSpaceBoot.emptyBootRoot_mappingsVacant v] at h
    repeat' split at h
    all_goals first
      | (rename_i hv; cases h; subst hv; exact ⟨by decide, by decide, by decide, by decide⟩)
      | (cases h)

/-- **WS-UC UC8**: the one page the simulation boot root maps is its only
    listed page. -/
theorem simBootVSpaceRoot_window (v : VAddr) (p : PAddr) (perms : PagePermissions)
    (h : simBootVSpaceRoot.mappings.get? v = some (p, perms)) : p ∈ [PAddr.ofNat 0x1000] := by
  simp only [simBootVSpaceRoot, SeLe4n.Platform.RPi5.VSpaceBoot.insertIdentity,
    VSpaceRoot.mappings_withMappings, SeLe4n.GhostMap.get?_insert,
    SeLe4n.Platform.RPi5.VSpaceBoot.emptyBootRoot_mappingsVacant v] at h
  repeat' split at h
  all_goals first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
       simp)
    | (cases h)

/-- **WS-RC R3**: The simulation `BootVSpaceRootEntry`. -/
noncomputable def simBootVSpaceRootEntry : SeLe4n.Platform.BootVSpaceRootEntry where
  id := simBootVSpaceRootObjId
  root := simBootVSpaceRoot
  hEpochs := SeLe4n.Platform.RPi5.VSpaceBoot.emptyBootRoot_epochsVacant
  hTranslations := simBootVSpaceRoot_translationsSafe
  window := [PAddr.ofNat 0x1000]
  hWindow := simBootVSpaceRoot_window

/-- Marker type for the simulation platform. -/
structure SimPlatform where

/-- Simulation machine configuration: idealized 64-bit ARM64 parameters.
    U8-A/U-L16: Memory map uses the shared `simSubstantiveMemoryMap` definition
    from `RuntimeContract.lean` to eliminate duplication.
    AJ-L11: `physicalAddressWidth := 48` intentionally diverges from RPi5's
    40-bit PA width (`rpi5MachineConfig.physicalAddressWidth`, the Cortex-A76's
    `PARange`; 44 until the v0.36.2 audit). The simulation platform uses the
    widest physical address a 4 KiB-granule stage-1 page descriptor carries
    (output address bits 12..47; the boot refuses a wider machine) to avoid
    false negatives in address validation tests. RPi5-specific PA bounds checking reads the RPi5 binding's
    `rpi5MachineConfig.physicalAddressWidth` (40 bits) via the RPi5 platform
    contract. -/
noncomputable def simMachineConfig : SeLe4n.MachineConfig :=
  {
    registerWidth := 64
    virtualAddressWidth := 48
    physicalAddressWidth := 48
    pageSize := 4096
    maxASID := 65536
    memoryMap := simSubstantiveMemoryMap
    -- PR #889 review round 20: the 4-core simulation topology, stated where
    -- the machine is described.  `simSingleCoreMachineConfig` below narrows it
    -- for the one binding that declares fewer PEs.
    declaredCoreCount := SeLe4n.Kernel.Concurrency.numCores
  }

/-- **PR #889 review round 20**: the single-core simulation's machine.

    `SimSingleCorePlatform` declares `coreCount := 1`, and a binding's
    `declaredCoreCountAgrees` obligation requires its machine config to say the
    same — the boot enforces the binding's count
    (`bootAffinitiesDeclared`, WS-RR RR5), while the *live* affinity transition
    reads `SystemState.machine.declaredCoreCount`, since a kernel transition
    sees the machine and not the binding.  Sharing `simMachineConfig` here
    would have installed a four-PE machine under a one-PE binding, and
    `.tcbSetAffinity` could then have stranded a thread on a core that does not
    exist.  Every other field is the permissive sim binding's, so the two
    topologies agree wherever the per-core dimension is irrelevant. -/
noncomputable def simSingleCoreMachineConfig : SeLe4n.MachineConfig :=
  { simMachineConfig with declaredCoreCount := 1 }

/-- The simulation platform binding instance.

    **WS-RC R3 (DEEP-BOOT-01)**: `bootVSpaceRoot` is populated with the
    simulation's minimal boot entry (`simBootVSpaceRootEntry`) so the
    sim platform exercises the same `installBootVSpaceRoot` path as
    RPi5.  Per audit plan §7.4 R3.5, Option A "for parity": ~30
    lines of new code defining a minimal VSpaceRoot satisfying
    `bootSafeVSpaceRoot`. -/
noncomputable instance simPlatformBinding : SeLe4n.Platform.PlatformBinding SimPlatform where
  name := "Simulation (permissive)"
  machineConfig := simMachineConfig
  bootContract := simBootContract
  interruptContract := simInterruptContract
  bootVSpaceRoot := some simBootVSpaceRootEntry
  -- WS-SM SM0.G: the simulation binding mirrors the RPi5 4-core
  -- topology so trace harnesses exercise SM-phase code paths under
  -- the same `coreCount` the production binding exposes.  A future
  -- single-core simulation variant (for testing per-core code on a
  -- minimal topology) can use `coreCount := 1` in its own binding.
  coreCount := SeLe4n.Kernel.Concurrency.numCores
  coreCountPos := SeLe4n.Kernel.Concurrency.numCores_pos
  -- PR #889 review round 5: no binding declares more cores than the model has.
  coreCountLe := Nat.le_refl _
  -- PR #889 review round 20: machine and binding agree on the PE count.
  declaredCoreCountAgrees := rfl
  -- PR #892 review round 2: one hardware description, bound unconditionally
  -- (the class default), so the family's PE count is the machine's.
  bindMachineConfig_declaredCoreCount := fun _ => rfl
  bootCoreId := ⟨0, SeLe4n.Kernel.Concurrency.numCores_pos⟩
  sharingDomain := .inner
  -- WS-RR RR5.1: the harness labeling's shape — every configured id in one
  -- domain — so a simulation boot runs under a labeling the fail-closed guard
  -- admits (and that is `LabelingContextValid`, by construction).  WS-SX SX53.3
  -- part 3.7.4.13: at `simSeparationBoundary`, inside the store, since a boot
  -- stores its upper witness and stores nothing past the store.
  deploymentLabeling := SeLe4n.Kernel.simDeploymentLabeling
  -- WS-SX SX60.1: each witness starts on a configured context of its domain.
  initialContexts := simInitialContexts
  -- PR #889 review round 5: the harness witnesses (`harnessLowerWitnessIndex`,
  -- the harness boundary) are not the simulation boot root's id
  -- (`simBootVSpaceRootObjId`, `ObjId.ofNat 1`) — decided by evaluation.
  witnessesOffBootVSpaceRoot := by
    rw [SeLe4n.Kernel.simDeploymentLabeling_separatedUpper]; decide

/-- S5-D: Marker type for the simulation restrictive (substantive) platform. -/
structure SimRestrictivePlatform where

/-- S5-D: Simulation restrictive platform binding with substantive contracts.

Uses `simRuntimeContractSubstantive` which mirrors RPi5 contract structure:
- Timer monotonicity validated (substantive, not vacuous)
- Memory access restricted to 256 MiB RAM region
- Register writes denied (enables proof hooks)

This platform variant catches contract-level bugs in simulation that would
otherwise only surface on hardware. Test harnesses using this binding exercise
the same contract validation logic as the RPi5 production platform. -/
noncomputable instance simRestrictivePlatformBinding :
    SeLe4n.Platform.PlatformBinding SimRestrictivePlatform where
  name := "Simulation (substantive-restrictive)"
  machineConfig := simMachineConfig
  bootContract := simBootContract
  interruptContract := simInterruptContract
  -- WS-RC R3 (DEEP-BOOT-01): same boot VSpaceRoot as the permissive
  -- sim binding — the boot pipeline reads no runtime contract.
  bootVSpaceRoot := some simBootVSpaceRootEntry
  -- WS-SM SM0.G: same 4-core topology as the permissive sim binding.
  coreCount := SeLe4n.Kernel.Concurrency.numCores
  coreCountPos := SeLe4n.Kernel.Concurrency.numCores_pos
  -- PR #889 review round 5: no binding declares more cores than the model has.
  coreCountLe := Nat.le_refl _
  -- PR #889 review round 20: machine and binding agree on the PE count.
  declaredCoreCountAgrees := rfl
  -- PR #892 review round 2: one hardware description, bound unconditionally
  -- (the class default), so the family's PE count is the machine's.
  bindMachineConfig_declaredCoreCount := fun _ => rfl
  bootCoreId := ⟨0, SeLe4n.Kernel.Concurrency.numCores_pos⟩
  sharingDomain := .inner
  -- WS-RR RR5.1: same labeling as the permissive sim binding.
  deploymentLabeling := SeLe4n.Kernel.simDeploymentLabeling
  -- WS-SX SX60.1: each witness starts on a configured context of its domain.
  initialContexts := simInitialContexts
  -- PR #889 review round 5: the harness witnesses (`harnessLowerWitnessIndex`,
  -- the harness boundary) are not the simulation boot root's id
  -- (`simBootVSpaceRootObjId`, `ObjId.ofNat 1`) — decided by evaluation.
  witnessesOffBootVSpaceRoot := by
    rw [SeLe4n.Kernel.simDeploymentLabeling_separatedUpper]; decide

/-- **WS-SM SM4.A.5**: Marker type for the single-core simulation
    platform. -/
structure SimSingleCorePlatform where

/-- **WS-SM SM4.A.5**: Single-core simulation platform binding
    (`coreCount := 1`).

    SM4 replaces the singular `SchedulerState` fields with
    `Vector α coreCount`.  A `coreCount := 1` binding is the minimal
    non-degenerate topology: it exercises the per-core `Vector`
    machinery (every field is a one-element vector, every accessor
    indexes `Fin 1`) while collapsing to the single-core runtime
    behaviour the SM4.B.15 regression test pins byte-identical against
    `main_trace_smoke.expected`.  It is also the cheapest way to surface
    an implicit "there is exactly one current thread" assumption that the
    4-core bindings would let slip (plan §4.1).

    Reuses every contract from the permissive 4-core sim binding
    (machine config, runtime / boot / interrupt contracts, boot
    VSpaceRoot) — only the core-count topology differs, so the two
    bindings agree everywhere the per-core dimension is irrelevant. -/
noncomputable instance simSingleCorePlatformBinding :
    SeLe4n.Platform.PlatformBinding SimSingleCorePlatform where
  name := "Simulation (single-core)"
  -- PR #889 review round 20: the one field that is *not* the permissive sim
  -- binding's — a one-PE binding must install a one-PE machine, or the live
  -- affinity path would admit cores the platform does not have.
  machineConfig := simSingleCoreMachineConfig
  bootContract := simBootContract
  interruptContract := simInterruptContract
  bootVSpaceRoot := some simBootVSpaceRootEntry
  -- WS-SM SM4.A.5: single-core topology.  `bootCoreId` is the only
  -- valid `Fin 1` value; `coreCountPos` discharges `1 > 0`.
  coreCount := 1
  coreCountPos := by decide
  -- PR #889 review round 5: no binding declares more cores than the model has.
  coreCountLe := SeLe4n.Kernel.Concurrency.numCores_pos
  -- PR #889 review round 20: machine and binding agree on the PE count.
  declaredCoreCountAgrees := by decide
  -- PR #892 review round 2: one hardware description, bound unconditionally
  -- (the class default), so the family's PE count is the machine's.
  bindMachineConfig_declaredCoreCount := fun _ => rfl
  bootCoreId := ⟨0, by decide⟩
  sharingDomain := .inner
  -- WS-RR RR5.1: same labeling as the permissive sim binding.
  deploymentLabeling := SeLe4n.Kernel.simDeploymentLabeling
  -- WS-SX SX60.1: each witness starts on a configured context of its domain.
  initialContexts := simInitialContexts
  -- PR #889 review round 5: the harness witnesses (`harnessLowerWitnessIndex`,
  -- the harness boundary) are not the simulation boot root's id
  -- (`simBootVSpaceRootObjId`, `ObjId.ofNat 1`) — decided by evaluation.
  witnessesOffBootVSpaceRoot := by
    rw [SeLe4n.Kernel.simDeploymentLabeling_separatedUpper]; decide

/-- U8-A/U-L16: Compile-time consistency theorem proving that the
    `simSubstantiveMemoryMap` used in `RuntimeContract.lean` is identical to
    `simMachineConfig.memoryMap`. This eliminates the risk of the two memory
    map definitions drifting out of sync — any change to either side will
    cause this proof to fail at build time. -/
theorem simSubstantiveMemoryMap_eq_machineConfig :
    simSubstantiveMemoryMap = simMachineConfig.memoryMap := by rfl

end SeLe4n.Platform.Sim
