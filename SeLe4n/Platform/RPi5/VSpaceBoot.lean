-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Platform.RPi5.Board
import SeLe4n.Kernel.Architecture.VSpace
import SeLe4n.Model.Object.Structures
import SeLe4n.Model.TableEntriesRead
import SeLe4n.Platform.Contract

/-!
# AN7-D.2 (PLT-M02 / PLT-M03) — RPi5 Boot VSpaceRoot

Establishes the **canonical boot-time VSpaceRoot** for the Raspberry Pi 5
(BCM2712) platform.  Before this module, every boot path refused to include
a VSpaceRoot in the `bootSafeObjectCheck` sweep (AK9-B exclusion); the bridge
theorem `bootFromPlatform_crossSubsystemInvariant` was only proven for
empty-config states.  This module closes **DEF-P-L9** (VSpaceRoot boot
exclusion deferred item) by providing:

1. `rpi5BootVSpaceRoot` — the concrete kernel-image VSpaceRoot with identity
   mappings matching `rust/sele4n-hal/src/mmu.rs::BOOT_L1_TABLE` semantics:
   kernel text/data/BSS/stack mapped RX/RW respectively, and MMIO device
   regions (UART, GIC-400 distributor, GIC-400 CPU interface) mapped RW
   non-executable.  All mappings use ASID 0 (reserved for the kernel).

2. `rpi5BootVSpaceRoot_translationsSafe` — its translations are what a boot
   root's must be (`Platform.bootRootTranslationsSafe`): something is
   mapped, every mapping W^X-compliant, within the Cortex-A76's 40-bit
   physical address space, at a canonical page-aligned address.  The
   translations are proof-only (the leaf tables and the HAL's boot table are
   the runtime truth), so the binding's entry carries this as a proof.

3. `bootSafeVSpaceRoot` / `bootSafeVSpaceRootCheck` — the facts a boot can
   check of the root: ASID within hardware bounds, no table page, no top-level
   entry naming a table.

The module is deliberately SELF-CONTAINED: it does not yet rewire
`bootFromPlatformChecked` to admit VSpaceRoot objects in `initialObjects`
(that would require a cascading update to ~50+ boot proofs that depend on
the current VSpaceRoot exclusion invariant).  Instead, it provides the
**substantive building blocks** that AN9 (Hardware-binding closure) will
compose when the H3 boot pipeline is wired to real silicon.  See
`docs/REGISTERED_DEBT.md`'s workstream registry for WS-AN's closure.

## Safety note on `insertIdentity`

The `insertIdentity` helper used to build the boot root writes the
translation view directly rather than routing through
`VSpaceRoot.mapPage` (which enforces `perms.wxCompliant`).  This bypass
is **safe by construction** because the three permission constants
(`permsTextRX`, `permsDataRW`, `permsMmioRW`) are each statically
verified `wxCompliant` by the three per-constant `decide` theorems
below; a future developer who adds a non-compliant permission constant
would see `rpi5BootVSpaceRoot_translationsSafe` fail at module build
time.

## Four-layer W^X defense composition

AK3-B and AK5-C enumerate the four-layer W^X defense:

1. **API-layer** — `vspaceMapArgsOfWords` rejects W+X perms at the ABI, read
   off seL4's rights and attributes words (`.policyDenied`).
2. **VSpace backend** — `vspaceMapPage` returns `.error .policyDenied` on
   non-compliant permissions.
3. **Page-table encoder** — `pageTableDescriptorToPerms` rejects W+X descriptor
   encodings.
4. **Hardware SCTLR_EL1.WXN bit** — enforced by the HAL at MMU init.

This module proves that the **boot-time VSpaceRoot itself** — populated
before the kernel's own W^X gates run — does not introduce any W+X mappings.
The composition with the four API-time layers above guarantees that NO code
path, boot or runtime, can establish a writable+executable mapping on RPi5.
-/

namespace SeLe4n.Platform.RPi5.VSpaceBoot

open SeLe4n
open SeLe4n.Kernel.Architecture
open SeLe4n.Model

-- ============================================================================
-- AN7-D.2.1 — Kernel image layout constants
-- ============================================================================

/-- Kernel text section base (Rust HAL `_start` at 0x80000). -/
@[inline] def kernelTextBase : PAddr := PAddr.ofNat 0x80000

/-- Approximate kernel text size (1 MiB — generous upper bound; actual kernel
    text fits well within this on a production build).  For the model this
    is one identity-mapped page whose permissions are RX; the size constant
    documents how much physical address space the kernel text occupies on
    real hardware (used by the HAL's linker script to place `.text`). -/
@[inline] def kernelTextSize : Nat := 0x100000

/-- Kernel data section base (immediately after text; 1 MiB aligned for the
    model).  RW non-executable.  Note: the base address equals
    `kernelTextBase + kernelTextSize`, anchoring the layout contract that
    kernel data immediately follows kernel text in physical memory. -/
@[inline] def kernelDataBase : PAddr := PAddr.ofNat 0x180000

/-- Kernel stack base (model: 64 KiB at a known offset).  RW non-executable. -/
@[inline] def kernelStackBase : PAddr := PAddr.ofNat 0x200000

/-- AN7-D.2.1 layout contract: the kernel data section base equals
    `kernelTextBase.toNat + kernelTextSize`.  A regression that moves
    `kernelDataBase` without updating `kernelTextSize` (or vice versa)
    fails this `rfl`-provable equality at compile time. -/
theorem kernelDataBase_follows_kernelText :
    kernelDataBase.toNat = kernelTextBase.toNat + kernelTextSize := rfl

/-- AN7-D.2.1 layout contract: `kernelTextSize` is positive (a zero-size
    kernel text would be nonsensical on any real hardware). -/
theorem kernelTextSize_positive : kernelTextSize > 0 := by decide

-- ============================================================================
-- AN7-D.2.1 — Per-region permissions
-- ============================================================================

/-- Kernel text permissions: read + execute, no write (never writable at
    runtime; discharged via the HAL's read-only section). -/
noncomputable def permsTextRX : PagePermissions :=
  { read := true, write := false, execute := true, user := false, cacheable := true }

/-- Kernel data permissions: read + write, not executable. -/
noncomputable def permsDataRW : PagePermissions :=
  { read := true, write := true, execute := false, user := false, cacheable := true }

/-- MMIO device permissions: read + write, not executable, not cacheable
    (device memory bypasses the cache). -/
noncomputable def permsMmioRW : PagePermissions :=
  { read := true, write := true, execute := false, user := false, cacheable := false }

/-- W^X sanity checks at every declared permission.  Machine-checked so a
    copy-paste error here fails the build. -/
theorem permsTextRX_wxCompliant : permsTextRX.wxCompliant = true := by decide

theorem permsDataRW_wxCompliant : permsDataRW.wxCompliant = true := by decide

theorem permsMmioRW_wxCompliant : permsMmioRW.wxCompliant = true := by decide

-- ============================================================================
-- AN7-D.2.1 — Canonical RPi5 boot VSpaceRoot
-- ============================================================================

/-- Convenience: insert a single identity mapping into a `VSpaceRoot`.  Used
    to build the boot root incrementally so each mapping is traceable.  The
    translations are proof-only (`VSpaceRoot.mappings`), so this computes
    nothing: the hardware's boot table is the HAL's.

    **WS-BP BP8.1**: public, because the QEMU `virt` binding builds its boot
    root the same way (`QemuVirt.qemuVirtBootVSpaceRoot`) — one builder for
    both boards' kernel roots rather than a second copy of it. -/
@[macro_inline] def insertIdentity (root : VSpaceRoot) (paddr : PAddr)
    (perms : PagePermissions) : VSpaceRoot :=
  root.withMappings (·.insert (VAddr.ofNat paddr.toNat) (paddr, perms))

/-- Empty boot root with ASID 0 (kernel ASID).  Public since WS-BP BP8.1, for
    the reason `insertIdentity` is. -/
def emptyBootRoot : VSpaceRoot :=
  { asid := ASID.ofNat 0 }

/-- The empty boot root carries no epoch. -/
theorem emptyBootRoot_epochsVacant : emptyBootRoot.mappingEpochs.vacant := fun v => by
  simp [emptyBootRoot, VSpaceRoot.mappingEpochs]

/-- The empty boot root holds no translation. -/
theorem emptyBootRoot_mappingsVacant : emptyBootRoot.mappings.vacant := fun v => by
  simp [emptyBootRoot, VSpaceRoot.mappings]

/-- **AN7-D.2.1**: the canonical Raspberry Pi 5 boot VSpaceRoot.  Mirrors the
    identity-mapped L1 table constructed by the Rust HAL's
    `mmu.rs::BOOT_L1_TABLE` and populates ASID 0 (kernel).  Contains five
    identity mappings (kernel text RX, kernel data RW, kernel stack RW,
    GIC-400 distributor RW non-executable, GIC-400 CPU-interface RW
    non-executable).  **Not the console**: the shipped boot hands the console
    to a user program as a device untyped (`Platform.consoleWordHandedOver`),
    so the kernel's root does not map it; the debug build's root, which keeps
    the console, is `rpi5ConsoleKeptBootVSpaceRoot`. -/
def rpi5BootVSpaceRoot : VSpaceRoot :=
  emptyBootRoot
    |> (insertIdentity · kernelTextBase permsTextRX)
    |> (insertIdentity · kernelDataBase permsDataRW)
    |> (insertIdentity · kernelStackBase permsDataRW)
    |> (insertIdentity · gicDistributorBase permsMmioRW)
    |> (insertIdentity · gicCpuInterfaceBase permsMmioRW)

/-- **The debug build's boot root**: the shipped one, and the console's page,
    which the debug build keeps as a kernel device
    (`Platform.consoleWordKept`). -/
def rpi5ConsoleKeptBootVSpaceRoot : VSpaceRoot :=
  emptyBootRoot
    |> (insertIdentity · kernelTextBase permsTextRX)
    |> (insertIdentity · kernelDataBase permsDataRW)
    |> (insertIdentity · kernelStackBase permsDataRW)
    |> (insertIdentity · uart0Base permsMmioRW)
    |> (insertIdentity · gicDistributorBase permsMmioRW)
    |> (insertIdentity · gicCpuInterfaceBase permsMmioRW)

/-- The debug build's boot root is in ASID 0 too. -/
theorem rpi5ConsoleKeptBootVSpaceRoot_asid : rpi5ConsoleKeptBootVSpaceRoot.asid = ASID.ofNat 0 :=
  rfl

/-- AN7-D.2.1: The boot root is in ASID 0 (kernel address space). -/
theorem rpi5BootVSpaceRoot_asid : rpi5BootVSpaceRoot.asid = ASID.ofNat 0 := rfl

-- ============================================================================
-- AN7-D.2.2/2.3 — what the boot root's translations are
-- ============================================================================

/-- **`v0.36.40`: the physical-address bound a boot root is held to** — the
    Cortex-A76's implemented physical address size, `ID_AA64MMFR0_EL1.PARange
    = 0b0010`, 40 bits (Cortex-A76 TRM r4p1 §B2.58).  It is the RPi5 machine
    configuration's own width (`bootRootPaddrBound_eq_physicalAddressWidth`),
    and the bound `Platform.bootRootTranslationsSafe` states. -/
noncomputable def bootRootPaddrBound : Nat := 2 ^ 40

/-- `v0.36.40`: the boot-root bound **is** the RPi5 configuration's width. -/
theorem bootRootPaddrBound_eq_physicalAddressWidth :
    bootRootPaddrBound = 2 ^ SeLe4n.Platform.RPi5.rpi5MachineConfig.physicalAddressWidth := rfl

/-- **AN7-D.2.3 / AN7-D.2.2 / WS-RC R3**: the canonical RPi5 boot root's
    translations are what a boot root's must be
    (`Platform.bootRootTranslationsSafe`): it maps something, and each of its
    five translations is W^X-compliant (one of the three permission constants,
    each `wxCompliant` by `decide` above), below the 40-bit physical address
    space and at a canonical, page-aligned address (`insertIdentity` maps each
    base to itself).  Each lookup is unfolded through the five inserts. -/
theorem rpi5BootVSpaceRoot_translationsSafe :
    SeLe4n.Platform.bootRootTranslationsSafe rpi5BootVSpaceRoot := by
  refine ⟨⟨VAddr.ofNat gicCpuInterfaceBase.toNat, ?_⟩, ?_⟩
  · simp [rpi5BootVSpaceRoot, insertIdentity]
  · intro v p perms h
    simp only [rpi5BootVSpaceRoot, insertIdentity, VSpaceRoot.mappings_withMappings,
      GhostMap.get?_insert, emptyBootRoot_mappingsVacant v] at h
    repeat' split at h
    all_goals first
      | (rename_i hv; cases h; subst hv; exact ⟨by decide, by decide, by decide, by decide⟩)
      | (cases h)

/-- The debug build's boot root's translations are a boot root's, as the
    shipped root's are. -/
theorem rpi5ConsoleKeptBootVSpaceRoot_translationsSafe :
    SeLe4n.Platform.bootRootTranslationsSafe rpi5ConsoleKeptBootVSpaceRoot := by
  refine ⟨⟨VAddr.ofNat gicCpuInterfaceBase.toNat, ?_⟩, ?_⟩
  · simp [rpi5ConsoleKeptBootVSpaceRoot, insertIdentity]
  · intro v p perms h
    simp only [rpi5ConsoleKeptBootVSpaceRoot, insertIdentity, VSpaceRoot.mappings_withMappings,
      GhostMap.get?_insert, emptyBootRoot_mappingsVacant v] at h
    repeat' split at h
    all_goals first
      | (rename_i hv; cases h; subst hv; exact ⟨by decide, by decide, by decide, by decide⟩)
      | (cases h)

/-- **WS-UC UC8: the pages the canonical RPi5 boot root maps** — the kernel's
    text, data and stack pages and the interrupt controller's two register
    pages.  The boot refuses an untyped over any of them
    (`Platform.Boot.untypedClearOfBootRoot`). -/
def rpi5BootRootPages : List PAddr :=
  [kernelTextBase, kernelDataBase, kernelStackBase, gicDistributorBase, gicCpuInterfaceBase]

/-- The pages the debug build's boot root maps: the shipped root's and the
    console's. -/
def rpi5ConsoleKeptBootRootPages : List PAddr :=
  [kernelTextBase, kernelDataBase, kernelStackBase, uart0Base, gicDistributorBase,
    gicCpuInterfaceBase]

/-- Every page the debug build's boot root maps is listed in
    `rpi5ConsoleKeptBootRootPages`. -/
theorem rpi5ConsoleKeptBootVSpaceRoot_window (v : VAddr) (p : PAddr) (perms : PagePermissions)
    (h : rpi5ConsoleKeptBootVSpaceRoot.mappings.get? v = some (p, perms)) :
    p ∈ rpi5ConsoleKeptBootRootPages := by
  simp only [rpi5ConsoleKeptBootVSpaceRoot, insertIdentity, VSpaceRoot.mappings_withMappings,
    GhostMap.get?_insert, emptyBootRoot_mappingsVacant v] at h
  repeat' split at h
  all_goals first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
       simp [rpi5ConsoleKeptBootRootPages])
    | (cases h)

/-- The debug build's boot root carries no epoch either. -/
theorem rpi5ConsoleKeptBootVSpaceRoot_epochsVacant :
    rpi5ConsoleKeptBootVSpaceRoot.mappingEpochs.vacant :=
  emptyBootRoot_epochsVacant

/-- **WS-UC UC8**: every page the canonical RPi5 boot root maps is listed in
    `rpi5BootRootPages`. -/
theorem rpi5BootVSpaceRoot_window (v : VAddr) (p : PAddr) (perms : PagePermissions)
    (h : rpi5BootVSpaceRoot.mappings.get? v = some (p, perms)) : p ∈ rpi5BootRootPages := by
  simp only [rpi5BootVSpaceRoot, insertIdentity, VSpaceRoot.mappings_withMappings,
    GhostMap.get?_insert, emptyBootRoot_mappingsVacant v] at h
  repeat' split at h
  all_goals first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
       simp [rpi5BootRootPages])
    | (cases h)

/-- **WS-SX SX53.3 part 3.4: the kernel's root carries no table page.**  It is
the kernel's global address space (`globalVSpaceRoot`, seL4's
`armKSGlobalUserVSpace`), which the boot installs in no `TTBR0_EL1` of a thread
and no ASID names, so no table map can reach it and no walk starts at it: no
table is found beneath it, whatever its top level holds.  A configured page
would name memory no untyped owns.  With the vacant epoch view
(`BootVSpaceRootEntry.hEpochs`), it is what makes the boot root meet
`asidBindingsConsistent`'s condition on a root no ASID names, and the table
fact the boot establishes (`tableEntriesAgree`) hold of it. -/
def VSpaceRootNoTablePage (root : VSpaceRoot) : Prop :=
  root.tableBase = none

/-- **AN7-D.2.4 / WS-RC R3**: the boot-safety facts a boot can check of the
    binding's root: its ASID is within hardware bounds (ASID 0 is the kernel's
    and explicitly allowed), it carries no table page, and it names no
    intermediate table (every top-level entry is invalid).  What its
    translations are is proof-only, so the binding's entry carries it
    (`BootVSpaceRootEntry.hTranslations`). -/
def bootSafeVSpaceRoot (root : VSpaceRoot) : Prop :=
  root.asid.val ≤ asidPoolCount * asidPoolSize ∧
  VSpaceRootNoTablePage root ∧ ∀ j, root.topEntries.entryIs j 0 0

/-- **AN7-D.2.4**: The canonical RPi5 boot root is boot-safe. -/
theorem rpi5BootVSpaceRoot_bootSafe :
    bootSafeVSpaceRoot rpi5BootVSpaceRoot :=
  ⟨by rw [rpi5BootVSpaceRoot_asid]; exact Nat.zero_le _, rfl, TableEntries.fresh_entryIs ()⟩

/-- **AN7-D.2.6 admit helper**: some root on the kernel's ASID is boot-safe and
    has a boot root's translations — the canonical one. -/
theorem rpi5BootVSpaceRoot_admits_bootSafe :
    ∃ root, bootSafeVSpaceRoot root ∧ root.asid = ASID.ofNat 0 ∧
      SeLe4n.Platform.bootRootTranslationsSafe root :=
  ⟨rpi5BootVSpaceRoot, rpi5BootVSpaceRoot_bootSafe, rpi5BootVSpaceRoot_asid,
    rpi5BootVSpaceRoot_translationsSafe⟩

-- ============================================================================
-- WS-RC R3 (DEEP-BOOT-01) — Bool-valued boot-safety check
-- ============================================================================

/-- **WS-RC R3 (DEEP-BOOT-01)**: Bool-valued mirror of `bootSafeVSpaceRoot`,
    the binding root's gate in `bootFromPlatformChecked`: the ASID is within
    hardware bounds, no table page is carried and no top-level entry names a
    table (WS-SX SX53.3 part 3.4).

    Companion equivalence theorem `bootSafeVSpaceRootCheck_iff` proves
    this Bool form coincides with the Prop-level `bootSafeVSpaceRoot`
    predicate. -/
def bootSafeVSpaceRootCheck (root : VSpaceRoot) : Bool :=
  decide (root.asid.val ≤ asidPoolCount * asidPoolSize) &&
  root.tableBase.isNone && root.topEntries.allInvalid

/-- **WS-RC R3**: The Bool-valued check coincides with the Prop-level
    boot-safety predicate. -/
theorem bootSafeVSpaceRootCheck_iff (root : VSpaceRoot) :
    bootSafeVSpaceRootCheck root = true ↔ bootSafeVSpaceRoot root := by
  unfold bootSafeVSpaceRootCheck bootSafeVSpaceRoot VSpaceRootNoTablePage
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc, Option.isNone_iff_eq_none,
    TableEntries.allInvalid_iff]

/-- **WS-SX SX53.3 part 3.4**: a root the check admits carries no table page. -/
theorem bootSafeVSpaceRootCheck_noTablePage {root : VSpaceRoot}
    (h : bootSafeVSpaceRootCheck root = true) : root.tableBase = none :=
  ((bootSafeVSpaceRootCheck_iff root).mp h).2.1

/-- **WS-SX SX53.2 part 3**: a root the check admits names no intermediate
table: every top-level entry is invalid. -/
theorem bootSafeVSpaceRootCheck_topClear {root : VSpaceRoot}
    (h : bootSafeVSpaceRootCheck root = true) : ∀ j, root.topEntries.entryIs j 0 0 :=
  ((bootSafeVSpaceRootCheck_iff root).mp h).2.2

/-- **WS-RC R3**: The canonical RPi5 boot root passes the Bool-valued
    boot-safety check. -/
theorem rpi5BootVSpaceRoot_bootSafeCheck :
    bootSafeVSpaceRootCheck rpi5BootVSpaceRoot = true :=
  (bootSafeVSpaceRootCheck_iff rpi5BootVSpaceRoot).mpr rpi5BootVSpaceRoot_bootSafe

/-- The debug build's boot root passes the same check. -/
theorem rpi5ConsoleKeptBootVSpaceRoot_bootSafeCheck :
    bootSafeVSpaceRootCheck rpi5ConsoleKeptBootVSpaceRoot = true :=
  (bootSafeVSpaceRootCheck_iff rpi5ConsoleKeptBootVSpaceRoot).mpr
    ⟨by rw [rpi5ConsoleKeptBootVSpaceRoot_asid]; exact Nat.zero_le _, rfl,
      TableEntries.fresh_entryIs ()⟩

-- ============================================================================
-- WS-BP BP3.2 — a configured (user) VSpace root at boot
-- ============================================================================

/-- **WS-BP BP3.2**: a VSpace root a boot configuration may install for a
    thread — the root task's, or any other boot thread's — as opposed to the
    binding's own boot root (`bootSafeVSpaceRoot`).

    * **Its ASID is a user ASID**, `1 ≤ asid ≤ asidPoolCount * asidPoolSize`.  ASID 0 is the
      kernel's (`rpi5BootVSpaceRoot_asid`), and the boot refuses two roots on
      one ASID (`Boot.bootVSpaceAsidsDistinct`), so a user root on ASID 0 would
      be refused anyway; saying so here names the fault.
    * **It maps nothing.**  A thread's address space is populated by the
      thread, from frames it retypes out of its own untypeds; a configured
      mapping would name physical memory no boot check has placed.  The
      translations are proof-only, so the configured entry carries their
      vacancy (`Boot.ObjectEntry.hMappings`) and this check reads what makes
      a mapping possible at all: every top-level entry is invalid,
      as the table page of a seL4 address space is zeroed when it is created
      (WS-SX SX53.3 part 3.4). -/
def bootSafeUserVSpaceRoot (root : VSpaceRoot) : Prop :=
  0 < root.asid.val ∧ root.asid.val ≤ asidPoolCount * asidPoolSize ∧
    ∀ j, root.topEntries.entryIs j 0 0

/-- **WS-BP BP3.2**: the Bool form the boot's object sweep evaluates.

    **WS-BP BP7.1**: its *top-level* table page is placed by the configuration-level check
    (`Platform.Boot.bootRootTablesPlaced`).

    **WS-SX SX53.3 part 3.4**: its top-level entries are all invalid, so it
    holds no intermediate table (an entry is the only record of one), read
    in place (`TableEntries.allInvalid`); a proof about a concrete root reads its
    fresh entries through `bootSafeUserVSpaceRootCheck_of_freshTop`. -/
def bootSafeUserVSpaceRootCheck (root : VSpaceRoot) : Bool :=
  decide (0 < root.asid.val) && decide (root.asid.val ≤ asidPoolCount * asidPoolSize) &&
    root.topEntries.allInvalid

/-- **WS-BP BP3.2**: the Bool check decides the predicate. -/
theorem bootSafeUserVSpaceRootCheck_iff (root : VSpaceRoot) :
    bootSafeUserVSpaceRootCheck root = true ↔ bootSafeUserVSpaceRoot root := by
  unfold bootSafeUserVSpaceRootCheck bootSafeUserVSpaceRoot
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc,
    TableEntries.allInvalid_iff]

/-- **WS-SX SX53.3 part 3.4**: the check on a root built with fresh top
entries reads its ASID alone. -/
theorem bootSafeUserVSpaceRootCheck_of_freshTop {root : VSpaceRoot}
    (h : root.topEntries = TableEntries.fresh ()) :
    bootSafeUserVSpaceRootCheck root =
      (decide (0 < root.asid.val) && decide (root.asid.val ≤ asidPoolCount * asidPoolSize)) := by
  unfold bootSafeUserVSpaceRootCheck
  rw [h, TableEntries.fresh_allInvalid, Bool.and_true]

/-- **WS-BP BP3.2**: the kernel's own boot root is not a user root — its ASID
    is the kernel's. -/
theorem rpi5BootVSpaceRoot_not_bootSafeUser :
    bootSafeUserVSpaceRootCheck rpi5BootVSpaceRoot = false := by
  unfold bootSafeUserVSpaceRootCheck
  rw [rpi5BootVSpaceRoot_asid]
  decide

/-- The RPi5 boot root carries no epoch: no capability made its mappings. -/
theorem rpi5BootVSpaceRoot_epochsVacant : rpi5BootVSpaceRoot.mappingEpochs.vacant :=
  emptyBootRoot_epochsVacant

-- ============================================================================
-- WS-BP BP3.5 — what a boot root's facts say about each mapping
-- ============================================================================

/-- **WS-BP BP3.5**: what the invariant bundle reads of a VSpace root the boot
    installs — every mapping W^X-compliant, below the page descriptor's 48-bit output address bound `2^48`
    (`boundedAddressTranslation`'s default), at a canonical, page-aligned
    virtual address.

    Both kinds of boot root satisfy it, for different reasons: the binding's
    because its entry says so of every translation
    (`bootRootTranslationsSafe_mappingsSafe`), a thread's because it maps
    nothing (`bootSafeUserVSpaceRoot_mappingsSafe`). -/
def bootVSpaceRootMappingsSafe (root : VSpaceRoot) : Prop :=
  ∀ (v : VAddr) (p : PAddr) (perms : PagePermissions),
    root.mappings[v]? = some (p, perms) →
      perms.wxCompliant = true ∧ p.toNat < 2^48 ∧ v.isCanonical = true ∧
        v.toNat % pageBytes = 0

/-- **WS-BP BP3.5**: the binding's boot root satisfies the per-mapping facts —
    its entry states them of every translation, and the Cortex-A76's 40-bit
    physical address space lies below the LPA bound. -/
theorem bootRootTranslationsSafe_mappingsSafe {root : VSpaceRoot}
    (h : SeLe4n.Platform.bootRootTranslationsSafe root) : bootVSpaceRootMappingsSafe root := by
  intro v p perms hMap
  obtain ⟨hWx, hPa, hVa, hAl⟩ := h.2 v p perms hMap
  exact ⟨hWx, Nat.lt_trans hPa (by decide), hVa, hAl⟩

/-- **WS-BP BP3.5**: a thread's boot root satisfies the per-mapping facts
    vacuously — it maps nothing. -/
theorem bootSafeUserVSpaceRoot_mappingsSafe {root : VSpaceRoot}
    (hVac : root.mappings.vacant) : bootVSpaceRootMappingsSafe root := by
  intro v p perms hMap
  rw [GhostMap.getElem?_eq_get?, hVac v] at hMap
  cases hMap

end SeLe4n.Platform.RPi5.VSpaceBoot
