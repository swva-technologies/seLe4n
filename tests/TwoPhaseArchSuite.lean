-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n
import SeLe4n.Testing.Helpers
import SeLe4n.Testing.StateBuilder
import SeLe4n.Model.Builder
-- WS-RC R3 (DEEP-BOOT-01): regression coverage for the boot VSpaceRoot
-- threading exercises `bootFromPlatformChecked`, the canonical RPi5
-- boot VSpace, and the `installBootVSpaceRoot` post-state.
import SeLe4n.Platform.Boot
import SeLe4n.Platform.RPi5.Contract
import SeLe4n.Platform.RPi5.VSpaceBoot
import SeLe4n.Platform.Sim.Contract
import SeLe4n.Kernel.Architecture.VSpaceInvariant
import SeLe4n.Testing.SpecCopies

/-!
# Q9-A: Two-Phase Architecture Integration Test Suite

Integration tests covering the builder and boot pipeline. Each test maps to a
TPH-* scenario from the WS-Q master plan.

## Coverage Matrix

| TPH | Description                              | Test(s)            |
|-----|------------------------------------------|--------------------|
| 001 | Build IntermediateState from empty+objs  | tph001_*           |
| 015 | WS-RC R3 boot VSpaceRoot threading       | tph015_*           |

The frozen-state scenarios (TPH-002 to TPH-014) ran against the frozen copy of
the kernel, which has been deleted; the live operations they exercised are
covered by the subsystem suites.
-/

open SeLe4n.Kernel.Concurrency (bootCoreId)
open SeLe4n.Model
open SeLe4n.Model.Builder
open SeLe4n.Platform
open SeLe4n.Platform.Boot
open SeLe4n.Kernel.Architecture

namespace SeLe4n.Testing.TwoPhaseArchSuite

/-- This suite's assertion is `SeLe4n.Testing.expectCond` at this suite's tag.

`SeLe4n/Testing/Helpers.lean` states in as many words that "all test suites
should import this module rather than defining private copies of these
functions", and this suite carried a private copy that differed only in the
capitalisation of its failure word.

Every label carries its scenario id and a letter indexing the assertion within
that scenario (`TPH-001a`, `TPH-001b`, ...) — running across the scenario's
sub-functions in declaration order, so two assertions that print the same text
are distinguishable.  That is
the convention `tests/fixtures/two_phase_arch_smoke.expected` asserts in its
`expected_trace_fragment` column, and `scripts/test_tier2_trace.sh` checks the
relation against this suite's real output. -/
private def expect (label : String) (cond : Bool) : IO Unit :=
  SeLe4n.Testing.expectCond "two-phase" label cond

/-- Helper: construct a minimal test TCB. -/
private def mkTcb (tid : Nat) (prio : Nat := 0) (dom : Nat := 0) : TCB :=
  { tid := (.ofNat tid), priority := .ofNat prio, domain := .ofNat dom,
    spaceCaps := .ofVector (SeLe4n.Model.TCB.spaceCellsOf ⟨0⟩ ⟨0⟩), ipcBuffer := (SeLe4n.VAddr.ofNat 0) }

-- ============================================================================
-- TPH-001: Build IntermediateState from Empty + Objects
-- ============================================================================

/-- TPH-001a: mkEmptyIntermediateState satisfies all invariants. -/
private def tph001a_emptyBuilder : IO Unit := do
  let ist := (mkEmptyIntermediateState ())
  -- Empty state must have allTablesInvExtK (proven at compile time)
  expect "TPH-001a empty builder valid" true
  -- Empty state has no objects
  expect "TPH-001b empty objects" (ist.state.objectIds.length == 0)
  expect "TPH-001c every IRQ line inactive" (!ist.state.irqSignalLines.mem 3)

/-- TPH-001b: Builder.createObject inserts and preserves invariants. -/
private def tph001b_builderPipeline : IO Unit := do
  let ist := (mkEmptyIntermediateState ())
  -- Create a TCB — TCBs have no embedded hash tables, so proofs are trivial
  let tcb1 := KernelObject.tcb (mkTcb 1 10 0)
  let ist1 := Builder.createObject ist ⟨1⟩ tcb1
  expect "TPH-001d one object" (ist1.state.objectIds.length == 1)
  expect "TPH-001e object findable" ((ist1.state.objects[(⟨1⟩ : ObjId)]?).isSome)
  -- Create a second TCB
  let tcb2 := KernelObject.tcb (mkTcb 2 5 0)
  let ist2 := Builder.createObject ist1 ⟨2⟩ tcb2
  expect "TPH-001f two objects" (ist2.state.objectIds.length == 2)
  expect "TPH-001g both findable" ((ist2.state.objects[(⟨1⟩ : ObjId)]?).isSome &&
    (ist2.state.objects[(⟨2⟩ : ObjId)]?).isSome)

-- ============================================================================
-- TPH-015 (WS-RC R3 / DEEP-BOOT-01): Boot VSpaceRoot threading
-- ============================================================================

/-- WS-RC R3 baseline: build a minimal `PlatformConfig` carrying the
    canonical RPi5 boot VSpaceRoot.  Empty
    `initialObjects` keep the test scope narrow — we are exclusively
    exercising the new `installBootVSpaceRoot` step. -/
private def tph015BootConfig : PlatformConfig :=
  { initialObjects := []
    machineConfig := SeLe4n.defaultMachineConfig
    bootVSpaceRoot := some SeLe4n.Platform.RPi5.rpi5BootVSpaceRootEntry }

/-- TPH-015a: `bootFromPlatformChecked` succeeds on a config carrying
    the canonical RPi5 boot VSpaceRoot.  The empty-irq, empty-objects
    config trivially passes all gates; the new R3 gates
    (`bootVSpaceRootObjIdDistinct`, `bootVSpaceRootSafe`) succeed
    because the canonical root passes the boot-safety predicate and
    its ObjId does not collide with any (empty) initialObjects entry. -/
private def tph015a_bootSucceeds : IO Unit := do
  match bootFromPlatformChecked tph015BootConfig with
  | .ok _ => expect "TPH-015a boot succeeds with rpi5BootVSpaceRoot" true
  | .error e =>
      throw <| IO.userError s!"tph015a: bootFromPlatformChecked failed: {e}"

/-- TPH-015b: After a successful checked boot, the post-state object
    store contains a VSpaceRoot at the reserved boot ObjId.  This is
    the headline assertion of plan §7.3 R3.7: "post-boot the kernel
    state contains a VSpaceRoot ObjId entry". -/
private def tph015b_postBootHasVSpaceRoot : IO Unit := do
  match bootFromPlatformChecked tph015BootConfig with
  | .ok ist =>
      let oid := SeLe4n.Platform.RPi5.rpi5BootVSpaceRootObjId
      match ist.state.objects[oid]? with
      | some (KernelObject.vspaceRoot vsr) =>
          expect "TPH-015b post-boot objects has rpi5BootVSpaceRoot at reserved ObjId"
            (vsr.asid == SeLe4n.Platform.RPi5.VSpaceBoot.rpi5BootVSpaceRoot.asid)
      | some other =>
          throw <| IO.userError s!"tph015b: object at {repr oid} is not a VSpaceRoot: {repr other}"
      | none =>
          throw <| IO.userError "tph015b: no object at reserved boot VSpace ObjId"
  | .error e =>
      throw <| IO.userError s!"tph015b: bootFromPlatformChecked failed: {e}"

/-- TPH-015c: After a successful checked boot, the `wxExclusiveInvariant`
    holds for the post-state.  This validates that the boot VSpaceRoot's
    proven W^X compliance carries through to the runtime invariant
    surface — the headline correctness claim of WS-RC R3. -/
private def tph015c_postBootWxInvariantHolds : IO Unit := do
  match bootFromPlatformChecked tph015BootConfig with
  | .ok ist =>
      -- We cannot evaluate the invariant directly (it's a Prop), but
      -- we can witness its discharge by inspecting the boot VSpace
      -- root's mappings and checking each is wxCompliant — exactly
      -- what `wxExclusiveInvariant` quantifies over.
      let oid := SeLe4n.Platform.RPi5.rpi5BootVSpaceRootObjId
      -- WS-SX words row: the translation view is proof-only, so the witness
      -- is that the stored root is the binding's, whose translations are
      -- W^X-compliant by `rpi5BootVSpaceRoot_translationsSafe`.
      match ist.state.objects[oid]? with
      | some (KernelObject.vspaceRoot vsr) =>
          expect "TPH-015c post-boot rpi5BootVSpaceRoot satisfies wxExclusiveInvariant"
            (vsr == SeLe4n.Platform.RPi5.VSpaceBoot.rpi5BootVSpaceRoot)
      | _ =>
          throw <| IO.userError "tph015c: no boot VSpaceRoot found"
  | .error e =>
      throw <| IO.userError s!"tph015c: bootFromPlatformChecked failed: {e}"

/-- TPH-015d: After a successful checked boot, the boot VSpaceRoot is the
    kernel's global address space at the reserved ObjId, and the ASID table
    binds nothing at its ASID 0 (WS-SX SX53.2 part 3: an unassigned root holds
    `ASID.invalid`, which the table never binds). -/
private def tph015d_bootRootIsGlobalVSpace : IO Unit := do
  match bootFromPlatformChecked tph015BootConfig with
  | .ok ist =>
      let asid := SeLe4n.Platform.RPi5.VSpaceBoot.rpi5BootVSpaceRoot.asid
      let oid := SeLe4n.Platform.RPi5.rpi5BootVSpaceRootObjId
      expect "TPH-015d post-boot global VSpace root is the reserved ObjId"
        (ist.state.globalVSpaceRoot == some oid)
      expect "TPH-015d the boot VSpace root holds ASID 0"
        (asid == SeLe4n.ASID.invalid)
      expect "TPH-015d the ASID table binds nothing at ASID 0"
        (ist.state.asidLookup asid).isNone
  | .error e =>
      throw <| IO.userError s!"tph015d: bootFromPlatformChecked failed: {e}"

/-- TPH-015e: `bootVSpaceRoot = none` configs preserve the pre-R3
    behaviour: `bootFromPlatformChecked` matches `bootEnableInterruptsOp
    (bootFromPlatform _)` with no boot VSpaceRoot installed.  This is
    the equality-theorem regression for `bootFromPlatformChecked_eq_bootFromPlatform`. -/
private def tph015e_noBootVSpaceCompat : IO Unit := do
  let cfg : PlatformConfig :=
    { initialObjects := [], machineConfig := SeLe4n.defaultMachineConfig
      bootVSpaceRoot := none }
  match bootFromPlatformChecked cfg with
  | .ok ist =>
      -- No VSpaceRoot in the post-boot state — verify by checking
      -- the reserved boot ObjId AND the entire object store size.
      let oid := SeLe4n.Platform.RPi5.rpi5BootVSpaceRootObjId
      let absent : Bool := match ist.state.objects[oid]? with
        | some (KernelObject.vspaceRoot _) => false
        | _ => true
      expect "TPH-015e bootVSpaceRoot = none yields no VSpace at reserved ObjId" absent
      -- Stronger: object store should be empty since initialObjects is empty.
      expect "TPH-015f bootVSpaceRoot = none yields empty object store"
        (ist.state.objectIds.length == 0)
  | .error e =>
      throw <| IO.userError s!"tph015e: bootFromPlatformChecked (no boot VSpace) failed: {e}"

/-- TPH-015f: ObjId collision rejection.  A config that places a
    boot VSpaceRoot at the same ObjId as an `initialObjects` entry
    must be rejected by the new `bootVSpaceRootObjIdDistinct` gate. -/
private def tph015f_objIdCollisionRejected : IO Unit := do
  -- Construct an initial object (a TCB) at the same ObjId as the
  -- canonical RPi5 boot VSpace (`rpi5BootVSpaceRootObjId`).  Per
  -- audit plan §7.3 R3.3, this collision must surface as a config
  -- error.  WS-RC R3 audit fix: tracked ObjIds are now ObjId 1 (not
  -- the reserved sentinel ObjId 0), so the test exercises a real
  -- non-sentinel collision.
  let tcb : KernelObject := KernelObject.tcb
    { tid := ⟨1⟩, priority := ⟨0⟩, domain := ⟨0⟩,
      spaceCaps := .ofVector (SeLe4n.Model.TCB.spaceCellsOf ⟨0⟩ ⟨0⟩),
      ipcBuffer := (SeLe4n.VAddr.ofNat 0) }
  let entry : ObjectEntry := {
    id := SeLe4n.Platform.RPi5.rpi5BootVSpaceRootObjId
    obj := tcb
    hSlots := fun _ h => nomatch h
    hMappings := fun _ h => nomatch h }
  let cfg : PlatformConfig :=
    { initialObjects := [entry],
      machineConfig := SeLe4n.defaultMachineConfig
      bootVSpaceRoot := some SeLe4n.Platform.RPi5.rpi5BootVSpaceRootEntry }
  match bootFromPlatformChecked cfg with
  | .ok _ =>
      throw <| IO.userError "tph015f: ObjId collision should be rejected, but boot succeeded"
  | .error _ =>
      expect "TPH-015g ObjId collision between initialObjects and bootVSpaceRoot rejected" true

/-- TPH-015j (audit fix for Issue #3): Sentinel ObjId for boot
    VSpaceRoot rejected.  The `bootVSpaceRootObjIdNonSentinel` gate
    forbids using `ObjId.sentinel` (= ObjId 0) for the boot VSpace
    since the sentinel is reserved as "unallocated" per H-06/WS-E3. -/
private def tph015j_sentinelBootVSpaceObjIdRejected : IO Unit := do
  -- Construct a boot VSpaceRoot entry at the reserved sentinel ObjId.
  let entry : SeLe4n.Platform.BootVSpaceRootEntry := {
    id := SeLe4n.ObjId.sentinel
    root := SeLe4n.Platform.RPi5.VSpaceBoot.rpi5BootVSpaceRoot
    hEpochs := SeLe4n.Platform.RPi5.VSpaceBoot.rpi5BootVSpaceRoot_epochsVacant
    hTranslations := SeLe4n.Platform.RPi5.rpi5BootVSpaceRootEntry.hTranslations
    window := SeLe4n.Platform.RPi5.rpi5BootVSpaceRootEntry.window
    hWindow := SeLe4n.Platform.RPi5.rpi5BootVSpaceRootEntry.hWindow }
  let cfg : PlatformConfig :=
    { initialObjects := [],
      machineConfig := SeLe4n.defaultMachineConfig
      bootVSpaceRoot := some entry }
  match bootFromPlatformChecked cfg with
  | .ok _ =>
      throw <| IO.userError "tph015j: sentinel boot VSpace ObjId should be rejected, but boot succeeded"
  | .error _ =>
      expect "TPH-015i sentinel boot VSpace ObjId rejected (audit fix Issue #3)" true

/-- TPH-015g (WS-BP BP3.2): the object sweep refuses the kernel's boot
    VSpaceRoot as a *configured* object — the runtime evaluation of
    `bootSafeObjectCheck_refuses_rpi5BootVSpaceRoot`.  The binding's root is
    admitted where it is installed (`bootVSpaceRootSafe`, TPH-015a); the sweep
    asks the thread's question, and the kernel's map is not a thread's. -/
private def tph015g_admissionWitness : IO Unit := do
  expect "TPH-015l bootSafeObjectCheck refuses rpi5BootVSpaceRoot as a configured object"
    (!bootSafeObjectCheck (KernelObject.vspaceRoot
      SeLe4n.Platform.RPi5.VSpaceBoot.rpi5BootVSpaceRoot))

/-- TPH-015h: Sim-platform parity.  The simulation boot VSpaceRoot passes
    the binding-root check (`bootSafeVSpaceRootCheck`) and — like the RPi5
    root — is refused by the configured-object sweep. -/
private def tph015h_simBootVSpaceRoot : IO Unit := do
  expect "TPH-015m simBootVSpaceRoot passes the binding-root check"
    (SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeVSpaceRootCheck
      SeLe4n.Platform.Sim.simBootVSpaceRoot)
  expect "TPH-015m bootSafeObjectCheck refuses simBootVSpaceRoot as a configured object"
    (!bootSafeObjectCheck (KernelObject.vspaceRoot
      SeLe4n.Platform.Sim.simBootVSpaceRoot))

/-- TPH-015s (WS-SX SX53.3 part 3.4): the binding-root check refuses a kernel
    root that carries a table page.  The kernel's root is named by no ASID
    (`globalVSpaceRoot`), so `asidBindingsConsistent` holds it to no mapping
    epoch and no table; with no table page no walk starts at it, which is what
    the check's `VSpaceRootNoTablePage` conjunct keeps.  The relation broken is
    that one alone: the same root with no table page is admitted, by the check
    and by the boot. -/
private def tph015s_kernelRootTableRefused : IO Unit := do
  let base := SeLe4n.Platform.Sim.simBootVSpaceRoot
  let tabled : VSpaceRoot :=
    { base with tableBaseWord := 0x7000, tableBased := true }
  expect "TPH-015s a binding root with a table page is refused"
    (!SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeVSpaceRootCheck tabled)
  expect "TPH-015s CONTROL: the same root with no table page is admitted"
    (SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeVSpaceRootCheck base)
  -- The table page leaves the translation and epoch views as they are, so
  -- the simulation root's facts carry over.
  let cfgOf : (root : VSpaceRoot) → root.mappingsGhost = base.mappingsGhost →
      root.mappingEpochsGhost = base.mappingEpochsGhost → PlatformConfig :=
    fun root hM hE =>
      { initialObjects := [],
        machineConfig := SeLe4n.defaultMachineConfig,
        bootVSpaceRoot := some
          { id := SeLe4n.ObjId.ofNat 1, root := root,
            hEpochs := by
              show root.mappingEpochsGhost.out.vacant
              rw [hE]; exact SeLe4n.Platform.Sim.simBootVSpaceRootEntry.hEpochs
            hTranslations := by
              show SeLe4n.Platform.bootRootTranslationsSafe root
              unfold SeLe4n.Platform.bootRootTranslationsSafe VSpaceRoot.mappings
              rw [hM]; exact SeLe4n.Platform.Sim.simBootVSpaceRoot_translationsSafe
            window := SeLe4n.Platform.Sim.simBootVSpaceRootEntry.window
            hWindow := by
              intro v p perms h
              unfold VSpaceRoot.mappings at h
              rw [hM] at h
              exact SeLe4n.Platform.Sim.simBootVSpaceRootEntry.hWindow v p perms h } }
  expect "TPH-015s the boot refuses a kernel root with a table page, by the boot-safety gate"
    (match bootFromPlatformChecked (cfgOf tabled rfl rfl) with
      | .error e => e == bootVSpaceRootUnsafeBootError
      | .ok _ => false)
  expect "TPH-015s CONTROL: the boot installs the same root with no table page"
    (match bootFromPlatformChecked (cfgOf base rfl rfl) with
      | .error _ => false
      | .ok _ => true)

/-- WS-BP BP7.1: the table page a configured root at `id` owns — one page of
    the fixture's pool (`withRpi5Root`), distinct per id, since two roots over
    one table would be one address space (`bootRootTablesPlaced`). -/
private def fixtureTablePage (id : Nat) : SeLe4n.PAddr :=
  SeLe4n.PAddr.ofNat (0x0FFF_0000 + (id % 16) * 4096)

/-- WS-BP BP3.2: an empty user VSpace root on `asid`, as a configured entry
    at `id` — owning its pool page since WS-BP BP7.1 (`v0.36.13`). -/
private def userRootEntry (id asid : Nat) : ObjectEntry :=
  { id := SeLe4n.ObjId.ofNat id
    obj := KernelObject.vspaceRoot
      { asid := SeLe4n.ASID.ofNat asid
        tableBaseWord := (fixtureTablePage id).word, tableBased := true }
    hSlots := fun _ h => nomatch h
    hMappings := fun _ h => by
      cases h; exact VSpaceRoot.mappings_vacant_of_ghost rfl }

/-- WS-BP BP3.2: a config carrying the RPi5 binding root and `objs`. -/
private def withRpi5Root (objs : List ObjectEntry) : PlatformConfig :=
  { -- WS-SX SX53.2 part 4, part 8: a configured root's ASID lies in a pool the
    -- boot makes; the pool object of slot 0, at id 50, holds the fixtures' ASIDs.
    initialObjects := withBootAsidPools objs [(0, SeLe4n.ObjId.ofNat 50)],
    machineConfig := { SeLe4n.defaultMachineConfig with
      kernelReserved := [{ base := SeLe4n.PAddr.ofNat 0, size := 0x1000_0000, kind := .reserved }]
      bootTablePool := (List.range 16).map fun (i : Nat) => SeLe4n.PAddr.ofNat (0x0FFF_0000 + i * 4096) }
    bootVSpaceRoot := some SeLe4n.Platform.RPi5.rpi5BootVSpaceRootEntry }

/-- TPH-015n (WS-BP BP3.2): a configured thread's VSpace root is admitted
    **and its ASID is registered** — the write whose absence was the whole
    reason the retired gate refused every configured root.  The binding's root
    stays the kernel's global address space beside it, at ASID 0, which the
    table never binds (WS-SX SX53.2 part 3). -/
private def tph015n_userVSpaceAdmittedAndRegistered : IO Unit := do
  match bootFromPlatformChecked (withRpi5Root [userRootEntry 9 1]) with
  | .error e => throw <| IO.userError s!"tph015n: user VSpace root refused: {e}"
  | .ok ist =>
      expect "TPH-015n configured user VSpace root admitted with its ASID registered"
        (ist.state.asidLookup (SeLe4n.ASID.ofNat 1) == some (SeLe4n.ObjId.ofNat 9))
      expect "TPH-015n binding root stays the global address space beside it"
        (ist.state.globalVSpaceRoot == some SeLe4n.Platform.RPi5.rpi5BootVSpaceRootObjId &&
          (ist.state.asidLookup (SeLe4n.ASID.ofNat 0)).isNone)

/-- Re-addressing a root to another ASID keeps its (ghost) epoch view, so a
vacant view stays vacant. -/
private theorem rootWithAsid_epochsVacant {r : VSpaceRoot} (a : SeLe4n.ASID)
    (h : r.mappingEpochs.vacant) : ({ r with asid := a }).mappingEpochs.vacant := h

/-- TPH-015o (WS-BP BP3.2): two VSpace roots on one ASID are refused —
    between two configured roots, and between a configured root and the
    binding's.  A registration is an insert, so a collision would re-point
    the first root's ASID at the second. -/
private def tph015o_asidCollisionRefused : IO Unit := do
  expect "TPH-015o two configured roots on one ASID refused"
    (!(bootFromPlatformChecked (withRpi5Root [userRootEntry 9 1, userRootEntry 10 1])).isOk)
  expect "TPH-015o distinct ASIDs admitted (control)"
    ((bootFromPlatformChecked (withRpi5Root [userRootEntry 9 1, userRootEntry 10 2])).isOk)
  expect "TPH-015o configured root on the binding root's ASID refused"
    (!bootVSpaceAsidsDistinct
      { withRpi5Root [userRootEntry 9 1] with
        bootVSpaceRoot := some
          { id := SeLe4n.Platform.RPi5.rpi5BootVSpaceRootObjId,
            root := { SeLe4n.Platform.RPi5.VSpaceBoot.rpi5BootVSpaceRoot with
              asid := SeLe4n.ASID.ofNat 1 },
            hEpochs := rootWithAsid_epochsVacant (SeLe4n.ASID.ofNat 1)
              SeLe4n.Platform.RPi5.VSpaceBoot.rpi5BootVSpaceRoot_epochsVacant
            hTranslations := SeLe4n.Platform.RPi5.VSpaceBoot.rpi5BootVSpaceRoot_translationsSafe
            window := SeLe4n.Platform.RPi5.VSpaceBoot.rpi5BootRootPages
            hWindow := SeLe4n.Platform.RPi5.VSpaceBoot.rpi5BootVSpaceRoot_window } })

/-- TPH-015p (WS-BP BP3.2): a configured root on the kernel's ASID is refused
    by the user-root check.  A configured root carrying a mapping cannot be
    written at all: `ObjectEntry.hMappings` demands a vacant root. -/
private def tph015p_userRootShapeRefused : IO Unit := do
  expect "TPH-015p configured root on ASID 0 refused"
    (!(bootFromPlatformChecked (withRpi5Root [userRootEntry 9 0])).isOk)

/-- WS-BP BP3.5: a configured CNode at `id` holding `cap` in slot 1. -/
private def cnodeHolding (id : Nat) (cap : Capability) : ObjectEntry :=
  { id := SeLe4n.ObjId.ofNat id
    obj := .cnode (SeLe4n.Platform.RPi5.rpi5InitialCNode [(SeLe4n.Slot.ofNat 1, cap)])
    hSlots := fun _ h => by cases h; exact CNode.slotsUnique_holds _
    hMappings := fun _ h => nomatch h }

/-- TPH-015q (WS-BP BP3.5): a configured CNode holding a **reply capability**
    is refused.  At boot a reply capability can only dangle — reply capabilities
    are minted at runtime from retyped Reply objects — and the state it would
    install violates `replyCapPointsToValidReply`.  Until BP3.5 the runtime CNode
    check looked at the CNode's shape and at nothing its slots held, so this
    configuration booted.  The control is the same CNode holding an object
    capability, which boots: the refusal is about the reply capability, not the
    CNode.  The control's capability names the CNode itself, since a capability
    naming an object the boot does not install is refused on its own account
    (WS-ZA ZA5.4 part 18).  (The check's badge half has no runtime witness: every public `Badge`
    constructor yields a valid badge.) -/
private def tph015q_replyCapInBootCNodeRefused : IO Unit := do
  let replyCap : Capability :=
    (Capability.of (.replyCap (SeLe4n.ReplyId.ofNat 20)) (AccessRightSet.ofList [.grant]))
  let objectCap : Capability :=
    SeLe4n.Platform.RPi5.rpi5InitialCap (SeLe4n.ObjId.ofNat 9) [.read]
  expect "TPH-015q CNode check refuses a slot holding a reply capability"
    (!bootSafeObjectCheck (cnodeHolding 9 replyCap).obj)
  expect "TPH-015q CNode check admits a slot holding an object capability (control)"
    (bootSafeObjectCheck (cnodeHolding 9 objectCap).obj)
  expect "TPH-015q checked boot refuses a configured CNode holding a reply capability"
    (!(bootFromPlatformChecked (withRpi5Root [cnodeHolding 9 replyCap])).isOk)
  expect "TPH-015q checked boot admits the same CNode holding an object capability (control)"
    ((bootFromPlatformChecked (withRpi5Root [cnodeHolding 9 objectCap])).isOk)

end SeLe4n.Testing.TwoPhaseArchSuite

-- ============================================================================
-- Main test runner
-- ============================================================================

open SeLe4n.Testing.TwoPhaseArchSuite in
def main : IO Unit := do
  IO.println "━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━"
  IO.println "  Q9-A Two-Phase Architecture Integration Suite"
  IO.println "━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━"

  IO.println "--- TPH-001: Builder Pipeline ---"
  tph001a_emptyBuilder
  tph001b_builderPipeline

  IO.println "--- TPH-015: WS-RC R3 Boot VSpaceRoot Threading ---"
  tph015a_bootSucceeds
  tph015b_postBootHasVSpaceRoot
  tph015c_postBootWxInvariantHolds
  tph015d_bootRootIsGlobalVSpace
  tph015e_noBootVSpaceCompat
  tph015f_objIdCollisionRejected
  tph015g_admissionWitness
  tph015h_simBootVSpaceRoot
  tph015n_userVSpaceAdmittedAndRegistered
  tph015o_asidCollisionRefused
  tph015p_userRootShapeRefused
  tph015q_replyCapInBootCNodeRefused
  tph015j_sentinelBootVSpaceObjIdRejected
  tph015s_kernelRootTableRefused

  IO.println "━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━"
  IO.println "  All 16 two-phase architecture tests passed!"
  IO.println "━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━"
