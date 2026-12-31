-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Testing.ObjectRepr
import SeLe4n.Kernel.Architecture.CacheModel
import SeLe4n.Kernel.Architecture.PerCoreCacheModel
import SeLe4n.Kernel.Lifecycle.Operations.RetypeWrappers
import SeLe4n.Kernel.SyscallDispatchEntry
import SeLe4n.Kernel.API
import SeLe4n.Platform.FFI
import SeLe4n.Model.State
import SeLe4n.Testing.StateBuilder
import SeLe4n.Testing.HardwareCaches
import SeLe4n.Testing.RecordDecisions
import SeLe4n.Testing.SpecCopies

/-!
# WS-SM SM7.D — Cache maintenance broadcast suite

Tier-2 (runtime) + Tier-3 (surface anchor) coverage for the WS-SM Phase
SM7.D deliverables (WS-SM SM7 §5,
sub-tasks SM7.D.1–SM7.D.4):

* **SM7.D.1** — the instruction-cache broadcast.  `IC IALLU` reaches only
  the executing PE (the SMP hazard); `IC IALLUIS` / `IC IVAU` reach every
  core of the shareability domain.
* **SM7.D.2** — data-cache maintenance by VA to the Point of Coherency is
  system-wide, with no target set to get wrong; and the *clean-to-PoU*
  obligation kernel code-write sites carry, which the re-type discharges
  by emission (§3.13) and boot still owes (SM10.1).
* **SM7.D.3** — the DMA scope boundary, machine-checked as a tripwire.
* **SM7.D.4** — `icacheCoherent_perCore`, the 14th
  `proofLayerInvariantBundle` conjunct, and its live-path preservation.

Structure:

* **§1 Surface anchors** — every public SM7.D symbol resolves at
  elaboration time (a rename or removal fails the build).
* **§2 Elaboration-time witnesses** — decidable examples and theorem
  applications for the headline SM7.D facts.
* **§3 Runtime assertions** — `lake exe smp_cache_maintenance_suite`
  computes the actual per-core cache evolutions on concrete scenarios,
  including real page-table-backed states driven through the **live**
  `.vspaceUnmap` dispatch arm, and the untyped carve's frame scrub.
-/

namespace SeLe4n.Testing.SmpCacheMaintenance

open SeLe4n.Model
open SeLe4n.Kernel
open SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency

-- ============================================================================
-- §1  Surface anchors (Tier-3)
-- ============================================================================

-- SM7.D.1 granularity contract (page operand vs line-granular instruction):
#check @pageBytes
#check @cacheLineBytes
#check @icacheLinesPerPage
#check @icacheLinesPerPage_covers_page
#check @icacheLinesPerPage_eq

-- SM7.D.1 the emission ledger (exact runtime operand recovery):
#check @ICacheInvalidation.covers
#check @ICacheInvalidation.covers_refl
#check @ICacheInvalidation.covers_trans
#check @ICacheInvalidation.iallu_covers_ivauPage
#check @ICacheInvalidation.iallu_not_covers_unifyPage
#check @ICacheInvalidation.ivauPage_not_covers_of_ne
#check @byteRangeContains
#check @byteRangeContains_iff
#check @byteRangeContains_refl
#check @byteRangeContains_trans
#check @ICacheInvalidation.isDomainWide
#check @ICacheInvalidation.cleanRangeIallu_covers_iallu
#check @ICacheInvalidation.cleanRangeIallu_covers_ivauPage
#check @ICacheInvalidation.cleanRangeIallu_covers_unifyPage
#check @ICacheInvalidation.iallu_not_covers_cleanRangeIallu
#check @ICacheInvalidation.unifyPage_not_covers_cleanRangeIallu
#check @IcacheOwed.ops
#check @IcacheOwed.record
#check @IcacheOwed.record_covered
#check @IcacheOwed.record_keeps
#check @IcacheOwed.ops_record_ivauPage_of_code
#check @SeLe4n.Testing.owedOps_eq
#check @icacheLineMatches_of_covers
#check @applyICacheInvalidation_subset_of_covers
#check @SeLe4n.Model.SystemState.pendingIcacheMaintenance
#check @SeLe4n.Model.default_pendingIcacheMaintenance
#check @SeLe4n.Model.storeObject_pendingIcacheMaintenance_eq
#check @recordIcacheMaintenance
#check @recordIcacheMaintenance_ne_nil
#check @recordIcacheMaintenance_keeps
#check @recordIcacheMaintenance_covered
#check @recordIcacheMaintenance_of_nil
#check @clearIcacheMaintenance
#check @clearIcacheMaintenance_pending
#check @clearIcacheMaintenance_frame
#check @clearIcacheMaintenance_preserves_icacheCoherent_perCore
#check @clearIcacheMaintenance_preserves_tlbInvalidationConsistent_perCore
#check @SeLe4n.Kernel.OffSchedulerAgrees.pendingIcacheMaintenance
#check @SeLe4n.Platform.Boot.bootFromPlatform_pendingIcacheMaintenance_eq
#check @SeLe4n.Kernel.pendingIcacheMaintenance_write_preserves_projection

-- SX77.1 seL4's cache maintenance (`vspaceFlush`, `pageFlush`) and GetAddress:
#check @vspaceFlush
#check @pageFlush
#check @pageGetAddressOnCore
#check @CacheFlushStep.frame
#check @CacheFlushStep.pending
#check @CacheFlushStep.icacheCoherent_perCore
#check @CacheFlushStep.tlbInvalidationConsistent_perCore
#check @vspaceFlush_step
#check @pageFlush_step
#check @ICacheInvalidation.unifyPage_opTag
#check @ICacheInvalidation.unifyPage_toPaddr
#check @ICacheInvalidation.unifyPage_covers_ivauPage
#check @icacheLineMatches_unifyPage
#check @SeLe4n.Kernel.dispatchWithCapChecked_vspaceFlush_delegates
#check @SeLe4n.Kernel.dispatchWithCapChecked_pageFlush_delegates
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.decodeCacheFlushArgs
#check @SeLe4n.Kernel.Concurrency.lockSet_vspaceFlush
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_vspaceUnifyInstruction

-- SM7.D.2 the data-side dual: the clean-to-PoU obligation + its tripwire:
#check @KernelCodeWriteSite
#check @kernelCodeWriteSites
#check @kernelCodeWriteSites_complete
#check @kernelCodeWriteOwesPoUClean
#check @kernelCodeWriteSites_owe_pou_clean
#check @dischargesPoUClean
#check @dischargesPoUClean_isDomainWide
#check @kernelCodeWriteEmitted
#check @kernelCodeWriteSites_all_emitted
#check @bootImageIcacheOp
#check @bootImageIcacheOp_discharges_obligation
#check @bootImageIcacheOp_isDomainWide

-- SM7.D.1 typed operand + FFI encoding:
#check @ICacheInvalidation
#check @ICacheInvalidation.toOpTag
#check @ICacheInvalidation.toPaddr
#check @ICacheInvalidation.toOpTag_in_range
#check @ICacheInvalidation.toOpTag_distinct_constructors
#check @ICacheInvalidation.iallu_opTag
#check @ICacheInvalidation.ivauPage_opTag
#check @ICacheInvalidation.iallu_zero_operand
#check @ICacheInvalidation.ivauPage_toPaddr
#check @ICacheInvalidation.toSize
#check @ICacheInvalidation.toSize_zero_of_not_range
#check @ICacheInvalidation.cleanRangeIallu_opTag
#check @ICacheInvalidation.cleanRangeIallu_operands

-- SM7.D.1 line/state model (mounted in SystemState):
#check @ICacheLine
#check @ICacheLine.toTranslation
#check @ICacheState
#check @ICacheState.empty
#check @SystemState.perCoreICache
#check @default_perCoreICache

-- SM7.D.1 invalidation effect algebra:
#check @icacheLineMatches
#check @applyICacheInvalidation
#check @mem_applyICacheInvalidation_iff
#check @applyICacheInvalidation_removes
#check @applyICacheInvalidation_preserves_other
#check @mem_of_mem_applyICacheInvalidation
#check @applyICacheInvalidation_idempotent
#check @applyICacheInvalidation_iallu
#check @applyICacheInvalidation_domainWide
#check @icacheLineMatches_domainWide
#check @icacheLineMatches_ivauPage
#check @icacheLineMatches_iallu
#check @applyICacheInvalidation_survivor_paddr_ne

-- SM7.D.1 per-core accessors (SM4.B path-a discipline):
#check @icacheOnCore
#check @setIcacheOnCore
#check @setIcacheOnCore_icacheOnCore_self
#check @setIcacheOnCore_icacheOnCore_ne
#check @default_icacheOnCore

-- SM7.D.1 model operations:
#check @icFetchOnCore
#check @icFetchOnCore_mem
#check @icFetchOnCore_icacheOnCore_ne
#check @icFetchOnCore_frame
#check @icInvalidateOnCore
#check @icInvalidateOnCore_removes
#check @icInvalidateOnCore_icacheOnCore_ne
#check @icInvalidateOnCore_subset
#check @icInvalidateOnCore_frame

-- SM7.D.1 the broadcast + its reach:
#check @setIcacheViewOnCore
#check @icBroadcastViews
#check @icBroadcastViews_get
#check @icInvalidateBroadcast
#check @icInvalidateBroadcast_icacheOnCore
#check @icInvalidateBroadcast_subset
#check @icInvalidateBroadcast_frame
#check @icBroadcastReach
#check @icBroadcastReach_cover
#check @icBroadcastReach_nodup
#check @icInvalidateBroadcast_reaches_all_cores
#check @icInvalidateBroadcast_platform_reaches_all_cores
#check @icInvalidateBroadcast_iallu_empties

-- SM7.D.2 data-cache maintenance at the Point of Coherency:
#check @DCacheMaintenance
#check @applyDCacheMaintenance
#check @DCacheViews
#check @dcMaintenanceAllCores
#check @dcMaintenanceAllCores_get
#check @dcMaintenanceByVA_reaches_all_cores
#check @dcacheCoherentAcrossCores
#check @dcacheCoherentAcrossCores_cold
#check @dcMaintenanceAllCores_preserves_dcacheCoherentAcrossCores
#check @icInvalidateOnCore_vs_dcMaintenance_reach
#check @icInvalidateOnCore_remote_line_survives

-- SM7.D.3 the DMA scope tripwire:
#check @CoherentAgent
#check @modeledCoherentAgents
#check @mem_modeledCoherentAgents
#check @modeledCoherentAgents_no_dma_master
#check @dcMaintenance_covers_all_modeled_agents

-- SM7.D.4 the invariant + its decidable checker:
#check @icacheLineConsistent
#check @icacheCoherent_perCore
#check @icacheLineConsistent_of_frame
#check @default_icacheCoherent_perCore
#check @icacheCoherent_perCore_bootCore
#check @icInvalidateOnCore_preserves_icacheCoherent_perCore
#check @icInvalidateBroadcast_preserves_icacheCoherent_perCore
#check @icFetchOnCore_preserves_icacheCoherent_perCore
#check @icFetchOnCore_line_was_authorised
#check @cacheCoherency_cross_subsystem
#check @icInvalidateBroadcast_preserves_tlbInvalidationConsistent_perCore
#check @icInvalidateBroadcast_preserves_perCore_memory_invariants

-- SM7.D.1 live wiring (the `.vspaceUnmap` seam):
#check @withIcacheBroadcast
#check @withIcacheBroadcast_error_iff
#check @withIcacheBroadcast_none_inert
#check @withIcacheBroadcast_some_ok
#check @withIcacheBroadcast_frame
#check @unmapExecutablePaddrSpec
#check @unmapIcacheOperand
#check @unmapExecutablePaddr_of_executable
#check @unmapExecutablePaddr_eq_some
#check @unmapIcacheOperand_eq_some_iff
#check @unmapIcacheOperand_eq_none_iff
#check @vspaceUnmapPageWithShootdownAndIcacheBroadcast
#check @vspaceUnmapPageWithShootdownAndIcacheBroadcast_error_iff
#check @vspaceUnmapPageWithShootdownAndIcacheBroadcast_non_executable_inert
#check @vspaceUnmapPageWithShootdownPerCore_perCoreICache_eq
#check @unmapSurvivor_not_target
#check @vspaceUnmapPageWithShootdownAndIcacheBroadcast_preserves_icacheCoherent_perCore
#check @vspaceUnmapPageWithShootdownAndIcacheBroadcast_preserves_tlbInvalidationConsistent_perCore
#check @vspaceUnmapPageWithShootdownAndIcacheBroadcast_preserves_perCore_memory_invariants

-- The kind-agnostic type read, and the carve's scrub (WS-ZA ZA5.4 part 14: the
-- in-place retype and its instruction-cache seam are retired):
#check @SeLe4n.Model.SystemState.getObjectType?
#check @SeLe4n.Model.SystemState.getObjectType?_eq_some_of_getElem
#check @SeLe4n.Model.SystemState.getObjectType?_eq_none_of_getElem
#check @SeLe4n.Kernel.carveZeroFrame_discharges_carveScrub_obligation
#check @SeLe4n.Kernel.Architecture.zeroPage_discharges_obligation

-- SM7.D carriage: congruence, boot, information flow, FFI seam:
#check @SeLe4n.Model.storeObject_perCoreICache_eq
#check @SeLe4n.Kernel.OffSchedulerAgrees.perCoreICache
#check @SeLe4n.Platform.Boot.bootFromPlatform_perCoreICache_eq
#check @SeLe4n.Kernel.perCoreICache_write_preserves_projection
#check @SeLe4n.Platform.FFI.ffiIcMaintenance
#check @SeLe4n.Platform.FFI.icMaintenanceBroadcast
#check @SeLe4n.Platform.FFI.icMaintenanceBroadcast_iallu_encoding
#check @SeLe4n.Platform.FFI.icMaintenanceBroadcast_ivauPage_encoding
#check @SeLe4n.Platform.FFI.icMaintenanceBroadcast_cleanRangeIallu_encoding
#check @SeLe4n.Platform.FFI.completeIcacheMaintenance
#check @SeLe4n.Platform.FFI.completeIcacheMaintenance_eq_ops
#check @SeLe4n.Platform.FFI.completeIcacheMaintenance_none
#check @SeLe4n.Platform.FFI.completeIcacheMaintenance_ivau

-- The 14th `proofLayerInvariantBundle` conjunct is live (the bundle's
-- boot witness elaborates only if the conjunct is present and provable).
#check @SeLe4n.Platform.Boot.emptyBoot_proofLayerInvariantBundle
#check @SeLe4n.Kernel.Architecture.vspaceUnmapPage_perCoreICache_eq

-- ============================================================================
-- §2  Elaboration-time witnesses
-- ============================================================================

-- SM7.D.1: the FFI op-tag encoding is decidable and matches the Rust
-- `cache::decode_icache_invalidation` discriminants (0 = Iallu, 1 = Ivau).
example : ICacheInvalidation.iallu.toOpTag = 0 := by decide
example : (ICacheInvalidation.ivauPage (SeLe4n.PAddr.ofNat 0x3000)).toOpTag = 1 := by decide
example : ICacheInvalidation.iallu.toPaddr = 0 := by decide

-- SM7.D.1: `iallu` covers everything, `ivau p` covers exactly the lines
-- tagged `p` (PIPT identity).
example (l : ICacheLine) : icacheLineMatches .iallu l = true := rfl

-- SM7.D.1: the boot state's caches are cold, so the SM7.D.4 invariant holds.
example : icacheCoherent_perCore (default : SystemState) :=
  default_icacheCoherent_perCore

-- SM7.D.1: the broadcast reaches every core on this platform (BCM2712: all
-- four PEs share one Inner Shareable domain).
example (st : SystemState) (op : ICacheInvalidation) (c : CoreId) (l : ICacheLine)
    (h : icacheLineMatches op l = true) :
    l ∉ (icacheOnCore (icInvalidateBroadcast st icBroadcastReach op) c).lines :=
  icInvalidateBroadcast_platform_reaches_all_cores st op c h

-- SM7.D.2: a `DC CIVAC` by VA to PoC leaves no core holding the line — no
-- reach parameter, no protocol.
example (views : DCacheViews) (p : SeLe4n.PAddr) (c : CoreId) :
    ((dcMaintenanceAllCores views (.cleanInvalidateByVA p)).get c).dcache p = .invalid :=
  (dcMaintenanceByVA_reaches_all_cores views p).2 c

-- SM7.D.3: the model contains no non-coherent bus master (the tripwire).
example : ∀ a ∈ modeledCoherentAgents, ∃ c : CoreId, a = .core c :=
  modeledCoherentAgents_no_dma_master

-- SM7.D.4: the memory-subsystem capstone applies.
example (st : SystemState) (op : ICacheInvalidation)
    (h : icacheCoherent_perCore st) :
    (∀ (c : CoreId) {l : ICacheLine}, icacheLineMatches op l = true →
        l ∉ (icacheOnCore (icInvalidateBroadcast st icBroadcastReach op) c).lines) ∧
    icacheCoherent_perCore (icInvalidateBroadcast st icBroadcastReach op) :=
  cacheCoherency_cross_subsystem st icBroadcastReach_cover op h

-- ============================================================================
-- §3  Runtime assertions
-- ============================================================================

private def assertBool (name : String) (b : Bool) : IO Unit := do
  if b then IO.println s!"  PASS: {name}"
  else
    IO.println s!"  FAIL: {name}"
    throw (IO.userError s!"Assertion failed: {name}")

-- Concrete cores of the 4-core RPi5 topology.
private def core0 : CoreId := ⟨0, by decide⟩
private def core1 : CoreId := ⟨1, by decide⟩
private def core2 : CoreId := ⟨2, by decide⟩
private def core3 : CoreId := ⟨3, by decide⟩

private def asid5 : SeLe4n.ASID := ⟨5⟩
private def vaddrPage : SeLe4n.VAddr := fixtureUserVAddr 0x1000
private def vaddrOther : SeLe4n.VAddr := fixtureUserVAddr 0x9000
private def paddrPage : SeLe4n.PAddr := SeLe4n.PAddr.ofNat 0x2000
private def paddrOther : SeLe4n.PAddr := SeLe4n.PAddr.ofNat 0x8000

/-- Read + execute (W^X compliant: no write). -/
private def permsExec : PagePermissions :=
  { read := true, write := false, execute := true, user := true, cacheable := true }

/-- A cached instruction line for the scenario's executable mapping. -/
private def lineExec : ICacheLine :=
  { asid := asid5, vaddr := vaddrPage, paddr := paddrPage, perms := permsExec }

/-- A cached line for a *different* physical page (the selectivity witness). -/
private def lineOther : ICacheLine :=
  { asid := asid5, vaddr := vaddrOther, paddr := paddrOther, perms := permsExec }

-- ----------------------------------------------------------------------------
-- §3.1  SM7.D.1 — operand encoding + the invalidation effect algebra
-- ----------------------------------------------------------------------------

private def runOperandChecks : IO Unit := do
  IO.println "-- §3.1 SM7.D.1 operand encoding + effect algebra"
  assertBool "iallu encodes to op tag 0 with a zero operand"
    (ICacheInvalidation.iallu.toOpTag == 0 && ICacheInvalidation.iallu.toPaddr == 0)
  assertBool "ivau encodes to op tag 1 carrying its physical address"
    ((ICacheInvalidation.ivauPage paddrPage).toOpTag == 1 &&
     (ICacheInvalidation.ivauPage paddrPage).toPaddr == UInt64.ofNat paddrPage.toNat)
  assertBool "the two op tags are distinct (Rust match arms cannot overlap)"
    (ICacheInvalidation.iallu.toOpTag != (ICacheInvalidation.ivauPage paddrPage).toOpTag)
  assertBool "every op tag is in [0, 2) (the Rust decoder's range)"
    ([ICacheInvalidation.iallu, .ivauPage paddrPage].all fun op => op.toOpTag.toNat < 2)
  -- Effect algebra on a two-line cache.
  let ic := ((Board.cold default).fetch core0 lineOther).fetch core0 lineExec
  let after := fun op => (ic.icInvalidate [core0] op).linesOn core0
  assertBool "iallu empties the view"
    ((after .iallu).isEmpty)
  assertBool "ivau removes exactly the lines tagged with its address"
    (!((after (.ivauPage paddrPage)).contains lineExec))
  assertBool "ivau leaves other physical pages cached (selectivity)"
    ((after (.ivauPage paddrPage)).contains lineOther)
  assertBool "invalidation is idempotent"
    (((ic.icInvalidate [core0] (.ivauPage paddrPage)).icInvalidate [core0]
      (.ivauPage paddrPage)).linesOn core0 == after (.ivauPage paddrPage))
  assertBool "invalidation never adds lines"
    ((after (.ivauPage paddrPage)).all fun l => (ic.linesOn core0).contains l)

-- ----------------------------------------------------------------------------
-- §3.3  SM7.D.1 — the SMP hazard: IC IALLU is PE-local, IC IALLUIS is not
-- ----------------------------------------------------------------------------

private def runBroadcastReachChecks : IO Unit := do
  IO.println "-- §3.3 SM7.D.1 broadcast reach vs the PE-local hazard"
  -- Every core holds the same line — the state a real SMP kernel reaches when
  -- several PEs have executed the same page.
  let stAll := (Board.cold default).fetchAll lineExec
  assertBool "the scenario caches the line on all four cores"
    (allCores.all fun c => (stAll.linesOn c).contains lineExec)
  -- (a) PE-local `IC IALLU` on core0: only core0 is cleaned.
  let stLocal := stAll.icInvalidate [core0] .iallu
  assertBool "IC IALLU cleans the executing PE"
    ((stLocal.linesOn core0).isEmpty)
  assertBool "IC IALLU leaves EVERY other core stale (the SMP hazard)"
    ([core1, core2, core3].all fun c => (stLocal.linesOn c).contains lineExec)
  -- (b) domain broadcast: no core retains the line (SM7.D.1 headline).
  let stBcast := stAll.icInvalidate icBroadcastReach .iallu
  assertBool "IC IALLUIS reaches every core (icInvalidateBroadcast_reaches_all_cores)"
    (allCores.all fun c => (stBcast.linesOn c).isEmpty)
  -- (c) the targeted broadcast is selective across cores AND addresses.
  let stMixed := stAll.fetch core1 lineOther
  let stIvau := stMixed.icInvalidate icBroadcastReach (.ivauPage paddrPage)
  assertBool "IC IVAU drops the addressed line on every core"
    (allCores.all fun c => !((stIvau.linesOn c).contains lineExec))
  assertBool "IC IVAU keeps other physical pages cached (targeted, not a full flush)"
    ((stIvau.linesOn core1).contains lineOther)
  assertBool "the broadcast reach covers all four cores on BCM2712"
    (allCores.all fun c => icBroadcastReach.contains c)
  assertBool "the broadcast reach is duplicate-free"
    (icBroadcastReach.length == numCores)

-- ----------------------------------------------------------------------------
-- §3.4  SM7.D.2 — D-cache by VA at PoC is system-wide (no reach parameter)
-- ----------------------------------------------------------------------------

/-- A per-core D-cache view set in which core `dirtyOn` holds one dirty line. -/
private def dcViews (dirtyOn : CoreId) (addr : SeLe4n.PAddr) : DCacheViews :=
  (_root_.Vector.replicate numCores CacheState.empty).set dirtyOn.val
    (dcZeroByVA CacheState.empty addr) dirtyOn.isLt

private def runDCachePoCChecks : IO Unit := do
  IO.println "-- §3.4 SM7.D.2 D-cache by VA at PoC is system-wide"
  let views := dcViews core3 paddrPage
  assertBool "the scenario leaves a dirty line on core3 only"
    ((views.get core3).dcache paddrPage == .dirty &&
     [core0, core1, core2].all fun c => (views.get c).dcache paddrPage == .invalid)
  -- A DC CIVAC issued *anywhere* takes effect on every core's view: the model
  -- has no target-set parameter at all, which is the SM7.D.2 statement.
  let cleaned := dcMaintenanceAllCores views (.cleanInvalidateByVA paddrPage)
  assertBool "DC CIVAC at PoC leaves NO core holding the line"
    (allCores.all fun c => (cleaned.get c).dcache paddrPage == .invalid)
  assertBool "DC IVAC at PoC likewise reaches every core"
    (allCores.all fun c =>
      ((dcMaintenanceAllCores views (.invalidateByVA paddrPage)).get c).dcache paddrPage
        == .invalid)
  assertBool "DC CVAC downgrades the dirty line to clean on every core"
    (allCores.all fun c =>
      ((dcMaintenanceAllCores views (.cleanByVA paddrPage)).get c).dcache paddrPage
        != .dirty)
  assertBool "maintenance frames other addresses"
    ((cleaned.get core3).dcache paddrOther == .invalid)
  -- The asymmetry, computed: the I-cache local op frames remote cores while
  -- the D-cache op does not.
  let stAll := (Board.cold default).fetchAll lineExec
  assertBool "asymmetry: I-cache local op frames remote cores, D-cache op does not"
    (((stAll.icInvalidate [core0] .iallu).linesOn core1).contains lineExec &&
     (cleaned.get core0).dcache paddrPage == .invalid)

-- ----------------------------------------------------------------------------
-- §3.5  SM7.D.3 — the DMA scope boundary (tripwire)
-- ----------------------------------------------------------------------------

private def runDmaScopeChecks : IO Unit := do
  IO.println "-- §3.5 SM7.D.3 DMA scope boundary (tripwire)"
  assertBool "the modelled coherent agents are exactly the platform's PEs"
    (modeledCoherentAgents.length == numCores)
  assertBool "every core is a modelled coherent agent"
    (allCores.all fun c => modeledCoherentAgents.contains (.core c))
  assertBool "no modelled agent is a non-coherent bus master (no DMA in v1.0.0)"
    (modeledCoherentAgents.all fun a => match a with | .core _ => true)

-- ----------------------------------------------------------------------------
-- §3.6  SM7.D.4 — the invariant on a real page-table-backed state
-- ----------------------------------------------------------------------------

private def udVsp : SeLe4n.ObjId := ⟨700⟩
private def udCn : SeLe4n.ObjId := ⟨701⟩
private def udCaller : SeLe4n.ThreadId := ⟨702⟩

private def cacheState (slots : List (SeLe4n.Slot × Capability)) : SystemState :=
  (BootstrapBuilder.empty
    |>.withMappableRoot udVsp asid5
    |>.withObject udCn (.cnode
        (CNode.ofList 4 slots))
    |>.withObject udCaller.toObjId (.tcb
        { tid := udCaller, priority := ⟨40⟩, domain := ⟨0⟩,
          spaceCaps := .ofVector (SeLe4n.Model.TCB.spaceCellsOf udCn udVsp),
          ipcBuffer := SeLe4n.VAddr.ofNat 4096 })
    |>.withRunnable [udCaller]
    |>.build)

private def runInvariantChecks : IO Unit := do
  IO.println "-- §3.6 SM7.D.4 per-core coherency on a page-table-backed state"
  match vspaceMapPageWithFlush asid5 vaddrPage paddrPage permsExec (cacheState []) with
  | .error _ => assertBool "the scenario maps the executable page" false
  | .ok ((), stMapped) => do
    -- A fetch through the live executable mapping caches a *coherent* line.
    let stFetched := (Board.cold stMapped).fetch core0 lineExec
    assertBool "a fetch through a live executable mapping caches a line"
      ((stFetched.linesOn core0).contains lineExec)
    assertBool "the cached line is coherent (checker green)"
      (Board.coherent stFetched)
    assertBool "the fetch is local — other cores stay cold"
      ([core1, core2, core3].all fun c => (stFetched.linesOn c).isEmpty)
    -- Unmapping the page WITHOUT maintenance makes the line genuinely stale:
    -- the invariant must reject it.  This is the non-vacuity witness — the
    -- checker distinguishes a real hazard from a satisfied state.
    match vspaceUnmapPageWithFlush asid5 vaddrPage stFetched.st with
    | .error _ => assertBool "the scenario unmaps the page" false
    | .ok ((), unmapped) => do
      let stStale := { stFetched with st := unmapped }
      assertBool "a cached line whose mapping was removed FAILS the coherency check"
        (!(Board.coherent stStale))
      -- The maintenance restores it — on every core, not just the initiator.
      let stClean := stStale.icInvalidate icBroadcastReach (.ivauPage paddrPage)
      assertBool "the domain broadcast restores coherency"
        (Board.coherent stClean)
      -- A PE-LOCAL invalidate on a *different* core does NOT restore it —
      -- the precise reason the kernel must use the broadcast variant.
      assertBool "a PE-local invalidate on another core does NOT restore coherency"
        (!(Board.coherent (stStale.icInvalidate [core1] .iallu)))
    -- A line whose mapping loses execute permission is likewise inadmissible:
    -- an instruction fetch can only have happened through an executable one.
    let lineNonExec : ICacheLine :=
      { asid := asid5, vaddr := vaddrPage, paddr := paddrPage, perms := .readOnly }
    assertBool "a non-executable cached line is inadmissible (fetch authorisation)"
      (!((Board.cold stMapped).lineCoherent lineNonExec))

-- ----------------------------------------------------------------------------
-- §3.7  SM7.D.1 live wiring — the `.vspaceUnmap` production seam
-- ----------------------------------------------------------------------------

private def runLiveUnmapChecks : IO Unit := do
  IO.println "-- §3.7 SM7.D.1 live `.vspaceUnmap` instruction-cache seam"
  match vspaceMapPageWithFlush asid5 vaddrPage paddrPage permsExec (cacheState []) with
  | .error _ => assertBool "the scenario maps the executable page" false
  | .ok ((), stMapped) => do
    -- Every core has fetched the page (the SMP steady state).
    let stAll := (Board.cold stMapped).fetchAll lineExec
    assertBool "the pre-state caches the line on all four cores"
      (allCores.all fun c => (stAll.linesOn c).contains lineExec)
    assertBool "the pre-state is coherent (every line has its live mapping)"
      (Board.coherent stAll)
    -- The unmap owes a targeted `IC IVAU` at the page's physical address.
    assertBool "the seam recovers the executable page's physical address"
      (unmapExecutablePaddrSpec stAll.st asid5 vaddrPage == some paddrPage)
    assertBool "the recovered operand is the targeted IC IVAU"
      (unmapIcacheOperand stAll.st asid5 vaddrPage == some (.ivauPage paddrPage))
    -- Run the production seam from core0.
    match vspaceUnmapPageWithShootdownAndIcacheBroadcast core0 asid5 vaddrPage stAll.st with
    | .error _ => assertBool "the live unmap seam commits" false
    | .ok ((), post) => do
      -- Core 0 has also read the page, so its own commit owes its TLB the operand.
      let warm := stAll.fill core0 asid5 vaddrPage
      let stPost := { warm.committedBy core0 post with st := warm.st }.maintainedBy post
      assertBool "after the live unmap NO core retains the line (all four cleaned)"
        (allCores.all fun c => !((stPost.linesOn c).contains lineExec))
      assertBool "the post-state satisfies the 14th conjunct (icacheCoherent_perCore)"
        (Board.coherent stPost)
      assertBool "the post-state also satisfies the 13th conjunct (per-core TLB)"
        (Board.sound stPost)
      assertBool "the unmap still posts its cross-core TLB shootdown round"
        (!(lanesEmpty stPost.st))
    -- A NON-executable mapping owes nothing: the seam is provably inert.
    match vspaceMapPageWithFlush asid5 vaddrOther paddrOther .readOnly stMapped with
    | .error _ => assertBool "the scenario maps a read-only page" false
    | .ok ((), stRO) => do
      assertBool "a read-only mapping owes no instruction-cache maintenance"
        (unmapExecutablePaddrSpec stRO asid5 vaddrOther == none)
      -- Inertness, observed on the state: the read-only unmap leaves every
      -- core's instruction cache exactly as it found it (the `none` branch
      -- commits the base wrapper's result unchanged — `…_non_executable_inert`).
      let stROAll := (Board.cold stRO).fetchAll lineExec
      match vspaceUnmapPageWithShootdownAndIcacheBroadcast core0 asid5 vaddrOther
          stROAll.st with
      | .error _ => assertBool "the read-only unmap commits" false
      | .ok ((), roPost) =>
        let stROPost := stROAll.maintainedBy roPost
        assertBool "a non-executable unmap performs NO instruction-cache maintenance"
          (allCores.all fun c => (stROPost.linesOn c).contains lineExec)

-- ----------------------------------------------------------------------------
-- §3.8  WS-ZA ZA5.4 part 14 — the carve's scrub carries its own clean
-- ----------------------------------------------------------------------------

/-- An untyped, a CNode holding a `.retype` capability to it, and nothing else:
the carve scenario. -/
private def carveUt : SeLe4n.ObjId := ⟨886⟩
private def carveCn : SeLe4n.ObjId := ⟨887⟩

private def carveScenario : SystemState :=
  (SeLe4n.Testing.BootstrapBuilder.empty
    |>.withObject carveUt (.untyped
        { regionBase := SeLe4n.PAddr.ofNat 0x200000, regionSizeWord := 0x2000 })
    |>.withObject carveCn (.cnode (SeLe4n.Model.CNode.ofList 2 [
        (SeLe4n.Slot.ofNat 0, (Capability.of (.object carveUt) (AccessRightSet.ofList [.read, .write, .retype]))) ]))
    |>.build)

private def runLiveCarveChecks : IO Unit := do
  IO.println "-- §3.8 the carve's frame scrub carries its clean-to-PoU"
  let st := carveScenario
  let src : SeLe4n.Kernel.CSpaceAddr := { cnode := carveCn, slot := SeLe4n.Slot.ofNat 0 }
  let dst : SeLe4n.Kernel.CSpaceAddr := { cnode := carveCn, slot := SeLe4n.Slot.ofNat 1 }
  match SeLe4n.Kernel.untypedRetypeObject src ⟨888⟩ dst .frame st with
  | .error e => assertBool s!"the frame carve commits (got {repr e})" false
  | .ok ((), stPost) =>
    -- The carve zeroes the page and records one physical write, whose own
    -- maintenance cleans exactly that page to the PoU and drops every core's
    -- instruction lines.
    assertBool "a frame carve records exactly one physical write: the page's zeroing"
      (SeLe4n.Testing.pendingWrites stPost ==
        SeLe4n.Testing.pendingWrites st ++
          [Architecture.PhysicalWrite.zeroPage (SeLe4n.PAddr.ofNat 0x200000)])
    -- (That this operand discharges the page's clean-to-PoU is decided in §3.9a.)
    assertBool "the zeroing's maintenance is the page's clean-to-PoU operand"
      ((Architecture.PhysicalWrite.zeroPage (SeLe4n.PAddr.ofNat 0x200000)).icacheMaintenance ==
        some (.cleanRangeIallu (SeLe4n.PAddr.ofNat 0x200000) SeLe4n.pageBytes))
  -- A kernel object is not memory a thread can execute: its carve scrubs no
  -- page and records no maintenance.
  match SeLe4n.Kernel.untypedRetypeObject src ⟨889⟩ dst .endpoint st with
  | .error e => assertBool s!"the endpoint carve commits (got {repr e})" false
  | .ok ((), stPost) =>
    assertBool "an endpoint carve records no physical write and no instruction-cache work"
      (SeLe4n.Testing.pendingWrites stPost == SeLe4n.Testing.pendingWrites st &&
       owedOps stPost.pendingIcacheMaintenance == owedOps st.pendingIcacheMaintenance)

-- ----------------------------------------------------------------------------
-- §3.9  SM7.D — runtime seam + FFI encoding conformance
-- ----------------------------------------------------------------------------

private def runSeamConformanceChecks : IO Unit := do
  IO.println "-- §3.9 SM7.D runtime seam + FFI encoding conformance"
  -- (The dispatch-entry bracket's inertness for a commit that posted no
  -- round is the definitional `completeIcacheMaintenance_none`, anchored in
  -- §1; `BaseIO` actions are not comparable at runtime.)
  -- The FFI encoding the typed wrapper emits, pinned against the Rust
  -- `cache::decode_icache_invalidation` discriminants.
  assertBool "the FFI wrapper emits (0, 0) for the domain-wide invalidate"
    ((ICacheInvalidation.iallu).toOpTag == 0 && (ICacheInvalidation.iallu).toPaddr == 0)
  assertBool "the FFI wrapper emits (1, page base) for the targeted invalidate"
    ((ICacheInvalidation.ivauPage paddrPage).toOpTag == 1 &&
     (ICacheInvalidation.ivauPage paddrPage).toPaddr == 0x2000)

-- ----------------------------------------------------------------------------
-- §3.9a  The coverage order, decided at compile time.  `ICacheInvalidation.covers`
--        is proof vocabulary (the ledger's `IcacheOwed.record_covered` states
--        what it discharges in its terms) and no compiled kernel code reads it,
--        so the suite decides it on concrete operands here rather than
--        compiling it for a run.
-- ----------------------------------------------------------------------------

/-- `iallu` covers any page invalidate. -/
example : ICacheInvalidation.iallu.covers (.ivauPage paddrPage) = true := by decide
/-- `iallu` does not cover a unify: `IC IALLUIS` issues no `DC CVAU`. -/
example : ICacheInvalidation.iallu.covers (.unifyPage paddrPage) = false := by decide
/-- A unify covers the bare invalidate of its own page. -/
example : (ICacheInvalidation.unifyPage paddrPage).covers (.ivauPage paddrPage) = true := by
  decide
/-- Distinct pages are incomparable. -/
example : (ICacheInvalidation.ivauPage paddrPage).covers (.ivauPage paddrOther) = false ∧
    (ICacheInvalidation.ivauPage paddrOther).covers (.ivauPage paddrPage) = false := by decide
/-- A containing range covers a contained one, not the reverse. -/
example : (ICacheInvalidation.cleanRangeIallu (SeLe4n.PAddr.ofNat 0x1000) 4096).covers
      (.cleanRangeIallu (SeLe4n.PAddr.ofNat 0x1040) 64) = true ∧
    (ICacheInvalidation.cleanRangeIallu (SeLe4n.PAddr.ofNat 0x1040) 64).covers
      (.cleanRangeIallu (SeLe4n.PAddr.ofNat 0x1000) 4096) = false := by decide
/-- Disjoint ranges are incomparable. -/
example : (ICacheInvalidation.cleanRangeIallu (SeLe4n.PAddr.ofNat 0x1000) 4096).covers
      (.cleanRangeIallu (SeLe4n.PAddr.ofNat 0x9000) 64) = false ∧
    (ICacheInvalidation.cleanRangeIallu (SeLe4n.PAddr.ofNat 0x9000) 64).covers
      (.cleanRangeIallu (SeLe4n.PAddr.ofNat 0x1000) 4096) = false := by decide
/-- A range covers `iallu`, any page invalidate and the unify of a page it holds. -/
example : (ICacheInvalidation.cleanRangeIallu (SeLe4n.PAddr.ofNat 0x1000) 4096).covers .iallu
      = true ∧
    (ICacheInvalidation.cleanRangeIallu (SeLe4n.PAddr.ofNat 0x1000) 4096).covers
      (.ivauPage paddrPage) = true ∧
    (ICacheInvalidation.cleanRangeIallu (SeLe4n.PAddr.ofNat 0x1000) 4096).covers
      (.unifyPage (SeLe4n.PAddr.ofNat 0x1000)) = true := by decide
/-- A page-granular clean does not stand in for a range. -/
example : (ICacheInvalidation.unifyPage (SeLe4n.PAddr.ofNat 0x1000)).covers
      (.cleanRangeIallu (SeLe4n.PAddr.ofNat 0x1000) 4096) = false := by decide
/-- A page's zeroing discharges its clean-to-PoU obligation; `iallu` does not. -/
example : dischargesPoUClean (.cleanRangeIallu (SeLe4n.PAddr.ofNat 0x200000) SeLe4n.pageBytes)
      (SeLe4n.PAddr.ofNat 0x200000) SeLe4n.pageBytes = true ∧
    dischargesPoUClean .iallu (SeLe4n.PAddr.ofNat 0x200000) SeLe4n.pageBytes = false := by
  decide
/-- The boot operand discharges `.bootImageLoad` over the image extent; the
CONTROL, a bare `IC IALLUIS`, does not (it cleans nothing to the PoU). -/
example : dischargesPoUClean (bootImageIcacheOp (SeLe4n.PAddr.ofNat 0x80000) 0x20_0000)
      (SeLe4n.PAddr.ofNat 0x80000) 0x20_0000 = true ∧
    dischargesPoUClean .iallu (SeLe4n.PAddr.ofNat 0x80000) 0x20_0000 = false := by
  decide

-- ----------------------------------------------------------------------------
-- §3.10  SM7.D.1 — the emission ledger: the runtime gets the model's exact
--         operand, and nothing at all when nothing is owed.
-- ----------------------------------------------------------------------------

private def runLedgerChecks : IO Unit := do
  IO.println "-- §3.10 SM7.D.1 emission ledger (exact runtime operand)"
  -- Granularity contract: one page operand expands to 64 line invalidations.
  assertBool "the page/line constants agree (icacheLinesPerPage * line = page)"
    (icacheLinesPerPage * cacheLineBytes == pageBytes)
  assertBool "one page operand expands to 64 IC IVAU instructions"
    (icacheLinesPerPage == 64)
  -- Ledger lifecycle on a real state: two words, a code and a page.
  let st0 : SystemState := default
  assertBool "the boot state owes no maintenance"
    (owedOps st0.pendingIcacheMaintenance == [])
  let stRec := recordIcacheMaintenance st0 (.ivauPage paddrPage)
  assertBool "recording into an empty ledger owes exactly that page's invalidate"
    (owedOps stRec.pendingIcacheMaintenance == [ICacheInvalidation.ivauPage paddrPage])
  assertBool "re-recording the same page changes nothing"
    (owedOps (recordIcacheMaintenance stRec (.ivauPage paddrPage)).pendingIcacheMaintenance ==
      [ICacheInvalidation.ivauPage paddrPage])
  let stTwo := recordIcacheMaintenance stRec (.ivauPage paddrOther)
  assertBool "a second page turns the ledger into the domain-wide invalidate (both pages covered)"
    (owedOps stTwo.pendingIcacheMaintenance == [ICacheInvalidation.iallu])
  assertBool "the domain-wide invalidate absorbs any later page"
    (owedOps (recordIcacheMaintenance stTwo (.ivauPage paddrPage)).pendingIcacheMaintenance ==
      [ICacheInvalidation.iallu])
  assertBool "recording the domain-wide invalidate owes it"
    (owedOps (recordIcacheMaintenance st0 .iallu).pendingIcacheMaintenance ==
      [ICacheInvalidation.iallu])
  assertBool "the drain empties the ledger"
    (owedOps (clearIcacheMaintenance stTwo).pendingIcacheMaintenance == [])
  -- The live seams: the ledger carries the model's operand to the runtime.
  match vspaceMapPageWithFlush asid5 vaddrPage paddrPage permsExec (cacheState []) with
  | .error _ => assertBool "the scenario maps the executable page" false
  | .ok ((), stMapped) => do
    match vspaceUnmapPageWithShootdownAndIcacheBroadcast core0 asid5 vaddrPage
        stMapped with
    | .error _ => assertBool "the executable unmap commits" false
    | .ok ((), stPost) =>
      assertBool "an EXECUTABLE unmap records the TARGETED page operand (not a full flush)"
        (owedOps stPost.pendingIcacheMaintenance == [ICacheInvalidation.ivauPage paddrPage])
    -- The non-executable unmap: the whole point of the ledger — the runtime
    -- learns there is nothing to do, where the shootdown-diff key would have
    -- fired a domain-wide invalidate.
    match vspaceMapPageWithFlush asid5 vaddrOther paddrOther .readOnly stMapped with
    | .error _ => assertBool "the scenario maps a read-only page" false
    | .ok ((), stRO) => do
      match vspaceUnmapPageWithShootdownAndIcacheBroadcast core0 asid5 vaddrOther
          stRO with
      | .error _ => assertBool "the read-only unmap commits" false
      | .ok ((), stROPost) => do
        assertBool "a NON-executable unmap records NOTHING (no spurious full flush)"
          (owedOps stROPost.pendingIcacheMaintenance == [])
        assertBool "the non-executable unmap still posts its TLB shootdown round"
          (!(lanesEmpty stROPost))

-- ----------------------------------------------------------------------------
-- §3.11  SM7.D.2 — the data-side dual: the clean-to-PoU obligation tripwire.
-- ----------------------------------------------------------------------------

private def runCodeWriteObligationChecks : IO Unit := do
  IO.println "-- §3.11 SM7.D.2 kernel code-write clean-to-PoU obligation"
  assertBool "both kernel code-write sites are enumerated"
    (kernelCodeWriteSites.length == 2)
  assertBool "every constructor is listed (the tripwire)"
    ([KernelCodeWriteSite.bootImageLoad, .carveScrub].all fun st =>
      kernelCodeWriteSites.contains st)
  assertBool "the canonical D→I sequence covers the barriers the obligation names"
    (armv8DCacheToICacheSequence.covers CacheBarrierKind.dsb_ish &&
     armv8DCacheToICacheSequence.covers CacheBarrierKind.isb)
  -- The emission partition: every site emits (BP4.5; the carve since v0.36.32).
  assertBool "the boot-image site's clean-to-PoU is EMITTED by the boot seam (BP4.5)"
    (kernelCodeWriteEmitted .bootImageLoad)
  assertBool "the carve site's clean-to-PoU is EMITTED on its zeroing (v0.36.32)"
    (kernelCodeWriteEmitted .carveScrub)
  assertBool "no site still owes an emission"
    (kernelCodeWriteSites.all kernelCodeWriteEmitted)
  -- The boot's operand discharges the obligation over the extent it names, and
  -- a bare `.iallu` over the same extent does not — the CONTROL that makes the
  -- first assertion about the clean rather than about the invalidate.
  let imageBase := SeLe4n.PAddr.ofNat 0x80000
  let imageSize := 0x20_0000
  -- (That the boot operand discharges `.bootImageLoad` over the extent, and a
  -- bare `IC IALLUIS` does not, is decided in §3.9a.)
  assertBool "the boot operand crosses the FFI as op tag 3 with the extent"
    ((bootImageIcacheOp imageBase imageSize).toOpTag == 3 &&
     (bootImageIcacheOp imageBase imageSize).toSize == UInt64.ofNat imageSize)

-- ----------------------------------------------------------------------------
-- §3.12  WS-SX SX77.1 — seL4's cache maintenance on the VSpace root
--         (`Clean_Data`, `Invalidate_Data`, `CleanInvalidate_Data`,
--         `Unify_Instruction`) and on a frame, and `GetAddress`.
-- ----------------------------------------------------------------------------

/-- The page's first word, as the range's start. -/
private def flushStart : UInt64 := vaddrPage.toNat.toUInt64

private def flushDecoded (sid : OperationId) (start stop : UInt64) : SyscallDecodeResult :=
  { capAddr := SeLe4n.CPtr.ofNat 0,
    msgInfo := { length := 2, extraCaps := 0, label := 0 },
    operation := sid,
    msgRegs := #[⟨start⟩, ⟨stop⟩] }

/-- The compiled address-space flush, as the dispatch runs it
(`vspaceFlush_of_admitted`, `vspaceFlush_of_refused`). -/
private def vspaceFlushRun (op : CacheFlushOp) (r : SeLe4n.ObjId) (s e : UInt64)
    (st : SystemState) : Except KernelError (Unit × SystemState) :=
  if vspaceFlushAdmittedAt op r s e st then .ok ((), vspaceFlushPerformAt op r s e st)
  else .error (vspaceFlushRefusalAt op r s e st)

/-- The compiled frame flush (`pageFlush_of_admitted`, `pageFlush_of_refused`). -/
private def pageFlushRun (op : CacheFlushOp) (f : SeLe4n.ObjId) (m : Capability)
    (s e : UInt64) (st : SystemState) : Except KernelError (Unit × SystemState) :=
  if pageFlushAdmittedAt op f m s e st then .ok ((), pageFlushPerformAt op f s e st)
  else .error (pageFlushRefusalAt op f m s e st)

/-- The compiled GetAddress (`pageGetAddressOnCore_of_admitted`, `_of_refused`). -/
private def getAddressRun (f : SeLe4n.ObjId) (c : CoreId) (st : SystemState) :
    Except KernelError SystemState :=
  if pageGetAddressAdmitted st f c then .ok (pageGetAddressPerform st f c)
  else .error (pageGetAddressRefusal st c)

/-- WS-SX SX77.2: an untyped beside `cacheState`'s objects. -/
private def udUt : SeLe4n.ObjId := ⟨703⟩

/-- The object-read fixture: `cacheState`'s caller and CNode (slot 2 holding a
capability), and a device untyped of 12 KiB at `0x400000`. -/
private def queryState : SystemState :=
  (BootstrapBuilder.empty
    |>.withMappableRoot udVsp asid5
    |>.withObject udUt (.untyped
        { regionBase := SeLe4n.PAddr.ofNat 0x400000, regionSizeWord := 0x3000, isDevice := true })
    |>.withObject udCn (.cnode (CNode.ofList 4
        [(SeLe4n.Slot.ofNat 2, Capability.of (.object udVsp) (AccessRightSet.ofList [.read]))]))
    |>.withObject udCaller.toObjId (.tcb
        { tid := udCaller, priority := ⟨40⟩, domain := ⟨0⟩,
          spaceCaps := .ofVector (SeLe4n.Model.TCB.spaceCellsOf udCn udVsp),
          ipcBuffer := SeLe4n.VAddr.ofNat 4096 })
    |>.withRunnable [udCaller]
    |>.build)

/-- A labelling the checked entry accepts, every fixture thread public and
every fixture object public but `secret`, which is kernel-trusted. -/
private def queryLabels (secret : Option SeLe4n.ObjId) : LabelingContext :=
  let base := SeLe4n.Kernel.uniformFixtureLabelingContext
    SecurityLabel.kernelTrusted SecurityLabel.publicLabel (by decide)
  { base with
    threadLabels := base.threadLabels.overlay SeLe4n.Testing.harnessLabelTableSize
      SeLe4n.Testing.harnessLabelTableSize_lt fun _ => SecurityLabel.publicLabel
    objectLabels := base.objectLabels.overlay SeLe4n.Testing.harnessLabelTableSize
      SeLe4n.Testing.harnessLabelTableSize_lt fun n =>
        if secret.map (·.toNat) == some n then SecurityLabel.kernelTrusted
        else SecurityLabel.publicLabel }

/-- An object read by `udCaller` on the boot core through the compiled
invocation arm, on capability `cap` with message words `ws`. -/
private def queryOp (ctx : LabelingContext) (op : OperationId) (cap : Capability)
    (ws : List Nat) : SystemState × Except (KernelError × SystemState) (Unit × SystemState) :=
  SeLe4n.Testing.invokeWithCapAsCurrentRefusing ctx
    { capAddr := SeLe4n.CPtr.ofNat 0,
      msgInfo := { length := ws.length, extraCaps := 0, label := 0 },
      operation := op, msgRegs := (ws.map SeLe4n.RegValue.ofNat).toArray }
    udCaller bootCoreId cap queryState

/-- The caller's `x0`-`x5` after a successful read. -/
private def queryReply (r : SystemState × Except (KernelError × SystemState) (Unit × SystemState)) :
    Option (List UInt64) :=
  match r.2 with
  | .ok ((), st) => (st.getTcb? udCaller).map fun t =>
      let rf := t.registerContext
      [rf.x0, rf.x1, rf.x2, rf.x3, rf.x4, rf.x5]
  | .error _ => none

/-- The refusal of a read, and that it changed nothing of the caller's. -/
private def queryRefused (r : SystemState × Except (KernelError × SystemState) (Unit × SystemState)) :
    Option KernelError :=
  match r.2 with
  | .error (e, st) =>
      if (st.getTcb? udCaller).map (·.registerContext) ==
          (r.1.getTcb? udCaller).map (·.registerContext) then some e else none
  | .ok _ => none

private def runObjectQueryChecks : IO Unit := do
  IO.println "-- §3.13 SX77.2 the untyped's description and the slot query"
  let utCap : Capability :=
    { Capability.of (.object udUt) (AccessRightSet.ofList []) with freeIndexWord := 0x1000 }
  let cnRead : Capability := Capability.of (.object udCn) (AccessRightSet.ofList [.read])
  let pub := queryLabels none
  assertBool "Describe answers the start, the size in bytes, the device flag and the free index"
    (queryReply (queryOp pub .untypedDescribe utCap []) ==
      some [0, Lifecycle.ObjectQueries.describeInfoWord, 0x400000, 0x3000, 1, 0x1000])
  assertBool "Describe of an object that is no untyped is InvalidCapability 0"
    (queryRefused (queryOp pub .untypedDescribe
        (Capability.of (.object udCn) (AccessRightSet.ofList [])) []) ==
      some (.invalidCapability 0))
  assertBool "Describe of an untyped whose label does not flow to the caller's is flowDenied"
    (queryRefused (queryOp (queryLabels (some udUt)) .untypedDescribe utCap []) ==
      some .flowDenied)
  assertBool "SlotOccupied answers 1 for a slot that holds a capability"
    ((queryReply (queryOp pub .cnodeSlotOccupied cnRead [2])).map (·.take 3) ==
      some [0, consumedInfoWord, 1])
  assertBool "SlotOccupied answers 0 for an empty slot, and for a slot past the CNode's end"
    ((queryReply (queryOp pub .cnodeSlotOccupied cnRead [3])).map (·.take 3) ==
        some [0, consumedInfoWord, 0] &&
      (queryReply (queryOp pub .cnodeSlotOccupied cnRead [999])).map (·.take 3) ==
        some [0, consumedInfoWord, 0])
  assertBool "SlotOccupied of a CNode whose label does not flow to the caller's is flowDenied"
    (queryRefused (queryOp (queryLabels (some udCn)) .cnodeSlotOccupied cnRead [2]) ==
      some .flowDenied)
  -- A message too short for the slot word is refused by the entry's length
  -- check, before this arm and so before the label rule
  -- (`dispatchWithCapChecked_eq_truncated`); this harness drives the arm
  -- alone, so the QEMU exerciser's `cnode-slot-occupied-short` trip, which runs
  -- the whole entry, is that case's test.

private def runUnifyInstructionChecks : IO Unit := do
  IO.println "-- §3.12 SX77.1 seL4's cache maintenance and GetAddress"
  assertBool "the unify keeps discriminant 29, at seL4's label 42"
    (OperationId.vspaceUnifyInstruction.toNat == 29 &&
      OperationId.ofNat? 29 == some .vspaceUnifyInstruction &&
      OperationId.vspaceUnifyInstruction.label? == some 42)
  assertBool "no cache operation and no GetAddress asks a capability right, as in seL4"
    ([OperationId.vspaceUnifyInstruction, .vspaceCleanData, .vspaceInvalidateData,
      .vspaceCleanInvalidateData, .pageCleanData, .pageInvalidateData,
      .pageCleanInvalidateData, .pageUnifyInstruction, .pageGetAddress].all
      fun sid => operationRequiredRight sid == none)
  assertBool "the unify operand encodes to op tag 2 carrying the page base"
    ((ICacheInvalidation.unifyPage paddrPage).toOpTag == 2 &&
     (ICacheInvalidation.unifyPage paddrPage).toPaddr == 0x2000)
  let st0 := cacheState []
  -- seL4's refusals, in its order.
  assertBool "an empty range is InvalidArgument 1"
    (match vspaceFlushRun .clean udVsp flushStart flushStart st0 with
      | .error (.invalidArgument 1) => true | _ => false)
  assertBool "a range past the user window is IllegalOperation"
    (match vspaceFlushRun .clean udVsp 0 (cacheFlushUserTop + 1) st0 with
      | .error .illegalState => true | _ => false)
  assertBool "an object that is no VSpace root is InvalidCapability 0"
    (match vspaceFlushRun .clean udCn flushStart (flushStart + 64) st0 with
      | .error (.invalidCapability 0) => true | _ => false)
  -- seL4: "there can't be any stale cached data" for an unmapped page.
  assertBool "an unmapped page succeeds with nothing done"
    (match vspaceFlushRun .cleanInvalidate udVsp flushStart (flushStart + 64) st0 with
      | .ok ((), st') => SeLe4n.Testing.pendingWrites st' == SeLe4n.Testing.pendingWrites st0
      | _ => false)
  -- The success paths, on a writable, cacheable, non-executable page: the
  -- writer publishing code holds the data mapping.
  match vspaceMapPageWithFlush asid5 vaddrPage paddrPage
      { read := true, write := true, execute := false, user := true,
        cacheable := true } st0 with
  | .error _ => assertBool "the scenario maps a writable (non-executable) page" false
  | .ok ((), stMapped) => do
    assertBool "a range crossing the page's end is RangeError to its last byte"
      (match vspaceFlushRun .clean udVsp (flushStart + 0xFC0) (flushStart + 0x1040) stMapped with
        | .error (.rangeError s e) => s == flushStart + 0xFC0 && e == flushStart + 0xFFF
        | _ => false)
    assertBool "a clean records the range's clean, at the page plus the offset"
      (match vspaceFlushRun .clean udVsp (flushStart + 0x40) (flushStart + 0x80) stMapped with
        | .ok ((), st') => SeLe4n.Testing.pendingWrites st' ==
            SeLe4n.Testing.pendingWrites stMapped ++
              [.cleanDataRange (SeLe4n.PAddr.ofNat 0x2040) 0x40]
        | _ => false)
    assertBool "an invalidate records a clean and invalidate (no store is lost)"
      (match vspaceFlushRun .invalidate udVsp flushStart (flushStart + 0x40) stMapped with
        | .ok ((), st') => SeLe4n.Testing.pendingWrites st' ==
            SeLe4n.Testing.pendingWrites stMapped ++
              [.cleanInvalidateDataRange (SeLe4n.PAddr.ofNat 0x2000) 0x40]
        | _ => false)
    -- Every core holds a stale line from a previous incarnation of the frame.
    let staleLine : ICacheLine :=
      { asid := asid5, vaddr := vaddrPage, paddr := paddrPage, perms := permsExec }
    let stAll := (Board.cold stMapped).fetchAll staleLine
    assertBool "the pre-state holds a stale line on all four cores"
      (allCores.all fun c => (stAll.linesOn c).contains staleLine)
    match vspaceFlushRun .unify udVsp flushStart (flushStart + 0x40) stAll.st with
    | .error _ => assertBool "unify commits on a writable mapping" false
    | .ok ((), post) => do
      let stPost := (stAll.fill core1 asid5 vaddrPage).maintainedBy post
      assertBool "after unify NO core retains a line for the page"
        (allCores.all fun c => !((stPost.linesOn c).contains staleLine))
      assertBool "unify records the page's unify on the physical-write ledger"
        (SeLe4n.Testing.pendingWrites post ==
          SeLe4n.Testing.pendingWrites stAll.st ++ [.unifyPage paddrPage])
      assertBool "and leaves the instruction-cache ledger as it was"
        (owedOps post.pendingIcacheMaintenance == owedOps stAll.st.pendingIcacheMaintenance)
      assertBool "unify modifies no page table (pure cache operation)"
        (post.objectIds == stAll.st.objectIds &&
         stPost.st.tlbShootdown.lanes == stAll.st.tlbShootdown.lanes)
      assertBool "the post-state satisfies the 14th conjunct"
        (Board.coherent stPost)
      assertBool "the post-state satisfies the 13th conjunct"
        (Board.sound stPost)
  match vspaceMapPageWithFlush asid5 vaddrPage paddrPage
      { read := true, write := false, execute := false, user := true,
        cacheable := true } st0 with
  | .error _ => assertBool "the scenario maps a read-only page" false
  | .ok ((), stRO) => do
    assertBool "Invalidate_Data on a mapping without write is IllegalOperation"
      (match vspaceFlushRun .invalidate udVsp flushStart (flushStart + 0x40) stRO with
        | .error .illegalState => true | _ => false)
    assertBool "a clean of the same mapping commits"
      (match vspaceFlushRun .clean udVsp flushStart (flushStart + 0x40) stRO with
        | .ok _ => true | _ => false)
  -- The frame's form: a capability that records no mapping is refused first.
  assertBool "a frame flush through an unmapped capability is IllegalOperation"
    (match pageFlushRun .clean udVsp (Capability.of (.object udVsp) (AccessRightSet.ofList [.read]))
        0 64 st0 with
      | .error .illegalState => true | _ => false)
  assertBool "GetAddress on a core with no current thread has no caller (IllegalState)"
    (match getAddressRun udCn bootCoreId st0 with
      | .error .illegalState => true | _ => false)
  assertBool "GetAddress of an object that is no frame is InvalidCapability 0"
    (match getAddressRun udCn bootCoreId
        (SeLe4n.Testing.withCurrentOnCore st0 bootCoreId udCaller) with
      | .error (.invalidCapability 0) => true | _ => false)
  -- The live dispatch: any capability to the root will do; none is refused.
  let vspCap : Capability :=
    (Capability.of (.object udVsp) (AccessRightSet.ofList [.read]))
  match vspaceMapPageWithFlush asid5 vaddrPage paddrPage
      { read := true, write := true, execute := false, user := true,
        cacheable := true } (cacheState [(SeLe4n.Slot.ofNat 0, vspCap)]) with
  | .error _ => assertBool "the live scenario maps the page" false
  | .ok ((), stLive) =>
    for sid in [OperationId.vspaceUnifyInstruction, .vspaceCleanData, .vspaceInvalidateData,
        .vspaceCleanInvalidateData] do
      assertBool s!"the live {repr sid} dispatch succeeds with a read-only capability"
        (match dispatchSyscallAsCurrent (flushDecoded sid flushStart (flushStart + 0x40))
            udCaller bootCoreId stLive with
          | .ok _ => true | .error _ => false)
  match vspaceMapPageWithFlush asid5 vaddrPage paddrPage
      { read := true, write := true, execute := false, user := true,
        cacheable := true } (cacheState []) with
  | .error _ => assertBool "the no-cap scenario maps the page" false
  | .ok ((), stNoCap) =>
    assertBool "no capability at the slot is refused (invalidCapability)"
      (match dispatchSyscallAsCurrent
          (flushDecoded .vspaceCleanData flushStart (flushStart + 0x40))
          udCaller bootCoreId stNoCap with
        | .error (.invalidCapability _) => true | _ => false)

-- ----------------------------------------------------------------------------
-- §3.13  SM7.D — the re-type's clean to the Point of Unification.
--
--   A re-type scrubs the target's backing memory.  Those zeroing stores land in
--   the data cache; instruction fetches read at the Point of Unification, so
--   `IC IALLUIS` on its own would drop the cached instruction lines and then let
--   the very next fetch re-fill from the *pre-scrub* PoU content — the previous
--   owner's code, reachable through any later executable mapping of the frame,
--   in any address space.  The operand must therefore clean the scrubbed extent
--   first.  This group pins that it does, for every allocation size, and pins
--   the exclusion (`iallu` does NOT discharge the clean) that makes the
--   distinction load-bearing rather than decorative.
-- ----------------------------------------------------------------------------

-- ----------------------------------------------------------------------------
-- §3.14  PR #845 review (P2) — page alignment enforced at the mapping boundary.
--
--   The SM7.D operands name a *page*, and both HAL loops round their operand
--   down to the containing page (`base & !(PAGE_SIZE - 1)`).  A mapping that
--   carried an unaligned physical address would therefore make the model
--   record maintenance against an address the machine never acts on.  The
--   four checked wrappers rejected such a mapping, but `VSpaceRoot.mapPage`
--   and the builder inserted straight into the mapping table and so bypassed
--   them.  This group pins that the guard is now structural — at the
--   constructor itself, where nothing can get around it.
-- ----------------------------------------------------------------------------

private def runMappingAlignmentChecks : IO Unit := do
  IO.println "-- §3.14 PR #845 (P2) page alignment at the mapping boundary"
  let emptyRoot : VSpaceRoot := { asid := asid5 }
  let alignedPa := SeLe4n.PAddr.ofNat 0x2000
  let unalignedPa := SeLe4n.PAddr.ofNat 0x2001
  -- The structural guard: the constructor itself refuses the unaligned PA.
  assertBool "the constructor accepts a page-aligned physical address"
    (emptyRoot.mapPage vaddrPage alignedPa permsExec |>.isSome)
  assertBool "the constructor REFUSES an unaligned physical address"
    (emptyRoot.mapPage vaddrPage unalignedPa permsExec |>.isNone)
  -- Every offset inside a page is refused, not just the odd byte.
  assertBool "every non-zero offset within a page is refused"
    ([1, 63, 64, 0x800, 0xFFF].all fun off =>
      (emptyRoot.mapPage vaddrPage (SeLe4n.PAddr.ofNat (0x2000 + off)) permsExec).isNone)
  -- The transition surfaces the honest error code rather than the
  -- `targetSlotOccupied` the constructor's `none` would otherwise produce.
  match vspaceMapPage asid5 vaddrPage unalignedPa permsExec (cacheState []) with
  | .error e =>
      assertBool "the transition reports `alignmentError`, not `targetSlotOccupied`"
        (e == SeLe4n.Model.KernelError.alignmentError)
  | .ok _ => assertBool "an unaligned map must not succeed" false
  -- ... and the aligned map still goes through, so the guard is not vacuous.
  match vspaceMapPage asid5 vaddrPage alignedPa permsExec (cacheState []) with
  | .error _ => assertBool "the aligned map still succeeds (guard not vacuous)" false
  | .ok ((), stOk) =>
      assertBool "the aligned map installs the translation"
        (vspaceHasTranslation stOk asid5 vaddrPage)
  -- The consequence that motivated the guard: any mapping the model holds now
  -- yields a maintenance operand whose address the HAL will not round away.
  match vspaceMapPageWithFlush asid5 vaddrPage alignedPa permsExec (cacheState []) with
  | .error _ => assertBool "the scenario maps the page" false
  | .ok ((), stMapped) =>
      assertBool "the resulting operand names a page-aligned address"
        ((Architecture.ICacheInvalidation.unifyPage alignedPa).toPaddr % 4096 == 0 &&
         unmapIcacheOperand stMapped asid5 vaddrPage == some (.ivauPage alignedPa))

private def runScrubCleanToPoUChecks : IO Unit := do
  IO.println "-- §3.13 SM7.D the scrub's clean-to-PoU (zeroed-page coverage)"
  -- The carve's zeroing names its page, and its operand cleans exactly that
  -- page before the domain-wide invalidate (WS-ZA ZA5.4 part 14: the in-place
  -- retype's per-object extent is retired with it).
  let base := SeLe4n.PAddr.ofNat 0x200000
  match (Architecture.PhysicalWrite.zeroPage base).icacheMaintenance with
  | none => assertBool "a page's zeroing owes its clean-to-PoU" false
  | some op => do
    assertBool "discharging the obligation forces a domain-wide invalidate"
      (op.isDomainWide)
    let wide := ICacheInvalidation.cleanRangeIallu (SeLe4n.PAddr.ofNat 0x1000) 4096
    -- FFI encoding: tag 3 carries BOTH words.  Dropping `size` would silently
    -- turn the clean into a zero-length no-op.
    assertBool "the range operand encodes to (3, base, size)"
      (wide.toOpTag == 3 && wide.toPaddr == 0x1000 && wide.toSize == 4096)
    assertBool "every non-range operand encodes a zero length"
      ([ICacheInvalidation.iallu, .ivauPage paddrPage, .unifyPage paddrPage].all
        fun op => op.toSize == 0)

-- ----------------------------------------------------------------------------
-- §3.15  Cross-cluster mock — the instruction-cache half of the portability
--         seam.  `IC IALLUIS` / `IC IVAU` broadcast within the *Inner
--         Shareable* domain only, so on a multi-cluster SoC the reach stops at
--         the cluster boundary and the out-of-domain cores need the SGI-based
--         protocol (the SM7.B shootdown shape) — exactly the narrowing the
--         module docs call for.  `icBroadcastReach` is already a parameter, so
--         a narrowed mock reach is the executable statement of the hazard:
--         with it, `icInvalidateBroadcast_reaches_all_cores`'s coverage
--         hypothesis fails and the remote cluster keeps its lines.
-- ----------------------------------------------------------------------------

/-- Mock cluster A of the two-cluster topology — the issuing PE's cluster, the
only one a single Inner Shareable broadcast reaches on such a SoC. -/
private def mockClusterA : List CoreId := [core0, core1]

/-- Mock cluster B — the cores an Inner Shareable broadcast would miss. -/
private def mockClusterB : List CoreId := [core2, core3]

private def runCrossClusterReachChecks : IO Unit := do
  IO.println "-- §3.15 cross-cluster mock: the I-cache broadcast reach seam"
  -- The mock is a MOCK: on BCM2712 the reach is genuinely every PE.
  assertBool "on this platform the broadcast reach is the whole topology"
    (allCores.all fun c => icBroadcastReach.contains c)
  assertBool "the mock clusters partition the platform's PEs"
    (mockClusterA.length + mockClusterB.length == numCores &&
      allCores.all fun c => mockClusterA.contains c != mockClusterB.contains c)
  -- Every core has fetched the same executable page.
  let stAll := (Board.cold default).fetchAll lineExec
  -- (a) THE HAZARD: a broadcast whose reach stops at the cluster boundary.
  let stNarrow := stAll.icInvalidate mockClusterA .iallu
  assertBool "a cluster-narrowed broadcast cleans the issuing PE's cluster"
    (mockClusterA.all fun c => (stNarrow.linesOn c).isEmpty)
  assertBool "a cluster-narrowed broadcast leaves the REMOTE cluster stale"
    (mockClusterB.all fun c => (stNarrow.linesOn c).contains lineExec)
  -- (b) the targeted (by-VA) operand narrows identically — the hazard is the
  -- reach, not the operand kind.
  let stNarrowIvau := stAll.icInvalidate mockClusterA (.ivauPage paddrPage)
  assertBool "the by-VA operand is bounded by the same reach"
    (mockClusterA.all (fun c => !((stNarrowIvau.linesOn c).contains lineExec)) &&
      mockClusterB.all (fun c => (stNarrowIvau.linesOn c).contains lineExec))
  -- (c) the code-publication operand too: a writer on cluster A cannot publish
  -- instructions to cluster B without the out-of-domain protocol.
  let stNarrowUnify := stAll.icInvalidate mockClusterA (.unifyPage paddrPage)
  assertBool "the clean-then-invalidate operand is bounded by the same reach"
    (mockClusterB.all fun c => (stNarrowUnify.linesOn c).contains lineExec)
  -- (d) the closure: composing the per-cluster broadcasts (what an SGI-based
  -- out-of-domain protocol would realise) reaches every PE again — the same
  -- shape SM7.B's explicit-ack round gives the TLB.
  let stBoth := stNarrow.icInvalidate mockClusterB .iallu
  assertBool "per-cluster broadcasts composed reach every PE of both clusters"
    (allCores.all fun c => (stBoth.linesOn c).isEmpty)
  assertBool "the composed result equals the single full-reach broadcast"
    (allCores.all fun c =>
      (stBoth.linesOn c) ==
        ((stAll.icInvalidate icBroadcastReach .iallu).linesOn c))
  assertBool "the composed cross-cluster maintenance keeps the 14th conjunct green"
    (Board.coherent stBoth)

def runSmpCacheMaintenanceChecks : IO Unit := do
  IO.println "===================================================="
  IO.println "WS-SM SM7.D — cache maintenance broadcast suite"
  IO.println "===================================================="
  runOperandChecks
  runBroadcastReachChecks
  runDCachePoCChecks
  runDmaScopeChecks
  runInvariantChecks
  runLiveUnmapChecks
  runLiveCarveChecks
  runSeamConformanceChecks
  runLedgerChecks
  runCodeWriteObligationChecks
  runUnifyInstructionChecks
  runObjectQueryChecks
  runScrubCleanToPoUChecks
  runMappingAlignmentChecks
  runCrossClusterReachChecks
  IO.println "===================================================="
  IO.println "All SM7.D cache maintenance broadcast checks PASS."

end SeLe4n.Testing.SmpCacheMaintenance

def main : IO Unit :=
  SeLe4n.Testing.SmpCacheMaintenance.runSmpCacheMaintenanceChecks
