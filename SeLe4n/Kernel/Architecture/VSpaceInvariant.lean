-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.VSpace
import SeLe4n.Kernel.Architecture.LeafEntryRead

/-!
# VSpace Invariant Bundle (WS-B1 / F-08 / TPI-D05)

TPI-001 — CLOSED (X1-K). This module defines the VSpace invariant components
(ASID-root uniqueness, non-overlap) and the composed bundle entrypoint. It
contains both error-case and success-path preservation theorems, as well as
four round-trip functional-correctness theorems that close TPI-001:

  - `vspaceLookup_after_map` (X1-H #1)
  - `vspaceLookup_map_other` (X1-H #2)
  - `vspaceLookup_after_unmap` (X1-I #3)
  - `vspaceLookup_unmap_other` (X1-I #4)

These theorems establish VSpace determinism through genuine semantic contracts
(not `rfl` tautologies), proving that map/unmap operations produce predictable,
unique effects on the address translation surface.

## Proof scope qualification (F-16)

**Substantive preservation theorems** (high assurance — prove invariant preservation
over *changed* state after a *successful* operation):
- `vspaceMapPage_success_preserves_vspaceInvariantBundle`
- `vspaceUnmapPage_success_preserves_vspaceInvariantBundle`

**Round-trip / functional-correctness theorems** (high assurance — prove semantic
contracts between VSpace operations, closing TPI-001 from WS-C):
- `vspaceLookup_after_map`
- `vspaceLookup_map_other`
- `vspaceLookup_after_unmap`
- `vspaceLookup_unmap_other`

**Error-case preservation theorems** (trivially true — the error path returns
unchanged state, so any pre-state invariant holds trivially in the post-state):
- `vspaceMapPage_error_asidNotBound_preserves_vspaceInvariantBundle`
- `vspaceUnmapPage_error_translationFault_preserves_vspaceInvariantBundle`

Error-case theorems are retained for proof-surface completeness and compositional
coverage, but they do not constitute meaningful security evidence.
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model

/-- Every modeled VSpace root preserves deterministic non-overlap for virtual mappings. -/
def vspaceRootNonOverlap (st : SystemState) : Prop :=
  ∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot),
    st.objects[oid]? = some (KernelObject.vspaceRoot root) →
    VSpaceRoot.noVirtualOverlap root

/-- WS-G3/F-P06: ASID binding consistency — bidirectional agreement between
    the ASID bindings (`SystemState.asidLookup`, read through the pool table in
    two levels, WS-SX SX53.2 part 4) and VSpaceRoot objects in the object store.

    **Soundness**: every bound ASID names a valid VSpaceRoot with matching ASID.
    **No completeness** (WS-SX SX53.2 part 7, D76): an assigned root's ASID need
    not bind it.  seL4's `deleteASIDPool` unbinds every root its pool bound and
    writes nothing to the roots, so each keeps its ASID; once the pool's slot is
    made again and the ASID assigned to another root, it binds that one.  Every
    path that acts through a root's ASID checks that it binds the root first
    (`rootAsidLive`, `releasedAsid`, seL4's `findVSpaceForASID`), and a root its
    ASID does not bind is unreachable (`staleRootUnreachable`).
    **No invalid binding** (WS-SX SX53.2 part 3): `ASID.invalid` is bound to
    nothing — structurally, since the lookup refuses it
    (`SystemState.asidLookup_invalid`).  A root whose ASID is `0` is unassigned
    (seL4's `asidInvalid`), and the kernel's own address space is
    `globalVSpaceRoot` (seL4's `armKSGlobalUserVSpace`), which no ASID names.
    **Unnamed roots untouched** (WS-SX SX53.2 part 3): a root no ASID names
    carries no mapping epoch and installs no table.  Every mapping a capability
    makes, and every table a table map installs, goes through `resolveAsidRoot`,
    which resolves no root of `ASID.invalid`; so such a root's mappings are
    none a capability records, and a teardown, which unmaps through the ASID,
    owes it nothing.  The kernel's boot root meets it by the boot's checks (its
    epoch table vacant, `VSpaceRootTableRoom`; no table page, `VSpaceRootNoTablePage`). -/
def asidBindingsConsistent (st : SystemState) : Prop :=
  (∀ asid oid, st.asidLookup asid = some oid →
    ∃ root, st.objects[oid]? = some (KernelObject.vspaceRoot root) ∧ root.asid = asid) ∧
  st.asidLookup SeLe4n.ASID.invalid = none ∧
  (∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot),
    st.objects[oid]? = some (KernelObject.vspaceRoot root) →
    root.asid = SeLe4n.ASID.invalid →
      (∀ v : SeLe4n.VAddr, root.mappingEpochs[v]? = none) ∧ ∀ j, root.topEntries.entryIs j 0 0)

/-- A table entry is never `ASID.invalid`. -/
theorem asidBindingsConsistent.ne_invalid {st : SystemState} (h : asidBindingsConsistent st)
    {asid : SeLe4n.ASID} {oid : SeLe4n.ObjId} (hLookup : st.asidLookup asid = some oid) :
    asid ≠ SeLe4n.ASID.invalid := by
  intro hEq; subst hEq; rw [h.2.1] at hLookup; cases hLookup

/-- The in-place rewrite of a bookkeeping-neutral object keeps the ASID table
consistent, unconditionally: a rewrite is of an object of the **same kind**, and
`KernelObjectType.rewriteNeutral` refuses the `vspaceRoot` kind, so neither the
key it writes nor the key it read held a VSpace root — both directions read the
pre-state's table against the pre-state's roots. -/
theorem rewriteObject_preserves_asidBindingsConsistent
    (st : SystemState) (id : SeLe4n.ObjId) (new : KernelObject)
    (h : st.rewriteAdmissible id new) (hInv : st.objects.invExt)
    (hC : asidBindingsConsistent st) :
    asidBindingsConsistent (st.rewriteObject id new h) := by
  obtain ⟨hSound, hNone, hUnnamed⟩ := hC
  have hNotRoot : ∀ r, new ≠ .vspaceRoot r := by
    intro r hEq
    obtain ⟨_, _, _, hNeutral⟩ := h
    subst hEq
    simp [KernelObject.objectType, KernelObjectType.rewriteNeutral] at hNeutral
  have hOldNotRoot : ∀ r, st.objects[id]? ≠ some (.vspaceRoot r) := by
    intro r hEq
    obtain ⟨old, hOld, hKind, hNeutral⟩ := h
    rw [hOld] at hEq
    cases hEq
    rw [← hKind] at hNeutral
    simp [KernelObject.objectType, KernelObjectType.rewriteNeutral] at hNeutral
  refine ⟨?_, SystemState.asidLookup_invalid _, ?_⟩
  · intro asid oid hT
    have hT' : st.asidLookup asid = some oid := by
      rwa [SystemState.rewriteObject_asidLookup st id new h hInv] at hT
    obtain ⟨root, hObj, hAsid⟩ := hSound asid oid hT'
    refine ⟨root, ?_, hAsid⟩
    by_cases hEq : id = oid
    · subst hEq
      exact absurd hObj (hOldNotRoot root)
    · rw [SystemState.rewriteObject_objects_ne st id oid new h hEq hInv]
      exact hObj
  · intro oid root hObj hV
    by_cases hEq : id = oid
    · subst hEq
      rw [SystemState.rewriteObject_objects_self st id new h hInv] at hObj
      exact absurd (Option.some.inj hObj) (hNotRoot root)
    · rw [SystemState.rewriteObject_objects_ne st id oid new h hEq hInv] at hObj
      exact hUnnamed oid root hObj hV

/-- WS-H11/A-05/M-12: Bounded translation surface — all translated physical addresses
are within the finite machine window `[0, bound)`.

WS-H11: Integrated into `vspaceInvariantBundle`. Updated for enriched `(PAddr × PagePermissions)`. -/
def boundedAddressTranslation (st : SystemState) (bound : Nat) : Prop :=
  ∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot) (v : SeLe4n.VAddr) (p : SeLe4n.PAddr) (perms : PagePermissions),
    st.objects[oid]? = some (KernelObject.vspaceRoot root) →
    root.mappings[v]? = some (p, perms) →
    p.toNat < bound

/-- WS-H11/H-02: W^X enforcement — no VSpaceRoot in the system has a mapping that is
both writable and executable. -/
def wxExclusiveInvariant (st : SystemState) : Prop :=
  ∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot) (v : SeLe4n.VAddr) (p : SeLe4n.PAddr)
    (perms : PagePermissions),
    st.objects[oid]? = some (KernelObject.vspaceRoot root) →
    root.mappings[v]? = some (p, perms) →
    perms.wxCompliant = true

/-- U2-C: Canonical address invariant — all virtual addresses in VSpace mappings
are within the canonical VA range `[0, canonicalBound)` (2^48 on ARM64).
This ensures no non-canonical addresses enter the translation tables.
Analogous to `boundedAddressTranslation` for physical addresses.

WS-SX words row: and each is page-aligned (`mapPage` admits no other), so two
mappings of one root never share a page's leaf entry: the entry's words are
the mapping's runtime record (`leafEntryLive`). -/
def canonicalAddressInvariant (st : SystemState) : Prop :=
  ∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot) (v : SeLe4n.VAddr) (p : SeLe4n.PAddr) (perms : PagePermissions),
    st.objects[oid]? = some (KernelObject.vspaceRoot root) →
    root.mappings[v]? = some (p, perms) →
    v.isCanonical ∧ v.toNat % SeLe4n.pageBytes = 0

/-- WS-F6/D6/MED-07: Cross-ASID isolation — operations on one VSpaceRoot do not
affect another VSpaceRoot's mappings because distinct VSpaceRoot objects have
distinct ASIDs (an unassigned root, holding `ASID.invalid`, names no address
space the hardware can reach and is exempt). This is the VSpace analog of non-interference: address spaces
for different processes are provably independent.

Combined with `vspaceAsidRootsUnique` (which ensures ASID → ObjId uniqueness)
and `storeObject_objects_ne` (which ensures storeObject only modifies the target),
this gives full cross-root isolation: if VSpaceRoot A is modified, VSpaceRoot B
(B ≠ A) is unchanged.

WS-SX SX53.2 part 7 (D76): restated over the roots their ASIDs bind.  After
seL4's `deleteASIDPool`, a root keeps the ASID its pool bound, and the ASID may
be assigned again to another root; only the bound one is reachable
(`staleRootUnreachable`). -/
def vspaceCrossAsidIsolation (st : SystemState) : Prop :=
  ∀ (oidA oidB : SeLe4n.ObjId) (rootA rootB : VSpaceRoot),
    st.objects[oidA]? = some (.vspaceRoot rootA) →
    st.objects[oidB]? = some (.vspaceRoot rootB) →
    st.asidLookup rootA.asid = some oidA →
    st.asidLookup rootB.asid = some oidB →
    oidA ≠ oidB →
    rootA.asid ≠ rootB.asid

/-- Distinct bound roots hold distinct ASIDs in every state: the lookup is a
function. -/
theorem vspaceCrossAsidIsolation_holds (st : SystemState) : vspaceCrossAsidIsolation st := by
  intro oA oB rA rB _ _ hA hB hNe hEq
  rw [hEq, hB] at hA; exact hNe (Option.some.inj hA).symm

/-- WS-B1/WS-G3/WS-H11/WS-F6 architecture/VSpace invariant bundle entrypoint.

WS-H11: Enriched with `wxExclusiveInvariant` and `boundedAddressTranslation`.
WS-F6/D6: Extended from 5-tuple to 6-tuple with `vspaceCrossAsidIsolation`.
U2-C: Extended to 7-tuple with `canonicalAddressInvariant`.  (WS-ZA ZA5.3's
eighth clause, the mapping table's own invariant, went with the table: the
translations are proof-only and the leaf entries are the runtime truth.) -/
def vspaceInvariantBundle (st : SystemState) (bound : Nat := 2^48) : Prop :=
  vspaceAsidRootsUnique st ∧
  vspaceRootNonOverlap st ∧
  asidBindingsConsistent st ∧
  wxExclusiveInvariant st ∧
  boundedAddressTranslation st bound ∧
  vspaceCrossAsidIsolation st ∧
  canonicalAddressInvariant st

/-- WS-SX SX53.3 part 3.5.2: **a write below the top level keeps the bundle**:
every clause reads the roots and the ASID bindings alone, and the write stores a
page table (the frame map's and unmap's leaf entry). -/
theorem vspaceInvariantBundle_writeSlotEntry_deep {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st st' : SystemState} {bound : Nat} (hL : 1 < level)
    (hObjInv : st.objects.invExt)
    (h : writeSlotEntry rootId level index d e st = .ok ((), st'))
    (hB : vspaceInvariantBundle st bound) : vspaceInvariantBundle st' bound := by
  have hR := writeSlotEntry_deep_root_iff hL hObjInv h
  have hA := writeSlotEntry_deep_asidLookup hL hObjInv h
  obtain ⟨-, hNo, ⟨hSound, hInvalid, hUnnamed⟩, hWx, hBd, -, hCan⟩ := hB
  refine ⟨vspaceAsidRootsUnique_holds _, fun oid r hO => hNo oid r ((hR oid r).1 hO),
    ⟨fun a oid hT => ?_, by rw [hA]; exact hInvalid,
      fun oid r hO => hUnnamed oid r ((hR oid r).1 hO)⟩,
    fun oid r v p pm hO => hWx oid r v p pm ((hR oid r).1 hO),
    fun oid r v p pm hO => hBd oid r v p pm ((hR oid r).1 hO),
    vspaceCrossAsidIsolation_holds _,
    fun oid r v p pm hO => hCan oid r v p pm ((hR oid r).1 hO)⟩
  rw [hA] at hT
  obtain ⟨r, hO, hAs⟩ := hSound a oid hT
  exact ⟨r, (hR oid r).2 hO, hAs⟩

-- ============================================================================
-- WS-G3: Shared asidBindingsConsistent preservation helper
-- ============================================================================

/-- WS-G3: After storing a VSpaceRoot whose ASID is preserved from the original,
    `asidBindingsConsistent` is preserved. Used by both map and unmap success-path
    preservation theorems to avoid proof duplication. -/
private theorem asidBindingsConsistent_of_storeObject_vspaceRoot
    (st st' : SystemState)
    (rootId : SeLe4n.ObjId) (root root' : VSpaceRoot)
    (hStore : storeObject rootId (.vspaceRoot root') st = .ok ((), st'))
    (hObjRoot : st.objects[rootId]? = some (KernelObject.vspaceRoot root))
    (hObjEq : st'.objects[rootId]? = some (.vspaceRoot root'))
    (hObjNe : ∀ oid, oid ≠ rootId → st'.objects[oid]? = st.objects[oid]?)
    (hAsidPreserved : root'.asid = root.asid)
    (hUntouched : root.asid = SeLe4n.ASID.invalid →
      (∀ v : SeLe4n.VAddr, root'.mappingEpochs[v]? = none) ∧
        ∀ j, root'.topEntries.entryIs j 0 0)
    (hConsist : asidBindingsConsistent st) :
    asidBindingsConsistent st' := by
  have hL : st'.asidLookup = st.asidLookup :=
    SystemState.asidLookup_congr (SystemState.asidPoolView_congr (storeObject_asidPools hStore)
      (SystemState.asidPoolAt?_of_pointwise hObjRoot hObjEq hObjNe))
  rcases hConsist with ⟨hSound, hNone, hUnnamed⟩
  have hNone' : st'.asidLookup SeLe4n.ASID.invalid = none := SystemState.asidLookup_invalid st'
  refine ⟨?_, hNone', ?_⟩
  -- Soundness
  · intro a oid hLookup
    rw [hL] at hLookup
    rcases hSound a oid hLookup with ⟨r, hObjR, hAsidR⟩
    by_cases hOidEq : oid = rootId
    · subst hOidEq
      rw [hObjRoot] at hObjR; cases hObjR
      exact ⟨root', hObjEq, hAsidPreserved.trans hAsidR⟩
    · exact ⟨r, (hObjNe oid hOidEq).trans hObjR, hAsidR⟩
  -- Unnamed roots untouched
  · intro oid' r' hObjR hV'
    by_cases hOidEq : oid' = rootId
    · subst hOidEq
      rw [hObjEq] at hObjR
      have hR'Eq := KernelObject.vspaceRoot.inj (Option.some.inj hObjR)
      subst hR'Eq
      exact hUntouched (by rw [← hAsidPreserved]; exact hV')
    · rw [hObjNe oid' hOidEq] at hObjR
      exact hUnnamed oid' r' hObjR hV'

-- ============================================================================
-- Error-case preservation (trivial — see F-16 classification above)
-- ============================================================================

theorem vspaceMapPage_error_asidNotBound_preserves_vspaceInvariantBundle
    (st : SystemState)
    (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr)
    (perms : PagePermissions)
    (_hErr : vspaceMapPage asid vaddr paddr perms st = .error .asidNotBound) :
    vspaceInvariantBundle st → vspaceInvariantBundle st := by
  intro hInv
  exact hInv

theorem vspaceUnmapPage_error_translationFault_preserves_vspaceInvariantBundle
    (st : SystemState)
    (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr)
    (_hErr : vspaceUnmapPage asid vaddr st = .error .translationFault) :
    vspaceInvariantBundle st → vspaceInvariantBundle st := by
  intro hInv
  exact hInv

-- ============================================================================
-- Helper lemmas for proof deduplication (WS-H11 audit refinement)
-- ============================================================================

/-- After a successful `mapPage`, the new root's mappings equal
    the old root's mappings with the new entry inserted. -/
private theorem VSpaceRoot.mapPage_mappings_insert
    (root root' : VSpaceRoot) (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr)
    (perms : PagePermissions)
    (hMap : root.mapPage vaddr paddr perms = some root') :
    root'.mappings = root.mappings.insert vaddr (paddr, perms) := by
  rw [VSpaceRoot.mapPage_eq_some hMap]; simp

/-- After an `unmapPage`, the new root's mappings equal the old root's
    mappings with the target entry erased. -/
private theorem VSpaceRoot.unmapPage_mappings_erase
    (root root' : VSpaceRoot) (vaddr : SeLe4n.VAddr)
    (hUnmap : root.unmapPage vaddr = root') :
    root'.mappings = root.mappings.erase vaddr := by
  subst hUnmap; simp

/-- WS-ZA ZA5.4: an unmap erases the address's epoch beside its translation. -/
theorem VSpaceRoot.unmapPage_mappingEpochs_erase
    (root root' : VSpaceRoot) (vaddr : SeLe4n.VAddr)
    (hUnmap : root.unmapPage vaddr = root') :
    root'.mappingEpochs = root.mappingEpochs.erase vaddr := by
  subst hUnmap; simp

/-- Recover a pre-state mapping from a post-erase lookup (for unmap proofs). -/
private theorem lookup_of_erase_lookup
    (mappings : SeLe4n.GhostMap SeLe4n.VAddr (SeLe4n.PAddr × PagePermissions))
    (vaddr v : SeLe4n.VAddr) (p : SeLe4n.PAddr) (pm : PagePermissions)
    (hErase : (mappings.erase vaddr)[v]? = some (p, pm)) :
    mappings[v]? = some (p, pm) := by
  simp only [SeLe4n.GhostMap.getElem?_eq_get?] at hErase ⊢
  by_cases hV : vaddr = v
  · subst hV; simp at hErase
  · rwa [SeLe4n.GhostMap.get?_erase_ne _ hV] at hErase

-- ============================================================================
-- F-08 / TPI-D05: VSpace successful-operation invariant preservation
-- ============================================================================

/-- F-08/WS-G3/WS-H11: A successful `vspaceMapPage` preserves the VSpace invariant bundle.

    The proof decomposes into five obligations:
    1. ASID-root uniqueness is preserved because `mapPage` preserves the root's ASID.
    2. Non-overlap is preserved because `mapPage` only succeeds when no mapping
       for the target vaddr already exists.
    3. ASID table consistency is preserved because `storeObject` maintains the
       ASID table and `mapPage` preserves the root's ASID.
    4. W^X exclusivity is preserved because the operation guards on `perms.wxCompliant`.
    5. Bounded address translation is preserved (requires bound hypothesis on paddr). -/
theorem vspaceMapPage_success_preserves_vspaceInvariantBundle
    (st st' : SystemState)
    (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr)
    (perms : PagePermissions)
    (hInv : vspaceInvariantBundle st)
    (hBound : paddr.toNat < 2^48)
    (hCanonical : vaddr.isCanonical)
    (hObjInv : st.objects.invExt)
    (hStep : vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    vspaceInvariantBundle st' := by
  unfold vspaceMapPage at hStep
  cases hResolve : resolveAsidRoot st asid with
  | none => simp [hResolve] at hStep
  | some pair =>
      rcases pair with ⟨rootId, root⟩
      simp only [hResolve] at hStep
      by_cases hWx : perms.wxCompliant = true
      · cases hMapRootF : root.mapPageFresh (leafDescriptorAt st rootId vaddr) vaddr paddr perms with
        | none =>
            simp only [hWx, hMapRootF] at hStep
            repeat' (first | (split at hStep) | simp at hStep)
        | some root' =>
            have hMapRoot := mapPage_of_mapPageFresh hMapRootF
            -- PR #845 review (P2), WS-BP BP7.2: a successful `mapPage` witnesses
            -- that both addresses are page-aligned (`pageMappingAligned_of_mapPage`).
            have hSW : storeThenWriteEntry rootId (.vspaceRoot root') rootId 4 (leafEntryIndex vaddr) (userPageDescriptorValue paddr perms) 0 (recordPhysicalWrites st (descriptorStore? st rootId vaddr (userPageDescriptorValue paddr perms)).toList) = .ok ((), st') := by
              simpa [hWx, hMapRootF, pageMappingAligned_of_mapPage hMapRoot] using hStep
            obtain ⟨stS, hStore, hW⟩ := storeThenWriteEntry_ok hSW
            have hWInv := storeObject_preserves_objects_invExt (recordPhysicalWrites st _) _ _ _ hObjInv hStore
            have hResW := resolveAsidRoot_writeSlotEntry_deep (by decide) hWInv hW
            refine vspaceInvariantBundle_writeSlotEntry_deep (by decide) hWInv hW ?_
            rcases resolveAsidRoot_some_implies_obj st asid rootId root hResolve with ⟨_, hObjRoot, hAsidRoot⟩
            have hObjEq : stS.objects[rootId]? = some (.vspaceRoot root') :=
              storeObject_objects_eq (recordPhysicalWrites st _) stS rootId (.vspaceRoot root') hObjInv hStore
            have hObjNe : ∀ oid, oid ≠ rootId → stS.objects[oid]? = st.objects[oid]? :=
              fun oid hNe => storeObject_objects_ne (recordPhysicalWrites st _) stS rootId oid (.vspaceRoot root') hNe hObjInv hStore
            have hAsidPreserved : root'.asid = root.asid :=
              VSpaceRoot.mapPage_asid_eq root root' vaddr paddr perms hMapRoot
            rcases hInv with ⟨hUniq, hNoOverlap, hConsist, hWxInv, hBoundInv, hCrossAsid, hCanonicalInv⟩
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            -- 1. vspaceAsidRootsUnique stS
            · exact vspaceAsidRootsUnique_holds _
            -- 2. vspaceRootNonOverlap stS
            · intro oid r hObj
              by_cases hEq : oid = rootId
              · rw [hEq] at hObj
                rw [hObjEq] at hObj; cases hObj
                exact VSpaceRoot.mapPage_noVirtualOverlap root root' vaddr paddr perms
                  (hNoOverlap rootId root hObjRoot) hMapRoot
              · rw [hObjNe oid hEq] at hObj
                exact hNoOverlap oid r hObj
            -- 3. asidBindingsConsistent stS (via shared helper)
            · exact asidBindingsConsistent_of_storeObject_vspaceRoot
                (recordPhysicalWrites st _) stS rootId root root' hStore hObjRoot hObjEq hObjNe hAsidPreserved
                (fun h => absurd (by rw [← hAsidRoot]; exact h) (resolveAsidRoot_some_ne_invalid hResolve))
                hConsist
            -- 4. wxExclusiveInvariant stS
            · intro oid r v p pm hObjR hMap
              have hInsert := VSpaceRoot.mapPage_mappings_insert root root' vaddr paddr perms hMapRoot
              by_cases hEq : oid = rootId
              · subst hEq; rw [hObjEq] at hObjR; cases hObjR
                rw [hInsert] at hMap
                by_cases hV : v = vaddr
                · subst hV
                  simp only [SeLe4n.GhostMap.getElem?_eq_get?, SeLe4n.GhostMap.get?_insert_self] at hMap
                  cases hMap; exact hWx
                · simp only [SeLe4n.GhostMap.getElem?_eq_get?] at hMap
                  rw [SeLe4n.GhostMap.get?_insert_ne _ _ (Ne.symm hV)] at hMap
                  rw [← SeLe4n.GhostMap.getElem?_eq_get?] at hMap
                  exact hWxInv _ root v p pm hObjRoot hMap
              · rw [hObjNe oid hEq] at hObjR
                exact hWxInv oid r v p pm hObjR hMap
            -- 5. boundedAddressTranslation stS
            · intro oid r v p pm hObjR hMap
              have hInsert := VSpaceRoot.mapPage_mappings_insert root root' vaddr paddr perms hMapRoot
              by_cases hEq : oid = rootId
              · subst hEq; rw [hObjEq] at hObjR; cases hObjR
                rw [hInsert] at hMap
                by_cases hV : v = vaddr
                · subst hV
                  simp only [SeLe4n.GhostMap.getElem?_eq_get?, SeLe4n.GhostMap.get?_insert_self] at hMap
                  cases hMap; exact hBound
                · simp only [SeLe4n.GhostMap.getElem?_eq_get?] at hMap
                  rw [SeLe4n.GhostMap.get?_insert_ne _ _ (Ne.symm hV)] at hMap
                  rw [← SeLe4n.GhostMap.getElem?_eq_get?] at hMap
                  exact hBoundInv _ root v p pm hObjRoot hMap
              · rw [hObjNe oid hEq] at hObjR
                exact hBoundInv oid r v p pm hObjR hMap
            -- 6. vspaceCrossAsidIsolation stS
            · exact vspaceCrossAsidIsolation_holds _
            -- 7. canonicalAddressInvariant stS
            · intro oid r v p pm hObjR hMap
              have hInsert := VSpaceRoot.mapPage_mappings_insert root root' vaddr paddr perms hMapRoot
              by_cases hEq : oid = rootId
              · subst hEq; rw [hObjEq] at hObjR; cases hObjR
                rw [hInsert] at hMap
                by_cases hV : v = vaddr
                · subst hV
                  simp only [SeLe4n.GhostMap.getElem?_eq_get?, SeLe4n.GhostMap.get?_insert_self] at hMap
                  cases hMap; exact ⟨hCanonical, VSpaceRoot.mapPage_vaddrAligned hMapRoot⟩
                · simp only [SeLe4n.GhostMap.getElem?_eq_get?] at hMap
                  rw [SeLe4n.GhostMap.get?_insert_ne _ _ (Ne.symm hV)] at hMap
                  rw [← SeLe4n.GhostMap.getElem?_eq_get?] at hMap
                  exact hCanonicalInv _ root v p pm hObjRoot hMap
              · rw [hObjNe oid hEq] at hObjR
                exact hCanonicalInv oid r v p pm hObjR hMap
      · have hWxF : perms.wxCompliant = false := by
          cases h : perms.wxCompliant <;> simp_all
        simp [hWxF] at hStep

/-- F-08/WS-G3/WS-H11: A successful `vspaceUnmapPage` preserves the VSpace invariant bundle.

    The proof decomposes into five obligations (unmap only removes entries,
    so W^X and bounded address preservation are straightforward). -/
theorem vspaceUnmapPage_success_preserves_vspaceInvariantBundle
    (st st' : SystemState)
    (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (hInv : vspaceInvariantBundle st)
    (hObjInv : st.objects.invExt)
    (hStep : vspaceUnmapPage asid vaddr st = .ok ((), st')) :
    vspaceInvariantBundle st' := by
  unfold vspaceUnmapPage at hStep
  cases hResolve : resolveAsidRoot st asid with
  | none => simp [hResolve] at hStep
  | some pair =>
      rcases pair with ⟨rootId, root⟩
      cases hUnmapRoot' : (some (root.unmapPage vaddr) : Option VSpaceRoot) with
      | none => cases hUnmapRoot'
      | some root' =>
          have hUnmapRoot : root.unmapPage vaddr = root' := Option.some.inj hUnmapRoot'
          have hSW : storeThenWriteEntry rootId (.vspaceRoot root') rootId 4 (leafEntryIndex vaddr) 0 0 (recordPhysicalWrites st (descriptorStore? st rootId vaddr 0).toList) = .ok ((), st') := by
            simp only [hResolve] at hStep
            split at hStep
            · simp at hStep
            · subst hUnmapRoot; exact hStep
          obtain ⟨stS, hStore, hW⟩ := storeThenWriteEntry_ok hSW
          have hWInv := storeObject_preserves_objects_invExt (recordPhysicalWrites st _) _ _ _ hObjInv hStore
          have hResW := resolveAsidRoot_writeSlotEntry_deep (by decide) hWInv hW
          refine vspaceInvariantBundle_writeSlotEntry_deep (by decide) hWInv hW ?_
          rcases resolveAsidRoot_some_implies_obj st asid rootId root hResolve with ⟨_, hObjRoot, hAsidRoot⟩
          have hObjEq : stS.objects[rootId]? = some (.vspaceRoot root') :=
            storeObject_objects_eq (recordPhysicalWrites st _) stS rootId (.vspaceRoot root') hObjInv hStore
          have hObjNe : ∀ oid, oid ≠ rootId → stS.objects[oid]? = st.objects[oid]? :=
            fun oid hNe => storeObject_objects_ne (recordPhysicalWrites st _) stS rootId oid (.vspaceRoot root') hNe hObjInv hStore
          have hAsidPreserved : root'.asid = root.asid :=
            (by rw [← hUnmapRoot]; rfl)
          rcases hInv with ⟨hUniq, hNoOverlap, hConsist, hWxInv, hBoundInv, hCrossAsid, hCanonicalInv⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          -- 1. vspaceAsidRootsUnique stS
          · exact vspaceAsidRootsUnique_holds _
          -- 2. vspaceRootNonOverlap stS
          · intro oid r hObj
            by_cases hEq : oid = rootId
            · rw [hEq] at hObj
              rw [hObjEq] at hObj; cases hObj
              exact hUnmapRoot ▸ VSpaceRoot.unmapPage_noVirtualOverlap root vaddr
                (hNoOverlap rootId root hObjRoot)
            · rw [hObjNe oid hEq] at hObj
              exact hNoOverlap oid r hObj
          -- 3. asidBindingsConsistent stS (via shared helper)
          · exact asidBindingsConsistent_of_storeObject_vspaceRoot
              (recordPhysicalWrites st _) stS rootId root root' hStore hObjRoot hObjEq hObjNe hAsidPreserved
                (fun h => absurd (by rw [← hAsidRoot]; exact h) (resolveAsidRoot_some_ne_invalid hResolve))
                hConsist
          -- 4. wxExclusiveInvariant stS (unmap only removes entries — subset of pre-state mappings)
          · intro oid r v p pm hObjR hMap
            have hErase := VSpaceRoot.unmapPage_mappings_erase root root' vaddr hUnmapRoot
            by_cases hEq : oid = rootId
            · subst hEq; rw [hObjEq] at hObjR; cases hObjR
              have hRootMap := lookup_of_erase_lookup root.mappings vaddr v p pm
                (hErase ▸ hMap)
              exact hWxInv _ root v p pm hObjRoot hRootMap
            · rw [hObjNe oid hEq] at hObjR
              exact hWxInv oid r v p pm hObjR hMap
          -- 5. boundedAddressTranslation stS (unmap only removes entries)
          · intro oid r v p pm hObjR hMap
            have hErase := VSpaceRoot.unmapPage_mappings_erase root root' vaddr hUnmapRoot
            by_cases hEq : oid = rootId
            · subst hEq; rw [hObjEq] at hObjR; cases hObjR
              have hRootMap := lookup_of_erase_lookup root.mappings vaddr v p pm
                (hErase ▸ hMap)
              exact hBoundInv _ root v p pm hObjRoot hRootMap
            · rw [hObjNe oid hEq] at hObjR
              exact hBoundInv oid r v p pm hObjR hMap
          -- 6. vspaceCrossAsidIsolation stS
          · exact vspaceCrossAsidIsolation_holds _
          -- 7. canonicalAddressInvariant stS (unmap only removes entries)
          · intro oid r v p pm hObjR hMap
            have hErase := VSpaceRoot.unmapPage_mappings_erase root root' vaddr hUnmapRoot
            by_cases hEq : oid = rootId
            · subst hEq; rw [hObjEq] at hObjR; cases hObjR
              have hRootMap := lookup_of_erase_lookup root.mappings vaddr v p pm
                (hErase ▸ hMap)
              exact hCanonicalInv _ root v p pm hObjRoot hRootMap
            · rw [hObjNe oid hEq] at hObjR
              exact hCanonicalInv oid r v p pm hObjR hMap

-- ============================================================================
-- WS-ZA ZA5.3: storing a root that only lost entries
-- ============================================================================

/-- **An unmapped root's entries were the root's**: every address the root
without `vaddr` maps, the root mapped to the same entry. -/
theorem VSpaceRoot.unmapPage_mappings_sub (root root' : VSpaceRoot) (vaddr : SeLe4n.VAddr)
    (hUnmap : root.unmapPage vaddr = root') :
    ∀ (v : SeLe4n.VAddr) (e : SeLe4n.PAddr × PagePermissions),
      root'.mappings[v]? = some e → root.mappings[v]? = some e := by
  intro v e hMap
  rw [VSpaceRoot.unmapPage_mappings_erase root root' vaddr hUnmap] at hMap
  exact lookup_of_erase_lookup root.mappings vaddr v e.1 e.2 hMap

/-- WS-ZA ZA5.4: **an unmap gives no address a new epoch**: the erase removes
`vaddr`'s and reads every other address as it was. -/
theorem VSpaceRoot.unmapPage_mappingEpochs_sub (root root' : VSpaceRoot) (vaddr : SeLe4n.VAddr)
    (hUnmap : root.unmapPage vaddr = root') :
    ∀ (v : SeLe4n.VAddr) (n : UInt64),
      root'.mappingEpochs[v]? = some n → root.mappingEpochs[v]? = some n := by
  intro v n hE
  rw [VSpaceRoot.unmapPage_mappingEpochs_erase root root' vaddr hUnmap] at hE
  simp only [SeLe4n.GhostMap.getElem?_eq_get?] at hE ⊢
  by_cases hV : vaddr = v
  · subst hV
    rw [SeLe4n.GhostMap.get?_erase_self] at hE; cases hE
  · rwa [SeLe4n.GhostMap.get?_erase_ne _ hV] at hE

/-- WS-ZA ZA5.3: **storing a root that only lost entries keeps the VSpace
bundle** — the finalising teardown's one shape of write.  The root keeps its
ASID and maps no address the old root did not map to the same entry; the ASID
table stays well formed with it. -/
theorem storeObject_shrunkRoot_preserves_vspaceInvariantBundle
    (st st' : SystemState) (rootId : SeLe4n.ObjId) (root root' : VSpaceRoot)
    (hInv : vspaceInvariantBundle st) (hObjInv : st.objects.invExt)
    (hObjRoot : st.objects[rootId]? = some (.vspaceRoot root))
    (hAsid : root'.asid = root.asid)
    (hSub : ∀ (v : SeLe4n.VAddr) (e : SeLe4n.PAddr × PagePermissions),
      root'.mappings[v]? = some e → root.mappings[v]? = some e)
    (hGains : root.asid = SeLe4n.ASID.invalid →
      (∀ (v : SeLe4n.VAddr) (n : UInt64),
        root'.mappingEpochs[v]? = some n → root.mappingEpochs[v]? = some n) ∧
      entriesFall root.topEntries root'.topEntries)
    (hStore : storeObject rootId (.vspaceRoot root') st = .ok ((), st')) :
    vspaceInvariantBundle st' := by
  rcases hInv with ⟨hUniq, hNoOverlap, hConsist, hWxInv, hBoundInv, hCrossAsid, hCanonicalInv⟩
  -- WS-SX SX53.2 part 3: a root no ASID names is untouched, and the stored
  -- root gains no epoch and no table it did not have when it is one.
  have hUntouched : root.asid = SeLe4n.ASID.invalid →
      (∀ v : SeLe4n.VAddr, root'.mappingEpochs[v]? = none) ∧
        ∀ j, root'.topEntries.entryIs j 0 0 := by
    intro hV
    obtain ⟨hNoEp, hNoTab⟩ := hConsist.2.2 rootId root hObjRoot hV
    obtain ⟨hEpSub, hTabSub⟩ := hGains hV
    refine ⟨fun v => ?_, hTabSub.clear hNoTab⟩
    · cases hE : root'.mappingEpochs[v]? with
      | none => rfl
      | some n =>
        have := hEpSub v n hE
        rw [hNoEp v] at this; cases this
  have hObjEq : st'.objects[rootId]? = some (.vspaceRoot root') :=
    storeObject_objects_eq st st' rootId _ hObjInv hStore
  have hObjNe : ∀ oid, oid ≠ rootId → st'.objects[oid]? = st.objects[oid]? :=
    fun oid h => storeObject_objects_ne st st' rootId oid _ h hObjInv hStore
  -- every root after the store is the stored one or a root before it
  have hBack : ∀ (oid : SeLe4n.ObjId) (r : VSpaceRoot), st'.objects[oid]? = some (.vspaceRoot r) →
      (oid = rootId ∧ r = root') ∨ (oid ≠ rootId ∧ st.objects[oid]? = some (.vspaceRoot r)) := by
    intro oid r h
    by_cases hEq : oid = rootId
    · subst hEq; rw [hObjEq] at h; cases h; exact Or.inl ⟨rfl, rfl⟩
    · rw [hObjNe oid hEq] at h; exact Or.inr ⟨hEq, h⟩
  -- a mapping after the store is one before it
  have hMapBack : ∀ (oid : SeLe4n.ObjId) (r : VSpaceRoot) (v : SeLe4n.VAddr) (e : SeLe4n.PAddr × PagePermissions), st'.objects[oid]? = some (KernelObject.vspaceRoot r) → r.mappings[v]? = some e →
      ∃ r0 : VSpaceRoot, st.objects[oid]? = some (KernelObject.vspaceRoot r0) ∧ r0.mappings[v]? = some e := by
    intro oid r v e h hm
    rcases hBack oid r h with ⟨rfl, rfl⟩ | ⟨_, h0⟩
    · exact ⟨root, hObjRoot, hSub v e hm⟩
    · exact ⟨r, h0, hm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. one root per bound ASID
    exact vspaceAsidRootsUnique_holds _
  · -- 2. no virtual overlap
    intro oid r _; exact VSpaceRoot.noVirtualOverlap_trivial r
  · -- 3. the ASID table agrees with the roots
    exact asidBindingsConsistent_of_storeObject_vspaceRoot st st' rootId root root' hStore hObjRoot
      hObjEq hObjNe hAsid hUntouched hConsist
  · intro oid r v p pm h hm
    obtain ⟨r0, h0, hm0⟩ := hMapBack oid r v (p, pm) h hm
    exact hWxInv oid r0 v p pm h0 hm0
  · intro oid r v p pm h hm
    obtain ⟨r0, h0, hm0⟩ := hMapBack oid r v (p, pm) h hm
    exact hBoundInv oid r0 v p pm h0 hm0
  · exact vspaceCrossAsidIsolation_holds _
  · intro oid r v p pm h hm
    obtain ⟨r0, h0, hm0⟩ := hMapBack oid r v (p, pm) h hm
    exact hCanonicalInv oid r0 v p pm h0 hm0

-- ============================================================================
-- TPI-D05 / TPI-001: VSpace round-trip theorems
-- ============================================================================

/-- **A successful map, written out**: the ASID resolves, the address's leaf
entry was invalid, the root gains the translation (`mapPage`), and the page's
leaf entry is written with the page's descriptor; afterwards the ASID resolves
to the new root. -/
theorem vspaceMapPage_ok_parts {st st' : SystemState} {asid : SeLe4n.ASID}
    {vaddr : SeLe4n.VAddr} {paddr : SeLe4n.PAddr} {perms : PagePermissions}
    (hObjInv : st.objects.invExt)
    (hStep : vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    ∃ rootId root root' stS, resolveAsidRoot st asid = some (rootId, root) ∧
      root.mapPage vaddr paddr perms = some root' ∧
      storeObject rootId (.vspaceRoot root')
        (recordPhysicalWrites st (descriptorStore? st rootId vaddr
          (userPageDescriptorValue paddr perms)).toList) = .ok ((), stS) ∧
      writeSlotEntry rootId 4 (leafEntryIndex vaddr) (userPageDescriptorValue paddr perms) 0 stS =
        .ok ((), st') ∧
      resolveAsidRoot st' asid = some (rootId, root') := by
  unfold vspaceMapPage at hStep
  cases hResolve : resolveAsidRoot st asid with
  | none => simp [hResolve] at hStep
  | some pair =>
    rcases pair with ⟨rootId, root⟩
    simp only [hResolve] at hStep
    by_cases hWx : perms.wxCompliant = true
    · cases hMapRootF : root.mapPageFresh (leafDescriptorAt st rootId vaddr) vaddr paddr perms with
      | none =>
        simp only [hWx, hMapRootF] at hStep
        repeat' (first | (split at hStep) | simp at hStep)
      | some root' =>
        have hMapRoot := mapPage_of_mapPageFresh hMapRootF
        have hSW : storeThenWriteEntry rootId (.vspaceRoot root') rootId 4 (leafEntryIndex vaddr)
            (userPageDescriptorValue paddr perms) 0 (recordPhysicalWrites st (descriptorStore? st rootId
              vaddr (userPageDescriptorValue paddr perms)).toList) = .ok ((), st') := by
          simpa [hWx, hMapRootF, pageMappingAligned_of_mapPage hMapRoot] using hStep
        obtain ⟨stS, hStore, hW⟩ := storeThenWriteEntry_ok hSW
        have hWInv := storeObject_preserves_objects_invExt (recordPhysicalWrites st _) _ _ _ hObjInv hStore
        have hResW := resolveAsidRoot_writeSlotEntry_deep (by decide) hWInv hW
        rcases resolveAsidRoot_some_implies_obj st asid rootId root hResolve with
          ⟨hTblRoot, hObjRoot, hAsidRoot⟩
        have hAsidPreserved : root'.asid = root.asid :=
          VSpaceRoot.mapPage_asid_eq root root' vaddr paddr perms hMapRoot
        have hObjEq : stS.objects[rootId]? = some (.vspaceRoot root') :=
          storeObject_objects_eq (recordPhysicalWrites st _) stS rootId (.vspaceRoot root') hObjInv hStore
        have hTablePost : stS.asidLookup root'.asid = some rootId := by
          rw [storeObject_asidLookup hStore (by simpa using hObjInv)
            (SystemState.asidPoolAt?_of_kind (by simpa using hObjRoot)), hAsidPreserved, hAsidRoot]
          exact hTblRoot
        have hAsidEq : root'.asid = asid := hAsidPreserved.trans hAsidRoot
        have hResolve' : resolveAsidRoot stS asid = some (rootId, root') :=
          resolveAsidRoot_of_asidLookup stS asid rootId root' (resolveAsidRoot_some_ne_invalid hResolve)
            (hAsidEq ▸ hTablePost) hObjEq hAsidEq
        exact ⟨rootId, root, root', stS, rfl, hMapRoot, hStore, hW, (hResW asid).trans hResolve'⟩
    · have hWxF : perms.wxCompliant = false := by cases perms.wxCompliant <;> simp_all
      simp only [hWxF, Bool.not_false, ite_true] at hStep
      exact nomatch hStep

/-- **A successful map writes the page's descriptor into its leaf entry, and no
other leaf entry**, where the walk to the address is complete (the live map's
`asidTranslationReady` check, seL4's `lookupPTSlot`) and every table a walk
finds records its place. -/
theorem vspaceMapPage_ok_leaf {st st' : SystemState} {asid : SeLe4n.ASID}
    {vaddr : SeLe4n.VAddr} {paddr : SeLe4n.PAddr} {perms : PagePermissions}
    (hObjInv : st.objects.invExt) (hRefs : tableRefsRecorded st)
    (hReady : asidTranslationReady st asid vaddr = true)
    (hStep : vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    ∃ rootId root root', resolveAsidRoot st asid = some (rootId, root) ∧
      resolveAsidRoot st' asid = some (rootId, root') ∧
      vaddr.toNat % SeLe4n.pageBytes = 0 ∧ paddr.toNat % SeLe4n.pageBytes = 0 ∧
      leafDescriptorAt st' rootId vaddr = userPageDescriptorValue paddr perms ∧
      ∀ rid v, ¬ (rid = rootId ∧ leafEntryIndex v = leafEntryIndex vaddr) →
        leafDescriptorAt st' rid v = leafDescriptorAt st rid v := by
  obtain ⟨rootId, root, root', stS, hRes, hMap, hStore, hW, hRes'⟩ := vspaceMapPage_ok_parts hObjInv hStep
  obtain ⟨-, hObj, -⟩ := resolveAsidRoot_some_implies_obj st asid rootId root hRes
  have hAl : paddr.toNat % SeLe4n.pageBytes = 0 ∧ vaddr.toNat % SeLe4n.pageBytes = 0 := by
    have := pageMappingAligned_of_mapPage hMap
    simp only [pageMappingAligned, Bool.and_eq_true, beq_iff_eq] at this
    exact this
  obtain ⟨hB, hE⟩ := VSpaceRoot.mapPage_top_eq root root' vaddr paddr perms hMap
  have h0 := recordPhysicalWrites_objects st (descriptorStore? st rootId vaddr
    (userPageDescriptorValue paddr perms)).toList
  have hInvS := storeObject_preserves_objects_invExt _ _ _ _ (h0 ▸ hObjInv) hStore
  have hRefsS := tableRefsRecorded_storeRoot hObjInv hRefs hObj hB hE h0 hStore
  have hObjS : stS.objects[rootId]? = some (.vspaceRoot root') :=
    storeObject_objects_eq _ _ _ _ (h0 ▸ hObjInv) hStore
  have hP : walkTable stS rootId 3 (leafEntryIndex vaddr >>> 9) ≠ 0 := by
    rw [walkTable_of_words (entryWords_storeRoot hObjInv hObj hB hE h0 hStore rootId _ _)]
    refine leafWalkReady ?_
    have h := hReady
    simp only [asidTranslationReady, hRes] at h
    simpa using h
  refine ⟨rootId, root, root', hRes, hRes', hAl.2, hAl.1,
    leafDescriptorAt_writeSlotEntry_self hInvS hRefsS hP hW, fun rid v hNe => ?_⟩
  rw [leafDescriptorAt_writeSlotEntry_ne hInvS hRefsS hW hNe,
    leafDescriptorAt_storeRoot hObjInv hObj hB hE h0 hStore]

/-- **Two page-aligned addresses with one leaf entry are one address.** -/
theorem eq_of_leafEntryIndex_eq {v v' : SeLe4n.VAddr} (h : v.toNat % SeLe4n.pageBytes = 0)
    (h' : v'.toNat % SeLe4n.pageBytes = 0) (hI : leafEntryIndex v' = leafEntryIndex v) : v' = v :=
  leafEntryIndex_inj h' h hI

/-- **A leaf entry left as it was reads as the translation it read.** -/
theorem leafTranslationAt?_of_descriptor_eq {st st' : SystemState} {rid : SeLe4n.ObjId}
    {v : SeLe4n.VAddr} (h : leafDescriptorAt st' rid v = leafDescriptorAt st rid v) :
    leafTranslationAt? st' rid v = leafTranslationAt? st rid v := by
  simp only [leafTranslationAt?, h]

/-- **A map leaves every other address's translation as it was.** -/
theorem vspaceMapPage_ok_leafTranslation_ne {st st' : SystemState} {asid : SeLe4n.ASID}
    {vaddr vaddr' : SeLe4n.VAddr} {paddr : SeLe4n.PAddr} {perms : PagePermissions}
    (hNe : vaddr ≠ vaddr') (hObjInv : st.objects.invExt) (hRefs : tableRefsRecorded st)
    (hReady : asidTranslationReady st asid vaddr = true)
    (hStep : vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    ∃ rootId root root', resolveAsidRoot st asid = some (rootId, root) ∧
      resolveAsidRoot st' asid = some (rootId, root') ∧
      ∀ rid, leafTranslationAt? st' rid vaddr' = leafTranslationAt? st rid vaddr' := by
  obtain ⟨rootId, root, root', hRes, hRes', hAl, -, -, hKeep⟩ :=
    vspaceMapPage_ok_leaf hObjInv hRefs hReady hStep
  refine ⟨rootId, root, root', hRes, hRes', fun rid => ?_⟩
  by_cases hOff : vaddr'.pageOffset = 0
  · refine leafTranslationAt?_of_descriptor_eq (hKeep rid vaddr' fun hI => hNe ?_)
    exact (eq_of_leafEntryIndex_eq hAl (by simpa [SeLe4n.VAddr.pageOffset, SeLe4n.pageBytes] using hOff) hI.2).symm
  · simp [leafTranslationAt?, hOff]

/-- TPI-001/WS-H11 round-trip #1: After a successful `vspaceMapPage`, `vspaceLookup` on the same
    ASID and vaddr returns the mapped physical address, read back off the page's leaf entry, where
    the walk to the address is complete, every table a walk finds is recorded and the address fits
    the descriptor's output field. -/
theorem vspaceLookup_after_map
    (st st' : SystemState)
    (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr)
    (perms : PagePermissions)
    (hObjInv : st.objects.invExt) (hRefs : tableRefsRecorded st)
    (hReady : asidTranslationReady st asid vaddr = true) (hBound : paddr.toNat < 2^48)
    (hStep : vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    vspaceLookup asid vaddr st' = .ok (paddr, st') := by
  obtain ⟨rootId, _r, _r', _hRes, hRes', hAl, hAlP, hD, -⟩ := vspaceMapPage_ok_leaf hObjInv hRefs hReady hStep
  have hL := leafTranslationAt?_of_descriptor
    (by simpa [SeLe4n.VAddr.pageOffset, SeLe4n.pageBytes] using hAl) hD hAlP hBound
  simp [vspaceLookup, hRes', hL]

/-- TPI-001/WS-H11 round-trip #2: A `vspaceMapPage` at vaddr does not affect `vspaceLookup` at
    a different vaddr'. -/
theorem vspaceLookup_map_other
    (st st' : SystemState)
    (asid : SeLe4n.ASID) (vaddr vaddr' : SeLe4n.VAddr) (paddr : SeLe4n.PAddr)
    (perms : PagePermissions)
    (hNe : vaddr ≠ vaddr')
    (hObjInv : st.objects.invExt) (hRefs : tableRefsRecorded st)
    (hReady : asidTranslationReady st asid vaddr = true)
    (hStep : vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    (vspaceLookup asid vaddr' st').map Prod.fst = (vspaceLookup asid vaddr' st).map Prod.fst := by
  obtain ⟨rootId, _r, _r', hRes, hRes', hL⟩ :=
    vspaceMapPage_ok_leafTranslation_ne hNe hObjInv hRefs hReady hStep
  simp only [vspaceLookup, hRes, hRes', hL rootId]
  cases leafTranslationAt? st rootId vaddr' <;> rfl

/-- **A successful unmap, written out**: the address's leaf entry was valid, the
root loses the translation, and the leaf entry is written invalid. -/
theorem vspaceUnmapPage_ok_parts {st st' : SystemState} {asid : SeLe4n.ASID}
    {vaddr : SeLe4n.VAddr} (hObjInv : st.objects.invExt)
    (hStep : vspaceUnmapPage asid vaddr st = .ok ((), st')) :
    ∃ rootId root stS, resolveAsidRoot st asid = some (rootId, root) ∧
      vaddr.pageOffset = 0 ∧ leafDescriptorAt st rootId vaddr ≠ 0 ∧
      storeObject rootId (.vspaceRoot (root.unmapPage vaddr))
        (recordPhysicalWrites st (descriptorStore? st rootId vaddr 0).toList) =
        .ok ((), stS) ∧
      writeSlotEntry rootId 4 (leafEntryIndex vaddr) 0 0 stS = .ok ((), st') ∧
      resolveAsidRoot st' asid = some (rootId, root.unmapPage vaddr) := by
  unfold vspaceUnmapPage at hStep
  cases hResolve : resolveAsidRoot st asid with
  | none => simp [hResolve] at hStep
  | some pair =>
    rcases pair with ⟨rootId, root⟩
    simp only [hResolve] at hStep
    split at hStep
    · cases hStep
    · next hC =>
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_or, Decidable.not_not] at hC
      obtain ⟨stS, hStore, hW⟩ := storeThenWriteEntry_ok hStep
      have hWInv := storeObject_preserves_objects_invExt (recordPhysicalWrites st _) _ _ _ hObjInv hStore
      have hResW := resolveAsidRoot_writeSlotEntry_deep (by decide) hWInv hW
      rcases resolveAsidRoot_some_implies_obj st asid rootId root hResolve with
        ⟨hTblRoot, hObjRoot, hAsidRoot⟩
      have hObjEq : stS.objects[rootId]? = some (.vspaceRoot (root.unmapPage vaddr)) :=
        storeObject_objects_eq (recordPhysicalWrites st _) stS rootId _ hObjInv hStore
      have hTablePost : stS.asidLookup (root.unmapPage vaddr).asid = some rootId := by
        rw [storeObject_asidLookup hStore (by simpa using hObjInv)
          (SystemState.asidPoolAt?_of_kind (by simpa using hObjRoot)), VSpaceRoot.unmapPage_asid,
          hAsidRoot]
        exact hTblRoot
      have hAsidEq : (root.unmapPage vaddr).asid = asid := hAsidRoot
      have hResolve' : resolveAsidRoot stS asid = some (rootId, root.unmapPage vaddr) :=
        resolveAsidRoot_of_asidLookup stS asid rootId _ (resolveAsidRoot_some_ne_invalid hResolve)
          (hAsidEq ▸ hTablePost) hObjEq hAsidEq
      exact ⟨rootId, root, stS, rfl, hC.1, hC.2, hStore, hW, (hResW asid).trans hResolve'⟩

/-- **A successful unmap writes the address's leaf entry invalid, and no other
leaf entry**, where every table a walk finds is recorded. -/
theorem vspaceUnmapPage_ok_leaf {st st' : SystemState} {asid : SeLe4n.ASID}
    {vaddr : SeLe4n.VAddr} (hObjInv : st.objects.invExt) (hRefs : tableRefsRecorded st)
    (hStep : vspaceUnmapPage asid vaddr st = .ok ((), st')) :
    ∃ rootId root, resolveAsidRoot st asid = some (rootId, root) ∧
      resolveAsidRoot st' asid = some (rootId, root.unmapPage vaddr) ∧
      vaddr.pageOffset = 0 ∧ leafDescriptorAt st' rootId vaddr = 0 ∧
      ∀ rid v, ¬ (rid = rootId ∧ leafEntryIndex v = leafEntryIndex vaddr) →
        leafDescriptorAt st' rid v = leafDescriptorAt st rid v := by
  obtain ⟨rootId, root, stS, hRes, hOff, hD, hStore, hW, hRes'⟩ := vspaceUnmapPage_ok_parts hObjInv hStep
  obtain ⟨-, hObj, -⟩ := resolveAsidRoot_some_implies_obj st asid rootId root hRes
  have hB : (root.unmapPage vaddr).tableBased = root.tableBased := rfl
  have hE : (root.unmapPage vaddr).topEntries = root.topEntries := rfl
  have h0 := recordPhysicalWrites_objects st (descriptorStore? st rootId vaddr 0).toList
  have hInvS := storeObject_preserves_objects_invExt _ _ _ _ (h0 ▸ hObjInv) hStore
  have hRefsS := tableRefsRecorded_storeRoot hObjInv hRefs hObj hB hE h0 hStore
  have hKeepS := leafDescriptorAt_storeRoot hObjInv hObj hB hE h0 hStore
  refine ⟨rootId, root, hRes, hRes', hOff, leafDescriptorAt_writeSlotEntry_zero hW,
    fun rid v hNe => ?_⟩
  rw [leafDescriptorAt_writeSlotEntry_ne hInvS hRefsS hW hNe, hKeepS]

/-- **A successful unmap keeps the table every walk finds**, where every slot
names a recorded table: it writes the root's ghost record and a leaf entry. -/
theorem vspaceUnmapPage_ok_walks {st st' : SystemState} {asid : SeLe4n.ASID}
    {vaddr : SeLe4n.VAddr} (hObjInv : st.objects.invExt) (hRefs : tableRefsRecorded st)
    (hStep : vspaceUnmapPage asid vaddr st = .ok ((), st')) (rid : SeLe4n.ObjId) (l i : Nat) :
    walkTable st' rid l i = walkTable st rid l i := by
  obtain ⟨rootId, root, stS, hRes, -, -, hStore, hW, -⟩ := vspaceUnmapPage_ok_parts hObjInv hStep
  obtain ⟨-, hObj, -⟩ := resolveAsidRoot_some_implies_obj st asid rootId root hRes
  have hB : (root.unmapPage vaddr).tableBased = root.tableBased := rfl
  have hE : (root.unmapPage vaddr).topEntries = root.topEntries := rfl
  have h0 := recordPhysicalWrites_objects st (descriptorStore? st rootId vaddr 0).toList
  rw [walkTable_writeSlotEntry_leaf
    (storeObject_preserves_objects_invExt _ _ _ _ (h0 ▸ hObjInv) hStore)
    (tableRefsRecorded_storeRoot hObjInv hRefs hObj hB hE h0 hStore) hW]
  exact walkTable_of_words (entryWords_storeRoot hObjInv hObj hB hE h0 hStore rid l i)

/-- **A successful unmap keeps every address's walk as complete as it was.** -/
theorem vspaceUnmapPage_ok_ready {st st' : SystemState} {asid : SeLe4n.ASID}
    {vaddr : SeLe4n.VAddr} (hObjInv : st.objects.invExt) (hRefs : tableRefsRecorded st)
    (hStep : vspaceUnmapPage asid vaddr st = .ok ((), st')) (v : SeLe4n.VAddr) :
    asidTranslationReady st' asid v = asidTranslationReady st asid v := by
  obtain ⟨rootId, root, hRes, hRes', -⟩ := vspaceUnmapPage_ok_leaf hObjInv hRefs hStep
  unfold asidTranslationReady walkMissingLevel?
  rw [hRes, hRes']
  simp only [vspaceUnmapPage_ok_walks hObjInv hRefs hStep]

/-- TPI-001 round-trip #3: After a successful `vspaceUnmapPage`, `vspaceLookup` on the
    unmapped vaddr returns a translation fault (no mapping). -/
theorem vspaceLookup_after_unmap
    (st st' : SystemState)
    (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (hObjInv : st.objects.invExt) (hRefs : tableRefsRecorded st)
    (hStep : vspaceUnmapPage asid vaddr st = .ok ((), st')) :
    vspaceLookup asid vaddr st' = .error .translationFault := by
  obtain ⟨rootId, _r, _hRes, hRes', -, hD, -⟩ := vspaceUnmapPage_ok_leaf hObjInv hRefs hStep
  simp [vspaceLookup, hRes', leafTranslationAt?_of_zero hD]

/-- TPI-001 round-trip #4: `vspaceUnmapPage` at vaddr does not affect `vspaceLookup` at
    a different vaddr'. -/
theorem vspaceLookup_unmap_other
    (st st' : SystemState)
    (asid : SeLe4n.ASID) (vaddr vaddr' : SeLe4n.VAddr)
    (hNe : vaddr ≠ vaddr')
    (hObjInv : st.objects.invExt) (hRefs : tableRefsRecorded st)
    (hStep : vspaceUnmapPage asid vaddr st = .ok ((), st')) :
    (vspaceLookup asid vaddr' st').map Prod.fst = (vspaceLookup asid vaddr' st).map Prod.fst := by
  obtain ⟨rootId, root, hRes, hRes', hOff, -, hKeep⟩ := vspaceUnmapPage_ok_leaf hObjInv hRefs hStep
  have hAl : vaddr.toNat % SeLe4n.pageBytes = 0 := by simpa [SeLe4n.VAddr.pageOffset, SeLe4n.pageBytes] using hOff
  have hL : leafTranslationAt? st' rootId vaddr' = leafTranslationAt? st rootId vaddr' := by
    by_cases hOff' : vaddr'.pageOffset = 0
    · refine leafTranslationAt?_of_descriptor_eq (hKeep rootId vaddr' fun hI => hNe ?_)
      exact (eq_of_leafEntryIndex_eq hAl (by simpa [SeLe4n.VAddr.pageOffset, SeLe4n.pageBytes] using hOff') hI.2).symm
    · simp [leafTranslationAt?, hOff']
  simp only [vspaceLookup, hRes, hRes', hL]
  cases leafTranslationAt? st rootId vaddr' <;> rfl

/-- WS-H11/A-05: `vspaceMapPageChecked` preserves the VSpace invariant bundle.
    The bounds check is enforced at runtime, so no external `hBound` hypothesis is needed —
    it is derived from the successful execution of the bounds guard. -/
theorem vspaceMapPageChecked_success_preserves_vspaceInvariantBundle
    (st st' : SystemState)
    (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr)
    (perms : PagePermissions)
    (hInv : vspaceInvariantBundle st)
    (hObjInv : st.objects.invExt)
    (hStep : vspaceMapPageChecked asid vaddr paddr perms st = .ok ((), st')) :
    vspaceInvariantBundle st' := by
  -- U2-A: vspaceMapPageChecked guards on VAddr canonicality, then the PAddr
  -- bound, then (PR #845 review) PAddr page-alignment.
  simp only [vspaceMapPageChecked] at hStep
  split at hStep
  · simp at hStep  -- VAddr not canonical → contradiction
  · split at hStep
    · simp at hStep  -- PAddr out of bounds → contradiction
    · split at hStep
      · simp at hStep  -- PAddr not page-aligned → contradiction
      · -- All guards passed — extract VA canonical and PA bound from the
        -- negated guards.  Alignment is not needed by the invariant bundle
        -- (it constrains the *operand*, not the page-table structure), so it
        -- is discharged and dropped here.
        have hCanonical : vaddr.isCanonical := by
          simp only [Bool.not_eq_true', Bool.not_eq_false] at *
          assumption
        have hBound : paddr.toNat < 2^48 := by
          unfold physicalAddressBound at *
          simp only [Bool.not_eq_true', Bool.not_eq_false, decide_eq_true_eq] at *
          assumption
        exact vspaceMapPage_success_preserves_vspaceInvariantBundle
          st st' asid vaddr paddr perms hInv hBound hCanonical hObjInv hStep

/-- WS-H11/A-05: `vspaceMapPageChecked` error on out-of-bounds preserves invariant trivially. -/
theorem vspaceMapPageChecked_error_preserves_vspaceInvariantBundle
    (st : SystemState)
    (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr)
    (perms : PagePermissions)
    (_hErr : vspaceMapPageChecked asid vaddr paddr perms st = .error .addressOutOfBounds) :
    vspaceInvariantBundle st → vspaceInvariantBundle st := id

-- ============================================================================
-- WS-H11: vspaceLookupFull round-trip theorem
-- ============================================================================

/-- WS-H11: After a successful `vspaceMapPage`, `vspaceLookupFull` returns the full
    `(paddr, perms)` entry, read back off the page's leaf entry. -/
theorem vspaceLookupFull_after_map
    (st st' : SystemState)
    (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr)
    (perms : PagePermissions)
    (hObjInv : st.objects.invExt) (hRefs : tableRefsRecorded st)
    (hReady : asidTranslationReady st asid vaddr = true) (hBound : paddr.toNat < 2^48)
    (hStep : vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    vspaceLookupFull asid vaddr st' = .ok ((paddr, perms), st') := by
  obtain ⟨rootId, _r, _r', _hRes, hRes', hAl, hAlP, hD, -⟩ := vspaceMapPage_ok_leaf hObjInv hRefs hReady hStep
  have hL := leafTranslationAt?_of_descriptor
    (by simpa [SeLe4n.VAddr.pageOffset, SeLe4n.pageBytes] using hAl) hD hAlP hBound
  simp [vspaceLookupFull, hRes', hL]

/-- After a successful `vspaceMapPage`, `resolveAsidRoot` for the same ASID
    returns the root the map made: the resolved root with the page mapped
    (WS-SX SX53.3 part 3.5.4, the fact the tag after it reads). -/
theorem vspaceMapPage_resolveAsidRoot_mapped
    (st st' : SystemState)
    (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr)
    (perms : PagePermissions)
    (hObjInv : st.objects.invExt)
    (hStep : vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    ∃ rootId root root', resolveAsidRoot st asid = some (rootId, root) ∧
      root.mapPage vaddr paddr perms = some root' ∧
      resolveAsidRoot st' asid = some (rootId, root') := by
  unfold vspaceMapPage at hStep
  cases hResolve : resolveAsidRoot st asid with
  | none => simp [hResolve] at hStep
  | some pair =>
      rcases pair with ⟨rootId, root⟩
      simp only [hResolve] at hStep
      by_cases hWx : perms.wxCompliant = true
      · cases hMapRootF : root.mapPageFresh (leafDescriptorAt st rootId vaddr) vaddr paddr perms with
        | none =>
            simp only [hWx, hMapRootF] at hStep
            repeat' (first | (split at hStep) | simp at hStep)
        | some root' =>
            have hMapRoot := mapPage_of_mapPageFresh hMapRootF
            -- PR #845 review (P2), WS-BP BP7.2: a successful `mapPage` witnesses
            -- that both addresses are page-aligned (`pageMappingAligned_of_mapPage`).
            have hSW : storeThenWriteEntry rootId (.vspaceRoot root') rootId 4 (leafEntryIndex vaddr) (userPageDescriptorValue paddr perms) 0 (recordPhysicalWrites st (descriptorStore? st rootId vaddr (userPageDescriptorValue paddr perms)).toList) = .ok ((), st') := by
              simpa [hWx, hMapRootF, pageMappingAligned_of_mapPage hMapRoot] using hStep
            obtain ⟨stS, hStore, hW⟩ := storeThenWriteEntry_ok hSW
            have hWInv := storeObject_preserves_objects_invExt (recordPhysicalWrites st _) _ _ _ hObjInv hStore
            have hResW := resolveAsidRoot_writeSlotEntry_deep (by decide) hWInv hW
            rw [hResW]
            rcases resolveAsidRoot_some_implies_obj st asid rootId root hResolve with ⟨hTblRoot, hObjRoot, hAsidRoot⟩
            have hAsidPreserved : root'.asid = root.asid :=
              VSpaceRoot.mapPage_asid_eq root root' vaddr paddr perms hMapRoot
            have hObjEq : stS.objects[rootId]? = some (.vspaceRoot root') :=
              storeObject_objects_eq (recordPhysicalWrites st _) stS rootId (.vspaceRoot root') hObjInv hStore
            have hTablePost : stS.asidLookup root'.asid = some rootId :=
              by rw [storeObject_asidLookup hStore (by simpa using hObjInv)
                (SystemState.asidPoolAt?_of_kind (by simpa using hObjRoot)), hAsidPreserved, hAsidRoot]; exact hTblRoot
            have hAsidEq : root'.asid = asid := hAsidPreserved.trans hAsidRoot
            have hResolve' : resolveAsidRoot stS asid = some (rootId, root') :=
              resolveAsidRoot_of_asidLookup stS asid rootId root' (resolveAsidRoot_some_ne_invalid hResolve)
                (hAsidEq ▸ hTablePost) hObjEq hAsidEq
            exact ⟨rootId, root, root', rfl, hMapRoot, hResolve'⟩
      · have hWxF : perms.wxCompliant = false := by cases perms.wxCompliant <;> simp_all
        simp only [hWxF, Bool.not_false, ite_true] at hStep
        exact nomatch hStep

/-- After a successful `vspaceMapPage`, `resolveAsidRoot` for the same ASID
    returns the updated root. This is the composition theorem connecting
    Part C (ASID consistency) with Part A (page table modification). -/
theorem vspaceMapPage_resolveAsidRoot_agreement
    (st st' : SystemState)
    (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr)
    (perms : PagePermissions)
    (hObjInv : st.objects.invExt)
    (hStep : vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    ∃ rootId root', resolveAsidRoot st' asid = some (rootId, root') :=
  let ⟨rootId, _, root', _, _, h⟩ :=
    vspaceMapPage_resolveAsidRoot_mapped st st' asid vaddr paddr perms hObjInv hStep
  ⟨rootId, root', h⟩

/-- After a successful `vspaceUnmapPage`, `resolveAsidRoot` for the same ASID
    returns the updated root. -/
theorem vspaceUnmapPage_resolveAsidRoot_agreement
    (st st' : SystemState)
    (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (hObjInv : st.objects.invExt)
    (hStep : vspaceUnmapPage asid vaddr st = .ok ((), st')) :
    ∃ rootId root', resolveAsidRoot st' asid = some (rootId, root') :=
  let ⟨rootId, root, _, _, _, _, _, _, h⟩ := vspaceUnmapPage_ok_parts hObjInv hStep
  ⟨rootId, root.unmapPage vaddr, h⟩

-- ============================================================================
-- AK3-B.5 (A-H01 / HIGH): W^X four-layer defense composition theorem
-- ============================================================================

/-- AK3-B.5: Any successful `VSpaceRoot.mapPage` provably has W^X-compliant
    permissions. This is the propositional expression of the fact that the
    L2 (VSpaceRoot.mapPage) gate rejects W+X before mutating the HashMap. -/
theorem VSpaceRoot_mapPage_wxCompliant
    (root root' : VSpaceRoot) (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr)
    (perms : PagePermissions)
    (hMap : root.mapPage vaddr paddr perms = some root') :
    perms.wxCompliant = true := by
  unfold VSpaceRoot.mapPage at hMap
  split at hMap
  · simp at hMap  -- !wxCompliant → none, contradiction
  · rename_i hWx
    -- !(!perms.wxCompliant) → perms.wxCompliant = true
    cases h : perms.wxCompliant
    · simp [h] at hWx
    · rfl

/-- AK3-B.5 (A-H01 / HIGH): W^X is provable at the wrapper layer.
    Any successful `vspaceMapPage` transition required W+X-free permissions
    because the L0 wrapper explicitly guards on `perms.wxCompliant`. -/
theorem vspaceMapPage_wxCompliant_of_ok
    (st st' : SystemState) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions)
    (hStep : vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    perms.wxCompliant = true := by
  unfold vspaceMapPage at hStep
  cases hRes : resolveAsidRoot st asid with
  | none => simp [hRes] at hStep
  | some pair =>
    rcases pair with ⟨rootId, root₀⟩
    rw [hRes] at hStep; simp only at hStep
    split at hStep
    · simp at hStep
    · rename_i hWx
      cases h : perms.wxCompliant
      · simp [h] at hWx
      · rfl

/-- AK3-B.5 (A-H01 / HIGH): Four-layer W^X defense composition.
    `vspaceMapPage` preserves `wxExclusiveInvariant` via defense-in-depth
    across four independent gates:

    - L0 `vspaceMapPage` wrapper (`VSpace.lean:101`) — explicit wxCompliant
    - L1 `ARMv8VSpace.mapPage` backend — independent wxCompliant gate (AK3-B.3)
    - L2 `VSpaceRoot.mapPage` — rejects W+X at HashMap level (AK3-B.2)
    - L3 `fromPagePermissions` — returns `none` on W+X at HW encode (AK3-B.1)

    Each gate alone suffices to prevent a W+X mapping from entering the
    system. AK5-C adds L4 (SCTLR.WXN) at hardware-level as a fifth defense.

    Preservation delegates to the comprehensive bundle theorem; this
    statement documents the defense-in-depth architecture established by
    AK3-B. -/
theorem wxInvariant_fourLayer_defense
    (st st' : SystemState) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions)
    (hInv : vspaceInvariantBundle st)
    (hBound : paddr.toNat < 2^48)
    (hCanonical : vaddr.isCanonical)
    (hObjInv : st.objects.invExt)
    (hStep : vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    wxExclusiveInvariant st' := by
  have hBundle := vspaceMapPage_success_preserves_vspaceInvariantBundle
    st st' asid vaddr paddr perms hInv hBound hCanonical hObjInv hStep
  -- wxExclusiveInvariant is the 4th conjunct of vspaceInvariantBundle
  exact hBundle.2.2.2.1



end SeLe4n.Kernel.Architecture

