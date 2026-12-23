-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Capability.Operations
import SeLe4n.Kernel.EntryReportStack
import SeLe4n.Model.SlotExchange
import SeLe4n.Model.CapabilityFinality
import SeLe4n.Kernel.Architecture.PageTeardownClears
import SeLe4n.Kernel.Architecture.PageTableInstall
import SeLe4n.Kernel.Capability.FinalRetire
import SeLe4n.Kernel.IPC.Invariant.CancelAllFrame

/-!
# Frame finalisation — destroying a frame capability unmaps what it mapped

**WS-BP BP7.1 (`v0.36.7`).**  A `VSpaceRoot` records a physical address, not
the capability that installed it, so until this version destroying a frame
capability — by `.cspaceDelete`, or as a descendant swept by `.cspaceRevoke` —
left its mapping in place, and the thread whose address space held it kept
reading and writing a page it no longer held any authority over, until some
holder of the untyped capability reset the untyped.  In seL4 a frame capability
records its mapping (`capFMappedASID`, `capFMappedAddress`) and destroying it
finalises it (`finaliseCap` → `unmapPage`); revoking authority over memory
therefore revokes access to it.

This module is that finalisation.  `.vspaceMap` records the mapping on the
invoked frame capability (`Capability.mapping`, written by
`cspaceRecordFrameMapping`); a derivation — a copy, a mint, an IPC transfer —
does not carry it; and the two destroying arms are composites here:

* `cspaceDeleteSlotFinalising` — the delete, then the page the destroyed
  capability's record names (`slotMappedPages`, read from the slot the delete
  destroys) removed, then the object it was the final capability to finalised
  and retired (`retireFinalisedObject`: an endpoint's or a notification's
  waiters cancelled and a notification unbound, `finaliseFinalObject`, then
  `retireFinalObject`);
* `cspaceRevokeCdtFinalising` — seL4's `cteRevoke`: the source's first child
  deleted by `cspaceDeleteSlotFinalising` until it has none.

Both remove pages through `unmapLivePages`, the page teardown, so
a page is removed only while its address space still maps the address to that
frame: a record gone stale removes nothing that is not its own.  Neither
refuses after its writes: on a well-formed state (`teardownWellFormed` — every
mapping table well formed, every root resolved by its own ASID) no destroyed
capability's page survives, a theorem (`cspaceDeleteSlotFinalising_ok_unmapped`,
`cspaceRevokeCdtFinalising_ok_unmapped`) rather than a check.  Until
`v0.36.110` both decided that result afterwards and refused if it failed.

The one other way a capability can be destroyed is the destruction of the CNode
holding it; the retype of a CNode refuses while any slot holds a capability that
records a mapping (`CNode.holdsFrameMappingRecord`, `.revocationRequired`):
delete those capabilities first, which unmaps.

**Page tables (`v0.36.12`).**  A page table's install is recorded on the table
and in its root rather than on a capability, so what a destroying step owes it is
decided over the destroyed capability: a table a destroyed capability named
when that capability was **final** (read off the capability and its slot's four
derivation links before the step, `slotPageTables` over `SystemState.capIsFinal`,
seL4's `isFinalCapability`, as seL4's `finaliseCap` acts on the capability it
destroys; under the capability bundle, no other slot names the table) has lost
its last capability (`pageTablesOrphaned`), and
seL4's `finaliseCap` → `unmapPageTable` takes it out of its address space.
Until `v0.36.131` finality was a scan of every slot of every object after the
step.
`finaliseDestroyedCapabilities` is the composite both destroying arms run: it
detaches each orphaned table and every table beneath it from its root
(`detachPageTables`), removes the frame capabilities' recorded pages and the
pages that translated through the detached tables; on a well-formed state no
orphan is left in its root (`finaliseDestroyedCapabilities_ok_tables`).  The detach writes roots only; the tables it takes out
keep a stale record, which `Architecture.pageTableInstallLive` reads as
installed nowhere, and their pages, which `Architecture.pageTableMap` keeps out
of every walk by refusing a recorded table until its own unmap zeroes it
(WS-SX SX53.3 part 1, seL4's `capPTIsMapped`).  The retype of a CNode holding a capability to an installed
table is refused for the same reason as a mapping record
(`Architecture.cnodeHoldsInstalledPageTableCap`).

**The perform step (WS-ZA ZA5.3 part 4).**  A delete whose capability finalises
nothing (`capabilityFinalisesNothing`: no mapping record, not a page table) is
admitted by `cspaceDeleteAdmitted` and is the plain store write and splice
`cspaceDeletePerform`, proven equal to the finalising delete
(`cspaceDeleteSlotFinalising_of_admitted`).

**Every delete (WS-ZA ZA5.3 part 7, `v0.36.110`).**  The teardown no longer
decides its result afterwards, so nothing can refuse a finalising delete once
its CNode exists (`cspaceDeleteFinalisingAdmitted`): a delete of a frame or
page-table capability is its writes too (`cspaceDeleteFinalisingPerformAt`,
`cspaceDeleteSlotFinalising_of_slotHolder`) and runs through the checked arm
(`RefusalCarrying.ofCheckedRunRefusing`) like any other.

**Every revoke (WS-ZA ZA5.3 part 8).**  A revocation is seL4's `cteRevoke`
whatever its subtree holds: the source's first child deleted and finalised until
none is left (the delete loop, `deleteLoopK`, from its revocation head), each step a
finalising delete
(`cspaceRevokeCdtFinalising_chain`).  Its payoff is the chain's: every page a
destroyed capability recorded is not live afterwards, since each delete clears
its own page and every later one only shrinks roots
(`FinalisingDeleteChain.unmapped`).  The general revocation and its batch
teardown are retired.

**Retire on final delete (`v0.36.132`).**  seL4's `finaliseCap` acts on the
final capability, and for memory it ends the object: a delete that destroys the
final capability to a frame, a page table, an address-space root or an untyped
that records no child retires it after the teardown (`retireFinalObject`,
`Capability/FinalRetire.lean`), the object and the untyped that records it read
before the slot is emptied (`slotRetireTarget`, `slotRetireRecorder`).  The
delete fast path admits only a delete that retires nothing
(`capabilityRetiresNothing`), and every revoke retires through its deletes.

**Finalise before the retire (`v0.36.134`).**  For an endpoint seL4's
`finaliseCap` runs `cancelAllIPC`, and for a notification
`unbindMaybeNotification` then `cancelAllSignals`; the delete runs the same
(`finaliseFinalObject`, `IPC/Operations/CancelAll.lean`) before the retire, so a
busy endpoint or a busy or bound notification is emptied and then retired.  The
finalisation writes threads, endpoints and notifications only, keeping their
kinds and slots (`FinaliseFrame`, `IPC/Invariant/CancelAllFrame.lean`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================
-- §1  Is a capability's mapping still live?
-- ============================================================================

/-- **The capability's recorded mapping is still in place**: it records a
mapping, targets a frame, and the address space still maps the recorded address
to that frame.  What `.vspaceMap` refuses to overwrite — a capability maps its
frame once, as in seL4, and mapping it again takes a copy. -/
noncomputable def capabilityMappingLive (st : SystemState) (cap : Capability) : Bool :=
  match capabilityMappedPage st cap with
  | some p => mappedPageLive st p
  | none => false

/-- WS-ZA ZA5.4: `capabilityMappingLive` as compiled: the record's words and the
frame's base are matched where they are read (`mappedPageLiveWords`), so no
`MappedPage` or `Option` is built for a capability whose record has gone stale
(`capabilityMappingLive_eq_words`). -/
@[inline] def capabilityMappingLiveWords (st : SystemState) (cap : Capability) : Bool :=
  if cap.mapped then
    match cap.target with
    | .object frameId =>
      match st.getFrame? frameId with
      | some f => mappedPageLiveWords st cap.mapAsid cap.mapVaddr f.base cap.mapEpoch
      | none => false
    | _ => false
  else false

@[csimp] theorem capabilityMappingLive_eq_words :
    @capabilityMappingLive = @capabilityMappingLiveWords := by
  funext st cap
  unfold capabilityMappingLive capabilityMappingLiveWords capabilityMappedPage
  rw [Capability.mapping]
  by_cases hM : cap.mapped
  · simp only [hM, if_true]
    cases cap.target with
    | object frameId =>
      cases hF : st.getFrame? frameId with
      | none => simp [hF]
      | some f =>
        simp only [hF, Option.map_some]
        exact mappedPageLive_eq_words _ _ _ _ _
    | _ => rfl
  · simp only [hM]
    rfl

-- ============================================================================
-- §2  Page tables: destroying the last capability takes the table out
-- ============================================================================

/-- **The page table a capability names**, if it names one in `st`. -/
@[inline] def capabilityPageTable (st : SystemState) (cap : Capability) : Option SeLe4n.ObjId :=
  match cap.target with
  | .object id => if (st.getPageTable? id).isSome then some id else none
  | _ => none

/-- **The page table whose final capability `addr` holds**, at most one, read
before a destroying step empties the slot: the table the capability names, when
the capability is final (`SystemState.capIsFinal`, seL4's `isFinalCapability`,
read from the slot's four derivation links).  That is the candidate for its
page-table teardown, as seL4's `finaliseCap` acts on the capability being
destroyed when it is the last one naming its object; a table another slot still
names stays where it is, since that slot's holder can still unmap it.  Equal,
under the capability bundle, to the table when no other slot names it
(`slotPageTables_of_bundle`). -/
@[inline] def slotPageTables (st : SystemState) (addr : CSpaceAddr) : List SeLe4n.ObjId :=
  match (st.slotCapAt addr).bind (capabilityPageTable st) with
  | some id => if st.capIsFinal addr.cnode addr.slot then [id] else []
  | none => []

/-- **The page tables a destroying step orphaned**, each with the install its
root holds: a table whose **final** capability the step destroyed (`named`, read
before the step by `slotPageTables`, which reads finality off the slot's
derivation links), still installed after the step (`pageTableInstallLive`).
That is seL4's `finaliseCap` condition for a page table, and reading it off the
destroyed capabilities, not off a state before the step, is what lets the step
write the store in place.  Each table appears once, however many destroyed
capabilities named it. -/
noncomputable def pageTablesOrphaned (named : List SeLe4n.ObjId) (st : SystemState) :
    List (SeLe4n.ObjId × PageTableInstall) :=
  named.foldl (init := []) fun acc id =>
    if acc.any (·.1 == id) then acc
    else
      match st.getPageTable? id with
      | some p =>
        match p.installedIn with
        | some inst =>
          if Architecture.pageTableInstallLive st id then
            (id, inst) :: acc
          else acc
        | none => acc
      | none => acc

/-- Whether a pair of `acc` names table `id`: `acc.any (·.1 == id)` as a
first-order loop. -/
noncomputable def orphanListed (id : SeLe4n.ObjId) : List (SeLe4n.ObjId × PageTableInstall) → Bool
  | [] => false
  | p :: rest => p.1 == id || orphanListed id rest

theorem orphanListed_eq_any (id : SeLe4n.ObjId) :
    ∀ acc : List (SeLe4n.ObjId × PageTableInstall), orphanListed id acc = acc.any (·.1 == id)
  | [] => rfl
  | p :: rest => by simp [orphanListed, orphanListed_eq_any id rest]

/-- One step of `pageTablesOrphaned`'s fold. -/
noncomputable def pageTablesOrphanedStep (st : SystemState) (acc : List (SeLe4n.ObjId × PageTableInstall))
    (id : SeLe4n.ObjId) : List (SeLe4n.ObjId × PageTableInstall) :=
  if orphanListed id acc then acc
  else
    match st.getPageTable? id with
    | some p =>
      match p.installedIn with
      | some inst =>
        if Architecture.pageTableInstallLive st id then (id, inst) :: acc else acc
      | none => acc
    | none => acc

/-- `pageTablesOrphaned`'s fold as a first-order loop: no closure. -/
noncomputable def pageTablesOrphanedFrom (st : SystemState) :
    List SeLe4n.ObjId → List (SeLe4n.ObjId × PageTableInstall) →
      List (SeLe4n.ObjId × PageTableInstall)
  | [], acc => acc
  | id :: rest, acc => pageTablesOrphanedFrom st rest (pageTablesOrphanedStep st acc id)

/-- `pageTablesOrphaned` through `pageTablesOrphanedFrom`. -/
noncomputable def pageTablesOrphanedImpl (named : List SeLe4n.ObjId) (st : SystemState) :
    List (SeLe4n.ObjId × PageTableInstall) :=
  pageTablesOrphanedFrom st named []

@[csimp] theorem pageTablesOrphaned_eq_impl : @pageTablesOrphaned = @pageTablesOrphanedImpl := by
  funext named st
  unfold pageTablesOrphaned pageTablesOrphanedImpl
  suffices h : ∀ (l : List SeLe4n.ObjId) (acc : List (SeLe4n.ObjId × PageTableInstall)),
      l.foldl (fun acc id =>
        if acc.any (·.1 == id) then acc
        else
          match st.getPageTable? id with
          | some p =>
            match p.installedIn with
            | some inst =>
              if Architecture.pageTableInstallLive st id then (id, inst) :: acc else acc
            | none => acc
          | none => acc) acc = pageTablesOrphanedFrom st l acc from h named []
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons id rest ih =>
    intro acc
    simp only [List.foldl_cons, pageTablesOrphanedFrom]
    rw [ih]
    congr 1
    simp only [pageTablesOrphanedStep, orphanListed_eq_any]

/-- Every orphan is a named table, with the install its record holds. -/
theorem mem_pageTablesOrphaned {named : List SeLe4n.ObjId} {s : SystemState}
    {o : SeLe4n.ObjId × PageTableInstall} (h : o ∈ pageTablesOrphaned named s) :
    o.1 ∈ named ∧ ∃ pt, s.getPageTable? o.1 = some pt ∧ pt.installedIn = some o.2 := by
  unfold pageTablesOrphaned at h
  suffices hS : ∀ (l : List SeLe4n.ObjId) (acc : List (SeLe4n.ObjId × PageTableInstall)),
      (∀ x ∈ l, x ∈ named) →
      (∀ q ∈ acc, q.1 ∈ named ∧ ∃ pt, s.getPageTable? q.1 = some pt ∧ pt.installedIn = some q.2) →
      ∀ q ∈ l.foldl (fun acc id =>
        if acc.any (·.1 == id) then acc
        else
          match s.getPageTable? id with
          | some p =>
            match p.installedIn with
            | some inst => if Architecture.pageTableInstallLive s id then (id, inst) :: acc else acc
            | none => acc
          | none => acc) acc,
        q.1 ∈ named ∧ ∃ pt, s.getPageTable? q.1 = some pt ∧ pt.installedIn = some q.2 from
    hS named [] (fun _ hx => hx) (fun _ h => by cases h) o h
  intro l
  induction l with
  | nil => intro acc _ hA; exact hA
  | cons id rest ih =>
    intro acc hL hA
    simp only [List.foldl_cons]
    refine ih _ (fun x hx => hL x (List.mem_cons_of_mem _ hx)) ?_
    split
    · exact hA
    · split
      · next p hp =>
        split
        · next inst hi =>
          split
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨hL _ List.mem_cons_self, p, hp, hi⟩
            · exact hA q hq
          · exact hA
        · exact hA
      · exact hA

/-- **Take each orphaned table, and every table beneath it, out of its root** —
seL4's `unmapPageTable`.  Per orphan, the root is stored without the orphan's
slots, then the entry naming the orphan is cleared in its parent
(`Architecture.writeSlotEntry`: the root's top level for a level-1 table, else
the parent table's entry), as `unmapPageTable` stores the invalid entry.  The
orphan's own entries are not cleared and its record is not written: it goes
stale (`pageTableInstallLive`), as seL4's `finaliseCap` clears nothing of the
table it unmaps.  An orphan with a stale record is never installed again
(`pageTableMap` installs only a table whose record is clear), and its entries
are built afresh, every one invalid, by the untyped reset or retype that
reuses its memory.  The ledger gets the parent entry's store, the orphan's own
page's zeroing (`tablePageZero?`, a seLe4n hardening beyond seL4's
`finaliseCap`) and the ASID's invalidation, nothing for a table beneath it
(`Architecture.detachWrites`); while the root's ASID binds it, the ASID is
invalidated on every core (`Architecture.performDetachWrites`), as
`unmapPageTable`'s `invalidateTLBByASID`.  The pages beneath leave with the
table: their leaf entries are no longer reached by any walk, and the root's
proof-only translations beneath it are erased (`VSpaceRoot.withoutSubtree`),
exactly as `PageTable_Unmap` does (WS-SX words row: the leaf is the only record
of a mapping, so no per-page pass runs). -/
noncomputable def detachPageTables : List (SeLe4n.ObjId × PageTableInstall) → Kernel Unit
  | [] => fun st => .ok ((), st)
  | o :: rest => fun st =>
    match st.getVSpaceRoot? o.2.root with
    | none => detachPageTables rest st
    | some root =>
      match storeObject o.2.root (.vspaceRoot (root.withoutSubtree o.2 o.1))
          (Architecture.performDetachWrites st root o.2 o.1) with
      | .error e => .error e
      | .ok ((), st1) =>
        match Architecture.writeSlotEntry o.2.root o.2.level o.2.index 0 0 st1 with
        | .error e => .error e
        | .ok ((), st2) => detachPageTables rest st2

/-- WS-ZA ZA5.3: **the table detach, as a step that cannot fail**: a store
never refuses (`storeObject_isOk`), so the detach is its stores; the compiled
`detachPageTables` (`detachPageTables_eq_impl`). -/
noncomputable def detachPageTablesState : List (SeLe4n.ObjId × PageTableInstall) → SystemState → SystemState
  | [], st => st
  | o :: rest, st =>
    match st.getVSpaceRoot? o.2.root with
    | none => detachPageTablesState rest st
    | some root =>
      detachPageTablesState rest
        (Architecture.writeSlotEntryState o.2.root o.2.level o.2.index 0 0
          (storeObjectState o.2.root (.vspaceRoot (root.withoutSubtree o.2 o.1))
            (Architecture.performDetachWrites st root o.2 o.1)))

theorem detachPageTables_eq_ok_state :
    ∀ (os : List (SeLe4n.ObjId × PageTableInstall)) (st : SystemState),
      detachPageTables os st = .ok ((), detachPageTablesState os st)
  | [], _ => rfl
  | o :: rest, st => by
    unfold detachPageTables detachPageTablesState
    cases st.getVSpaceRoot? o.2.root with
    | none => exact detachPageTables_eq_ok_state rest st
    | some root =>
      simp only [storeObject_eq_storeObjectState, Architecture.writeSlotEntry_eq_state]
      exact detachPageTables_eq_ok_state rest _

/-- The table detach never refuses: compiled, it is `detachPageTablesState`. -/
@[inline] noncomputable def detachPageTablesImpl (os : List (SeLe4n.ObjId × PageTableInstall)) : Kernel Unit :=
  fun st => .ok ((), detachPageTablesState os st)

@[csimp] theorem detachPageTables_eq_impl : @detachPageTables = @detachPageTablesImpl := by
  funext os st
  exact detachPageTables_eq_ok_state os st

/-- **Each orphaned table is out of its root, and nothing translates through the
slot it held** — the teardown's result on a well-formed state
(`pageTablesDetached_of_teardown`). -/
noncomputable def pageTablesDetached (st : SystemState) (orphans : List (SeLe4n.ObjId × PageTableInstall)) :
    Bool :=
  orphans.all fun o =>
    match st.getVSpaceRoot? o.2.root with
    | some root =>
      !root.tables.contains (o.2.slotFor o.1) && !Architecture.pageTableInUse root o.2
    | none => true

-- ============================================================================
-- §2b  The parent-entry write keeps what the detach's proofs read
-- ============================================================================

theorem withTopEntry_asid (r : VSpaceRoot) (j : Nat) (d e : UInt64) :
    (r.withTopEntry j d e).asid = r.asid := by cases r; rfl

/-- **A write that keeps every root object and every ASID binding keeps the
VSpace bundle**: the bundle reads the roots and the bindings alone. -/
theorem vspaceInvariantBundle_of_roots_iff {st st' : SystemState}
    (hV : ∀ (oid : SeLe4n.ObjId) (r : VSpaceRoot), st'.objects[oid]? = some (KernelObject.vspaceRoot r) ↔
      st.objects[oid]? = some (KernelObject.vspaceRoot r))
    (hL : st'.asidLookup = st.asidLookup)
    (h : Architecture.vspaceInvariantBundle st) : Architecture.vspaceInvariantBundle st' := by
  obtain ⟨-, h2, h3, h4, h5, -, h7⟩ := h
  refine ⟨Architecture.vspaceAsidRootsUnique_holds _,
    fun o r a => h2 o r ((hV _ _).mp a), ⟨fun asid oid hT => ?_,
      by rw [hL]; exact h3.2.1, fun oid r a => h3.2.2 oid r ((hV _ _).mp a)⟩,
    fun o r v p q a => h4 o r v p q ((hV _ _).mp a),
    fun o r v p q a => h5 o r v p q ((hV _ _).mp a),
    Architecture.vspaceCrossAsidIsolation_holds _,
    fun o r v p q a => h7 o r v p q ((hV _ _).mp a)⟩
  obtain ⟨r, hr, ha⟩ := h3.1 asid oid (by rw [hL] at hT; exact hT)
  exact ⟨r, (hV _ _).mpr hr, ha⟩

/-- The parent-entry write binds every ASID as before: it writes no pool and
keeps the pool table. -/
theorem writeSlotEntry_asidLookup {rootId : SeLe4n.ObjId} {level index : Nat} {d e : UInt64}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (h : Architecture.writeSlotEntry rootId level index d e st = .ok ((), st')) :
    st'.asidLookup = st.asidLookup := by
  have hK := Architecture.writeSlotEntry_ghostsKept h
  exact SystemState.asidLookup_congr (SystemState.asidPoolView_congr hK.asidPools
    (hK.asidPoolObjects hInv).2)

/-- **The parent-entry write keeps the teardown's well-formedness**: a root
stored with its top level alone changed, or a table over a table. -/
theorem writeSlotEntry_preserves_teardownWellFormed {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st st' : SystemState} (hW : teardownWellFormed st)
    (h : Architecture.writeSlotEntry rootId level index d e st = .ok ((), st')) :
    teardownWellFormed st' := by
  refine ⟨Architecture.writeSlotEntry_preserves_objects_invExt hW.1 h, ?_⟩
  rcases Architecture.writeSlotEntry_cases h with hE | ⟨r, -, hR, hS⟩ | ⟨t, -, -, hT, hS⟩
  · rw [hE]; exact hW.2
  · refine Architecture.storeObject_shrunkRoot_preserves_vspaceInvariantBundle st st' rootId r _
      hW.2 hW.1 hR (withTopEntry_asid r index d e) (fun _ _ hm => ?_)
      (fun _ => ⟨fun _ _ he => ?_, fun _ hs => ?_⟩) hS
    · rwa [Architecture.mappings_withTopEntry] at hm
    · rwa [Architecture.mappingEpochs_withTopEntry] at he
    · rwa [Architecture.tables_withTopEntry] at hs
  · refine vspaceInvariantBundle_of_roots_iff (fun oid r => ?_) (writeSlotEntry_asidLookup hW.1 h) hW.2
    by_cases hk : oid = Architecture.parentSlotTable st rootId level index
    · rw [hk, storeObject_objects_eq _ _ _ _ hW.1 hS, hT]
      exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    · rw [storeObject_objects_ne _ _ _ _ _ hk hW.1 hS]

/-- **The parent-entry write only shrinks roots**: a root it stores keeps its
ASID, translations, epochs and slots. -/
theorem writeSlotEntry_vspaceRootsShrink {rootId : SeLe4n.ObjId} {level index : Nat}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (h : Architecture.writeSlotEntry rootId level index 0 0 st = .ok ((), st')) :
    vspaceRootsShrink st st' := by
  intro oid r' hr
  obtain ⟨r, hR, hEq⟩ := Architecture.writeSlotEntry_root_back hInv h hr
  refine ⟨r, hR, by rw [← hEq], fun _ _ hm => by rw [← hEq]; exact hm,
    Architecture.leafWordsFall_of_objectsFall (Architecture.objectsFall_writeSlotEntry_zero hInv h) oid,
    fun _ hs => by rw [← hEq]; exact hs, ?_⟩
  rw [writeSlotEntry_asidLookup hInv h, ← hEq]; exact id


-- ============================================================================
-- §2a  The detach and the unmap pass take the orphaned tables out
-- ============================================================================

/-- The table detach writes no ASID pool slot. -/
theorem detachPageTablesState_asidPools :
    ∀ (os : List (SeLe4n.ObjId × PageTableInstall)) (st : SystemState),
      (detachPageTablesState os st).asidPools = st.asidPools
  | [], _ => rfl
  | o :: rest, st => by
    unfold detachPageTablesState
    split
    · exact detachPageTablesState_asidPools rest st
    · next root _ =>
      exact (detachPageTablesState_asidPools rest _).trans
        ((writeSlotEntryState_asidPools _ _ _ _ _ _).trans
          ((rfl : (storeObjectState o.2.root (.vspaceRoot (root.withoutSubtree o.2 o.1))
              (Architecture.performDetachWrites st root o.2 o.1)).asidPools = _).trans
            (Architecture.performDetachWrites_asidPools _ _ _ _)))

/-- **The detach keeps the state well formed and only shrinks roots, every
table slot an orphan's root keeps afterwards is outside what that orphan
covered** — its own slot and every deeper one beneath it — **and the root keeps
no translation beneath an orphan of it** (`VSpaceRoot.withoutSubtree`). -/
theorem detachPageTablesState_wellFormed :
    ∀ (os : List (SeLe4n.ObjId × PageTableInstall)) (st : SystemState), teardownWellFormed st →
      teardownWellFormed (detachPageTablesState os st) ∧
        vspaceRootsShrink st (detachPageTablesState os st) ∧
        ∀ o ∈ os, ∀ R : VSpaceRoot,
          (detachPageTablesState os st).objects[o.2.root]? = some (.vspaceRoot R) →
          (∀ s ∈ R.tables, s ≠ o.2.slotFor o.1 ∧ o.2.coversSlot s = false) ∧
          (∀ v, Architecture.addressBeneath o.2.level o.2.index v = true → R.mappings[v]? = none)
  | [], st, hW => ⟨hW, vspaceRootsShrink.refl st, fun _ h => by cases h⟩
  | o :: rest, st, hW => by
    unfold detachPageTablesState
    cases hG : st.getVSpaceRoot? o.2.root with
    | none =>
      obtain ⟨hW2, hS2, hD2⟩ := detachPageTablesState_wellFormed rest st hW
      refine ⟨hW2, hS2, fun o' ho' R hR => ?_⟩
      rcases List.mem_cons.mp ho' with rfl | ho'
      · obtain ⟨R0, h0, -⟩ := hS2 _ R hR
        rw [(SystemState.getVSpaceRoot?_eq_some_iff st _ R0).mpr h0] at hG
        cases hG
      · exact hD2 o' ho' R hR
    | some root =>
      have hObj := (SystemState.getVSpaceRoot?_eq_some_iff st _ root).mp hG
      let root' := root.withoutSubtree o.2 o.1
      let sR := Architecture.performDetachWrites st root o.2 o.1
      let sS := storeObjectState o.2.root (.vspaceRoot root') sR
      have hWR : teardownWellFormed sR := teardownWellFormed_of_tables_eq
        (Architecture.performDetachWrites_objects _ _ _ _)
        (Architecture.performDetachWrites_asidPools _ _ _ _) hW
      have hObjR : sR.objects[o.2.root]? = some (.vspaceRoot root) := by
        rw [Architecture.performDetachWrites_objects]; exact hObj
      have hStore : storeObject o.2.root (.vspaceRoot root') sR = .ok ((), sS) :=
        storeObject_eq_storeObjectState _ _ _
      have hTab : ∀ s ∈ root'.tables, s ∈ root.tables ∧
          s ≠ o.2.slotFor o.1 ∧ o.2.coversSlot s = false := fun s hs =>
        ⟨Architecture.withoutSubtree_tables_sub hs, Architecture.withoutSubtree_tables_beneath hs⟩
      have hSub : ∀ (v : SeLe4n.VAddr) (e : SeLe4n.PAddr × PagePermissions),
          root'.mappings[v]? = some e → root.mappings[v]? = some e :=
        fun _ _ h => Architecture.withoutSubtree_mappings_sub h
      have hEp : ∀ (v : SeLe4n.VAddr) (n : UInt64),
          root'.mappingEpochs[v]? = some n → root.mappingEpochs[v]? = some n :=
        fun _ _ h => Architecture.withoutSubtree_mappingEpochs_sub h
      have hB := Architecture.storeObject_shrunkRoot_preserves_vspaceInvariantBundle
        sR sS o.2.root root root' hWR.2 hWR.1 hObjR (Architecture.withoutSubtree_asid _ _ _) hSub
        (fun _ => ⟨hEp, fun s hs => (hTab s hs).1⟩) hStore
      have hWStored : teardownWellFormed sS :=
        ⟨storeObject_preserves_objects_invExt sR sS _ _ hWR.1 hStore, hB⟩
      have hS1 : vspaceRootsShrink st sS :=
        (vspaceRootsShrink_of_pools_eq (st := st) (st' := sR)
          (Architecture.performDetachWrites_objects _ _ _ _)
          (Architecture.performDetachWrites_asidPools _ _ _ _)).trans
          (vspaceRootsShrink_of_store hWR.1 hObjR hStore (Architecture.withoutSubtree_asid _ _ _) hSub
            (Architecture.tablesFall_congr rfl
              (Architecture.tablesFall_withoutTablesBeneath root o.2 o.1))
            (fun s hs => (hTab s hs).1))
      have hObjS : sS.objects[o.2.root]? = some (.vspaceRoot root') :=
        storeObject_objects_eq sR sS _ _ hWR.1 hStore
      have hPoolsS0 : sS.asidLookup = st.asidLookup :=
        SystemState.asidLookup_congr (SystemState.asidPoolView_congr
          (by rw [storeObject_asidPools hStore]; exact Architecture.performDetachWrites_asidPools _ _ _ _)
          (((SystemState.poolsKeptFrom.storeObject_of_kind hStore hObjR rfl).trans
            (SystemState.poolsKeptFrom.of_objects_eq
              (Architecture.performDetachWrites_objects _ _ _ _))) hW.1).2)
      -- the parent entry cleared: a same-kind store of a root or a table
      let sE := Architecture.writeSlotEntryState o.2.root o.2.level o.2.index 0 0 sS
      have hEntry := Architecture.writeSlotEntry_eq_state o.2.root o.2.level o.2.index 0 0 sS
      have hWE : teardownWellFormed sE := writeSlotEntry_preserves_teardownWellFormed hWStored hEntry
      have hSE : vspaceRootsShrink sS sE := writeSlotEntry_vspaceRootsShrink hWStored.1 hEntry
      obtain ⟨hW2, hS2', hD2⟩ := detachPageTablesState_wellFormed rest sE hWE
      have hS2 := hSE.trans hS2'
      refine ⟨hW2, hS1.trans hS2, fun o' ho' R hR => ?_⟩
      rcases List.mem_cons.mp ho' with rfl | ho'
      · obtain ⟨R1, h1, -, hM1, -, hT1, -⟩ := hS2 _ R hR
        rw [hObjS] at h1
        cases h1
        refine ⟨fun s hs => (hTab s (hT1 s hs)).2, fun v hv => ?_⟩
        cases hm : R.mappings[v]? with
        | none => rfl
        | some e =>
          have := hM1 v e hm
          rw [Architecture.withoutSubtree_mappings_beneath hv] at this
          cases this
      · exact hD2 o' ho' R hR

/-- **No translation beneath an orphan survives the teardown**: the detach
erased every one in the orphan's root (`VSpaceRoot.withoutSubtree`), and the
unmap pass after it only removes. -/
theorem teardown_mapping_not_beneath (ec : Concurrency.CoreId) (st : SystemState)
    (hW : teardownWellFormed st) (orphans : List (SeLe4n.ObjId × PageTableInstall))
    (pages : List MappedPage) {o : SeLe4n.ObjId × PageTableInstall} (ho : o ∈ orphans)
    {Rf : VSpaceRoot}
    (hObjF : (unmapLivePagesState ec pages (detachPageTablesState orphans st)).objects[o.2.root]? =
      some (.vspaceRoot Rf))
    {v : SeLe4n.VAddr} {e : SeLe4n.PAddr × PagePermissions} (hGet : Rf.mappings[v]? = some e) :
    Architecture.addressBeneath o.2.level o.2.index v = false := by
  obtain ⟨hW1, -, hD1⟩ := detachPageTablesState_wellFormed orphans st hW
  obtain ⟨-, hSF, -⟩ := unmapLivePagesState_clears ec pages _ hW1
  obtain ⟨R1, h1, -, hMF, -, -, -⟩ := hSF _ Rf hObjF
  cases hB : Architecture.addressBeneath o.2.level o.2.index v
  · rfl
  · have hGet1 := hMF v e hGet
    rw [(hD1 o ho R1 h1).2 v hB] at hGet1
    cases hGet1

/-- **The teardown takes every orphaned table out**: after the detach and the
unmap pass over the destroyed capabilities' pages, no orphan's slot is in its
root and nothing translates through it — the result the finalisation decided
afterwards, and refused on, before `v0.36.110`. -/
theorem pageTablesDetached_of_teardown (ec : Concurrency.CoreId) (st : SystemState)
    (hW : teardownWellFormed st) (orphans : List (SeLe4n.ObjId × PageTableInstall))
    (pages : List MappedPage) :
    pageTablesDetached (unmapLivePagesState ec pages (detachPageTablesState orphans st))
      orphans = true := by
  obtain ⟨hW1, hS1, hD1⟩ := detachPageTablesState_wellFormed orphans st hW
  obtain ⟨hWF, hSF, hCF⟩ := unmapLivePagesState_clears ec pages _ hW1
  unfold pageTablesDetached
  rw [List.all_eq_true]
  intro o ho
  cases hG : (unmapLivePagesState ec pages (detachPageTablesState orphans st)).getVSpaceRoot?
      o.2.root with
  | none => rfl
  | some Rf =>
    simp only
    have hObjF := (SystemState.getVSpaceRoot?_eq_some_iff _ _ Rf).mp hG
    obtain ⟨R1, h1, -, -, -, hT1, -⟩ := hSF _ Rf hObjF
    have hKeep := (hD1 o ho R1 h1).1
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, ?_⟩
    · cases hc : Rf.tables.contains (o.2.slotFor o.1)
      · rfl
      · have hm : o.2.slotFor o.1 ∈ Rf.tables := List.contains_iff_mem.mp hc
        exact absurd rfl (hKeep _ (hT1 _ hm)).1
    · unfold Architecture.pageTableInUse
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨fun ⟨v, hv, hb⟩ => ?_, ?_⟩
      · obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hv
        rw [teardown_mapping_not_beneath ec st hW orphans pages ho hObjF
          (by rw [SeLe4n.GhostMap.getElem?_eq_get?]; exact he)] at hb
        cases hb
      · rw [List.any_eq_false]
        intro s hs
        simp [(hKeep s (hT1 s hs)).2]

/-- The table detach touches address translation objects only — its root
stores and its parent-entry writes — and keeps the scheduler, the machine and
the object table's invariant. -/
theorem detachPageTables_ok_frame :
    ∀ (os : List (SeLe4n.ObjId × PageTableInstall)) (st st' : SystemState),
      st.objects.invExt → detachPageTables os st = .ok ((), st') →
      st'.objects.invExt ∧ vspaceObjectOnlyWrite st st' ∧ st'.scheduler = st.scheduler ∧
        st'.machine = st.machine
  | [], st, st', hInv, h => by
      simp only [detachPageTables, Except.ok.injEq, Prod.mk.injEq, true_and] at h
      subst h
      exact ⟨hInv, vspaceObjectOnlyWrite.refl _, rfl, rfl⟩
  | o :: rest, st, st', hInv, h => by
      simp only [detachPageTables] at h
      cases hR : st.getVSpaceRoot? o.2.root with
      | none => rw [hR] at h; exact detachPageTables_ok_frame rest st st' hInv h
      | some root =>
        rw [hR] at h
        simp only at h
        cases hS : storeObject o.2.root (.vspaceRoot (root.withoutSubtree o.2 o.1))
            (Architecture.performDetachWrites st root o.2 o.1) with
        | error e => rw [hS] at h; cases h
        | ok pr =>
          obtain ⟨⟨⟩, st1⟩ := pr
          rw [hS] at h
          simp only at h
          rw [Architecture.writeSlotEntry_eq_state] at h
          simp only at h
          have hObj := (SystemState.getVSpaceRoot?_eq_some_iff st o.2.root root).mp hR
          have hInvR : (Architecture.performDetachWrites st root o.2 o.1).objects.invExt := by
            rw [Architecture.performDetachWrites_objects]; exact hInv
          have hInv1 := storeObject_preserves_objects_invExt (Architecture.performDetachWrites st root o.2 o.1) _ _ _ hInvR hS
          have hE := Architecture.writeSlotEntry_eq_state o.2.root o.2.level o.2.index 0 0 st1
          have hInvE := Architecture.writeSlotEntry_preserves_objects_invExt hInv1 hE
          obtain ⟨hI2, hW2, hS2, hM2⟩ := detachPageTables_ok_frame rest _ st' hInvE h
          refine ⟨hI2, (vspaceObjectOnlyWrite.trans (fun oid => ?_)
              (writeSlotEntry_vspaceObjectOnlyWrite hInv1 hE)).trans hW2,
            hS2.trans ((Architecture.writeSlotEntry_scheduler hE).trans
              ((storeObject_scheduler_eq (Architecture.performDetachWrites st root o.2 o.1) _ _ _ hS).trans
                (Architecture.performDetachWrites_scheduler _ _ _ _))),
            hM2.trans ((Architecture.writeSlotEntry_machine hE).trans
              ((storeObject_machine_eq (Architecture.performDetachWrites st root o.2 o.1) _ _ _ hS).trans
                (Architecture.performDetachWrites_machine _ _ _ _)))⟩
          by_cases hK : oid = o.2.root
          · subst hK
            exact Or.inr (Or.inl ⟨⟨root, hObj⟩, ⟨_, storeObject_objects_eq (Architecture.performDetachWrites st root o.2 o.1) _ _ _ hInvR hS⟩⟩)
          · exact Or.inl ((storeObject_objects_ne (Architecture.performDetachWrites st root o.2 o.1) _ _ _ _ hK hInvR hS).trans
              (by rw [Architecture.performDetachWrites_objects]))

/-- The table detach writes no scheduler and no machine state — needing none of
the object table's invariant, since a store writes neither. -/
theorem detachPageTables_ok_scheduler_machine :
    ∀ (os : List (SeLe4n.ObjId × PageTableInstall)) (st st' : SystemState),
      detachPageTables os st = .ok ((), st') →
      st'.scheduler = st.scheduler ∧ st'.machine = st.machine
  | [], st, st', h => by
      simp only [detachPageTables, Except.ok.injEq, Prod.mk.injEq, true_and] at h
      subst h; exact ⟨rfl, rfl⟩
  | o :: rest, st, st', h => by
      simp only [detachPageTables] at h
      cases hR : st.getVSpaceRoot? o.2.root with
      | none => rw [hR] at h; exact detachPageTables_ok_scheduler_machine rest st st' h
      | some root =>
        rw [hR] at h
        simp only at h
        cases hS : storeObject o.2.root (.vspaceRoot (root.withoutSubtree o.2 o.1))
            (Architecture.performDetachWrites st root o.2 o.1) with
        | error e => rw [hS] at h; cases h
        | ok pr =>
          obtain ⟨⟨⟩, st1⟩ := pr
          rw [hS] at h
          simp only at h
          rw [Architecture.writeSlotEntry_eq_state] at h
          simp only at h
          have hE := Architecture.writeSlotEntry_eq_state o.2.root o.2.level o.2.index 0 0 st1
          obtain ⟨hS2, hM2⟩ := detachPageTables_ok_scheduler_machine rest _ st' h
          exact ⟨hS2.trans ((Architecture.writeSlotEntry_scheduler hE).trans
              ((storeObject_scheduler_eq (Architecture.performDetachWrites st root o.2 o.1) _ _ _ hS).trans
                (Architecture.performDetachWrites_scheduler _ _ _ _))),
            hM2.trans ((Architecture.writeSlotEntry_machine hE).trans
              ((storeObject_machine_eq (Architecture.performDetachWrites st root o.2 o.1) _ _ _ hS).trans
                (Architecture.performDetachWrites_machine _ _ _ _)))⟩

/-- **Finalise what a destroying step destroyed**: take out the page tables it
orphaned (the pages beneath leave with each table, as seL4's
`unmapPageTable`), then remove the pages its frame capabilities recorded.  `named` is what the destroyed
capabilities named, read before the step (`slotPageTables`), `pages` what its
destroyed frame capabilities recorded.  Neither pass can refuse, so neither does
the finalisation (`finaliseDestroyedCapabilities_eq_ok_state`); on a well-formed
state no recorded page survives it and no orphaned table is left in its root
(`finaliseDestroyedCapabilities_ok_unmapped`, `_ok_tables`), as seL4's
`finaliseCap` leaves nothing to check afterwards. -/
noncomputable def finaliseDestroyedCapabilities (executingCore : Concurrency.CoreId)
    (named : List SeLe4n.ObjId) (pages : List MappedPage) : Kernel Unit :=
  fun st =>
    let orphans := pageTablesOrphaned named st
    match detachPageTables orphans st with
    | .error e => .error e
    | .ok ((), st1) => unmapLivePages executingCore pages st1

/-- **The finalisation's post-state**: the orphans and the pages beneath them are
read off the state before the detach, then the two passes run. -/
noncomputable def finaliseDestroyedCapabilitiesState (executingCore : Concurrency.CoreId)
    (named : List SeLe4n.ObjId) (pages : List MappedPage) (st : SystemState) : SystemState :=
  let orphans := pageTablesOrphaned named st
  unmapLivePagesState executingCore pages (detachPageTablesState orphans st)

/-- The finalisation never refuses: it is its post-state. -/
theorem finaliseDestroyedCapabilities_eq_ok_state (ec : Concurrency.CoreId)
    (named : List SeLe4n.ObjId) (pages : List MappedPage) (st : SystemState) :
    finaliseDestroyedCapabilities ec named pages st =
      .ok ((), finaliseDestroyedCapabilitiesState ec named pages st) := by
  unfold finaliseDestroyedCapabilities finaliseDestroyedCapabilitiesState
  simp only [detachPageTables_eq_ok_state, unmapLivePages_eq_ok_state]

/-- What a successful finalisation is: the table detach, then the page teardown. -/
theorem finaliseDestroyedCapabilities_ok (ec : Concurrency.CoreId) (named : List SeLe4n.ObjId)
    (pages : List MappedPage) (st st' : SystemState)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) :
    ∃ st1, detachPageTables (pageTablesOrphaned named st) st = .ok ((), st1) ∧
      unmapLivePages ec pages st1 =
        .ok ((), st') := by
  refine ⟨_, detachPageTables_eq_ok_state _ st, ?_⟩
  rw [finaliseDestroyedCapabilities_eq_ok_state] at h
  rw [unmapLivePages_eq_ok_state]
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  rw [← h]; rfl

/-- **The finalisation touches address translation objects only** and keeps the
scheduler and the object table's invariant. -/
theorem finaliseDestroyedCapabilities_ok_frame (ec : Concurrency.CoreId) (named : List SeLe4n.ObjId)
    (pages : List MappedPage) (st st' : SystemState) (hObjInv : st.objects.invExt)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) :
    st'.objects.invExt ∧ vspaceObjectOnlyWrite st st' ∧ st'.scheduler = st.scheduler := by
  obtain ⟨st1, hD, hF⟩ := finaliseDestroyedCapabilities_ok ec named pages st st' h
  obtain ⟨hI1, hW1, hS1, -⟩ := detachPageTables_ok_frame _ st st1 hObjInv hD
  obtain ⟨hI2, hW2, hS2⟩ := unmapLivePages_ok_frame ec _ st1 st' hI1 hF
  exact ⟨hI2, hW1.trans hW2, hS2.trans hS1⟩

/-- **The page teardown writes no ASID pool slot.** -/
theorem finaliseDestroyedCapabilities_asidPools (ec : Concurrency.CoreId) (named : List SeLe4n.ObjId)
    (pages : List MappedPage) {st st' : SystemState}
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) :
    st'.asidPools = st.asidPools := by
  rw [finaliseDestroyedCapabilities_eq_ok_state] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  unfold finaliseDestroyedCapabilitiesState
  exact (unmapLivePagesState_asidPools ec _ _).trans (detachPageTablesState_asidPools _ _)

/-- **The payoff for frames**: on a well-formed state, no page a destroyed frame
capability recorded survives the finalisation. -/
theorem finaliseDestroyedCapabilities_ok_unmapped (ec : Concurrency.CoreId) (named : List SeLe4n.ObjId)
    (pages : List MappedPage) (st st' : SystemState) (hW : teardownWellFormed st)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) :
    ∀ p ∈ pages, mappedPageLive st' p = false := by
  rw [finaliseDestroyedCapabilities_eq_ok_state] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  intro p hp
  have hW1 := (detachPageTablesState_wellFormed (pageTablesOrphaned named st) st hW).1
  exact (unmapLivePagesState_clears ec _ _ hW1).2.2 p hp

/-- **The payoff for page tables**: on a well-formed state, every table whose
last capability the step destroyed is out of its root, and nothing translates
through the slot it held — no mapping and no deeper table. -/
theorem finaliseDestroyedCapabilities_ok_tables (ec : Concurrency.CoreId) (named : List SeLe4n.ObjId)
    (pages : List MappedPage) (st st' : SystemState) (hW : teardownWellFormed st)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) :
    ∀ o ∈ pageTablesOrphaned named st, ∀ root, st'.getVSpaceRoot? o.2.root = some root →
      root.tables.contains (o.2.slotFor o.1) = false ∧
        Architecture.pageTableInUse root o.2 = false := by
  rw [finaliseDestroyedCapabilities_eq_ok_state] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  have hC := pageTablesDetached_of_teardown ec st hW (pageTablesOrphaned named st) pages
  intro o ho root hR
  have := List.all_eq_true.mp hC o ho
  unfold finaliseDestroyedCapabilitiesState at hR
  rw [hR] at this
  simpa using this

/-- **The finalisation keeps the state well formed.** -/
theorem finaliseDestroyedCapabilities_ok_wellFormed (ec : Concurrency.CoreId)
    (named : List SeLe4n.ObjId) (pages : List MappedPage) (st st' : SystemState)
    (hW : teardownWellFormed st)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) :
    teardownWellFormed st' := by
  rw [finaliseDestroyedCapabilities_eq_ok_state] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  exact (unmapLivePagesState_clears ec _ _
    (detachPageTablesState_wellFormed (pageTablesOrphaned named st) st hW).1).1

-- ============================================================================
-- §3  The finalising delete
-- ============================================================================

/-- The delete, then the teardown of what its capability named (`named`,
`pages`), then the retire of the object it was the final capability to
(`target`, `recorder`, `retireFinalisedObject`: the object finalised, then
retired), all read before the delete by
`cspaceDeleteSlotFinalising`.  Kept out of line so those reads are made before
the delete writes: the state from before the delete is then dead when the
delete runs, and its stores are made in place. -/
@[noinline] noncomputable def cspaceDeleteThenFinalise (executingCore : Concurrency.CoreId)
    (named : List SeLe4n.ObjId) (pages : List MappedPage) (target recorder : UInt64)
    (addr : CSpaceAddr) : Kernel Unit :=
  fun st =>
    match cspaceDeleteSlot addr st with
    | .error e => .error e
    | .ok ((), st1) =>
      match finaliseDestroyedCapabilities executingCore named pages st1 with
      | .error e => .error e
      | .ok ((), st2) => .ok ((), retireFinalisedObject executingCore target recorder st2)

/-- **`.cspaceDelete`: delete the capability in `addr`, then remove the mapping it
records, then retire the object it was the last capability to.**  The page and
the page table the destroyed capability names are read off its slot before the
delete (`slotMappedPages`, `slotPageTables`), and so is the object a final
capability takes with it and the untyped recording that object
(`slotRetireTarget`, `slotRetireRecorder`), as seL4's `cteDelete` decides
`isFinalCapability` before it empties the slot; the delete writes only CNodes
and the CDT, so they are still what that capability named when the teardown
runs, and nothing reads the state from before the delete once it has run. -/
noncomputable def cspaceDeleteSlotFinalising (executingCore : Concurrency.CoreId) (addr : CSpaceAddr) :
    Kernel Unit :=
  fun st =>
    cspaceDeleteThenFinalise executingCore (slotPageTables st addr)
      (slotMappedPages st addr) (slotRetireTarget st addr.cnode addr.slot)
      (slotRetireRecorder st addr.cnode addr.slot) addr st

/-- What a successful finalising delete is: the delete, then the teardown of the
page the destroyed capability recorded, then the retire. -/
theorem cspaceDeleteSlotFinalising_ok (ec : Concurrency.CoreId) (addr : CSpaceAddr)
    (st st' : SystemState) (h : cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) :
    ∃ st1 st2, cspaceDeleteSlot addr st = .ok ((), st1) ∧
      finaliseDestroyedCapabilities ec (slotPageTables st addr) (slotMappedPages st addr)
        st1 = .ok ((), st2) ∧
      st' = retireFinalisedObject ec (slotRetireTarget st addr.cnode addr.slot)
        (slotRetireRecorder st addr.cnode addr.slot) st2 := by
  unfold cspaceDeleteSlotFinalising cspaceDeleteThenFinalise at h
  cases hD : cspaceDeleteSlot addr st with
  | error e => rw [hD] at h; cases h
  | ok pr =>
    obtain ⟨u, st1⟩ := pr; cases u; rw [hD] at h
    dsimp only at h
    rw [finaliseDestroyedCapabilities_eq_ok_state] at h
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
    exact ⟨st1, _, rfl, finaliseDestroyedCapabilities_eq_ok_state _ _ _ _, h.symm⟩

/-- Two states whose objects agree off the derivation links hold the same
address-space roots: only CNodes and threads differ, and only in their slot
link words. -/
theorem vspaceRoot_iff_of_agree {st st' : SystemState}
    (h : SystemState.objectsAgreeOffDerivationLinks st' st) (oid : SeLe4n.ObjId) (r : VSpaceRoot) :
    st'.objects[oid]? = some (KernelObject.vspaceRoot r) ↔
      st.objects[oid]? = some (KernelObject.vspaceRoot r) := by
  rcases h oid with hE | ⟨cn, cn', h1, h2, -⟩ | ⟨t, t', h1, h2, -⟩
  · rw [hE]
  · rw [h1, h2]; simp
  · rw [h1, h2]; simp

/-- ...and every page table. -/
theorem pageTable_of_agree {st st' : SystemState}
    (h : SystemState.objectsAgreeOffDerivationLinks st' st) (oid : SeLe4n.ObjId)
    (p : PageTableObject) (hP : st'.objects[oid]? = some (KernelObject.pageTable p)) :
    st.objects[oid]? = some (KernelObject.pageTable p) := by
  rcases h oid with hE | ⟨cn, cn', h1, h2, -⟩ | ⟨t, t', h1, h2, -⟩
  · rw [← hE]; exact hP
  · first | (rw [h1] at hP; cases hP) | (rw [h2] at hP; cases hP)
  · first | (rw [h1] at hP; cases hP) | (rw [h2] at hP; cases hP)

/-- **A write of derivation links alone keeps the teardown's state well
formed**: it moves no address-space root and leaves the ASID table. -/
theorem teardownWellFormed_of_linkReach {st₀ st : SystemState}
    (h : SystemState.linkReach st₀ st) (hW : teardownWellFormed st₀) : teardownWellFormed st := by
  refine teardownWellFormed_of_roots_eq (h.invExt hW.1) ?_
    (vspaceRoot_iff_of_agree (h.agree hW.1)) hW
  exact SystemState.asidLookup_congr (h.asidPoolView hW.1)

/-- **The core delete keeps the teardown's state well formed**: it writes a
CNode where a CNode stands, never an address-space root or the ASID table. -/
theorem cspaceDeleteSlotCore_preserves_teardownWellFormed {addr : CSpaceAddr}
    {st st' : SystemState} (hW : teardownWellFormed st)
    (hC : cspaceDeleteSlotCore addr st = .ok ((), st')) : teardownWellFormed st' := by
  obtain ⟨o, hO, hH, hS⟩ := cspaceDeleteSlotCore_ok hC
  have hNR : ∀ r, o.removeSlotCap addr.slot ≠ .vspaceRoot r := by
    intro r h; cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.removeSlotCap]
  have hNR0 : ∀ r, o ≠ .vspaceRoot r := by
    intro r h; subst h; simp [KernelObject.holdsSlots] at hH
  refine teardownWellFormed_of_roots_eq
    (storeObject_preserves_objects_invExt st _ _ _ hW.1 hS) ?_ (fun oid r => ?_) hW
  · exact storeObject_asidLookup hS hW.1
      (SystemState.asidPoolAt?_of_kind hO (by
        cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.objectType]))
      (by cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.removeSlotCap,
        KernelObject.objectType])
  · by_cases hK : oid = addr.cnode
    · subst hK
      rw [storeObject_objects_eq st _ _ _ hW.1 hS, hO]
      simp only [Option.some.injEq]
      exact ⟨fun h => absurd h (hNR r), fun h => absurd h (hNR0 r)⟩
    · rw [storeObject_objects_ne st _ _ oid _ hK hW.1 hS]

/-- **The delete keeps the teardown's state well formed.** -/
theorem cspaceDeleteSlot_preserves_teardownWellFormed {addr : CSpaceAddr} {st st' : SystemState}
    (hW : teardownWellFormed st) (h : cspaceDeleteSlot addr st = .ok ((), st')) :
    teardownWellFormed st' := by
  obtain ⟨stC, hC, rfl⟩ := cspaceDeleteSlot_ok_decompose addr st st' h
  exact teardownWellFormed_of_linkReach (spliceDeletedCdtNode_reach stC addr)
    (teardownWellFormed_of_tables_eq (st := stC) rfl rfl
      (cspaceDeleteSlotCore_preserves_teardownWellFormed hW hC))

/-- **The payoff: no mapping the deleted capability recorded survives it.**  On
a well-formed state, if the capability in `addr` recorded a mapping of a frame,
that frame's page is not mapped at the recorded address in the post-state. -/
theorem cspaceDeleteSlotFinalising_ok_unmapped (ec : Concurrency.CoreId) (addr : CSpaceAddr)
    (st st' : SystemState) (hW : teardownWellFormed st)
    (h : cspaceDeleteSlotFinalising ec addr st = .ok ((), st'))
    (cap : Capability) (hCap : st.slotCapAt addr = some cap)
    (p : MappedPage) (hP : capabilityMappedPage st cap = some p) :
    mappedPageLive st' p = false := by
  obtain ⟨_, st2, hD, hF, rfl⟩ := cspaceDeleteSlotFinalising_ok ec addr st st' h
  have hW1 := cspaceDeleteSlot_preserves_teardownWellFormed hW hD
  have hW2 := finaliseDestroyedCapabilities_ok_wellFormed ec _ _ _ st2 hW1 hF
  refine mappedPageLive_false_of_shrink hW2
    (retireFinalisedObject_preserves_teardownWellFormed ec _ _ st2 hW2).2
    (finaliseDestroyedCapabilities_ok_unmapped ec _ _ _ st2 hW1 hF p ?_)
  simp [slotMappedPages, hCap, hP]

/-- **The finalising delete keeps the teardown's state well formed.** -/
theorem cspaceDeleteSlotFinalising_preserves_teardownWellFormed (ec : Concurrency.CoreId)
    {addr : CSpaceAddr} {st st' : SystemState} (hW : teardownWellFormed st)
    (h : cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) : teardownWellFormed st' := by
  obtain ⟨_, st2, hD, hF, rfl⟩ := cspaceDeleteSlotFinalising_ok ec addr st st' h
  exact (retireFinalisedObject_preserves_teardownWellFormed ec _ _ st2
    (finaliseDestroyedCapabilities_ok_wellFormed ec _ _ _ st2
      (cspaceDeleteSlot_preserves_teardownWellFormed hW hD) hF)).1

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **`seL4_ARM_Page_Unmap`: the frame capability in `addr` takes down the
mapping it records, and records none** (seL4's `performPageInvocationUnmap`).
The page is the capability's own record (`slotMappedPages`, read before any
write), removed only while it is still live (`unmapLivePages`: seL4's
`unmapPage` writes nothing unless the entry at the recorded address still maps
this frame), and the slot's capability then drops its record
(`cspaceClearFrameMapping`) whether or not anything was unmapped, as seL4
clears `capFMappedAddress` and `capFMappedASID` unconditionally.  No message
word is read: the address space and the address are the capability's. -/
noncomputable def vspaceUnmapFrameCap (executingCore : Concurrency.CoreId) (addr : CSpaceAddr) :
    Kernel Unit :=
  fun st =>
    match unmapLivePages executingCore (slotMappedPages st addr) st with
    | .error e => .error e
    | .ok ((), st1) => cspaceClearFrameMapping addr st1

/-- What a successful `Page_Unmap` is: the teardown of the page the capability
records, then the record's clear. -/
theorem vspaceUnmapFrameCap_cases {ec : Concurrency.CoreId} {addr : CSpaceAddr}
    {st st' : SystemState} (h : vspaceUnmapFrameCap ec addr st = .ok ((), st')) :
    ∃ st1, unmapLivePages ec (slotMappedPages st addr) st = .ok ((), st1) ∧
      cspaceClearFrameMapping addr st1 = .ok ((), st') := by
  unfold vspaceUnmapFrameCap at h
  rw [unmapLivePages_eq_ok_state] at h
  exact ⟨_, unmapLivePages_eq_ok_state _ _ _, h⟩

/-- **`Page_Unmap` keeps the object table's invariant**: root stores, then one
CNode store. -/
theorem vspaceUnmapFrameCap_objects_invExt {ec : Concurrency.CoreId} {addr : CSpaceAddr}
    {st st' : SystemState} (hI : st.objects.invExt)
    (h : vspaceUnmapFrameCap ec addr st = .ok ((), st')) : st'.objects.invExt := by
  obtain ⟨st1, hU, hC⟩ := vspaceUnmapFrameCap_cases h
  obtain ⟨hI1, -, -⟩ := unmapLivePages_ok_frame ec _ st st1 hI hU
  obtain ⟨_, _, -, -, hS⟩ := cspaceClearFrameMapping_ok_decompose addr st1 st' hC
  exact storeObject_preserves_objects_invExt _ _ _ _ hI1 hS

/-- **`Page_Unmap`'s teardown on slot `slot` of `cnode`, on the record's words**:
the capability's record and its frame's base are read in place and the one page
is unmapped if it is still live (`mappedPageLiveWords`), so no list, page record
or slot address is built (`unmapLivePagesState_slotMappedPages_eq`). -/
@[inline] def vspaceUnmapFrameCapTeardownAt (executingCore : Concurrency.CoreId)
    (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  match st.slotCapAt ⟨cnode, slot⟩ with
  | some cap =>
    match cap.mapping, cap.target with
    | some m, .object frameId =>
      match st.getFrame? frameId with
      | some f =>
        if mappedPageLiveWords st m.asid m.vaddr f.base m.epoch then
          unmapPageState executingCore m.asid m.vaddr st
        else st
      | none => st
    | _, _ => st
  | none => st

/-- The teardown of the pages a slot's capability records is the words form. -/
theorem unmapLivePagesState_slotMappedPages_eq (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) :
    unmapLivePagesState ec (slotMappedPages st ⟨cnode, slot⟩) st =
      vspaceUnmapFrameCapTeardownAt ec cnode slot st := by
  unfold vspaceUnmapFrameCapTeardownAt
  simp only [slotMappedPages]
  cases st.slotCapAt ⟨cnode, slot⟩ with
  | none => rfl
  | some c =>
    simp only [Option.bind_some, capabilityMappedPage]
    cases c.mapping with
    | none => rfl
    | some m =>
      cases c.target with
      | object fid =>
        dsimp only
        cases st.getFrame? fid with
        | none => rfl
        | some f =>
          simp only [Option.map_some, Option.toList, unmapLivePagesState, ← mappedPageLive_eq_words]
      | _ => rfl

/-- **`Page_Unmap` is its words form**: the teardown on the record's words, then
the record clear as compiled. -/
theorem vspaceUnmapFrameCap_eq_teardownAt (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) :
    vspaceUnmapFrameCap ec ⟨cnode, slot⟩ st =
      cspaceClearFrameMappingImpl ⟨cnode, slot⟩ (vspaceUnmapFrameCapTeardownAt ec cnode slot st) := by
  unfold vspaceUnmapFrameCap
  rw [unmapLivePages_eq_ok_state, cspaceClearFrameMapping_eq_impl,
    unmapLivePagesState_slotMappedPages_eq]

/-- **`Page_Unmap` admitted in place**: the slot is a CNode's and holds a
capability (the record clear's two questions, asked before the teardown).  The
teardown's root store rewrites the root where it lies, at any load, and leaves
every other object's lookup, the CNode's among them, as it was
(`vspaceUnmapFrameCapTeardownAt_objects_ne`). -/
@[inline] def vspaceUnmapFrameCapAdmittedAt (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot)
    (st : SystemState) : Bool :=
  match st.getCNode? cnode with
  | some cn => (cn.lookup slot).isSome
  | none => false

/-- **`Page_Unmap` in place**: the teardown on the record's words, then the
record dropped where the CNode lies.  Out of line, so the CNode store is
specialised to the clear and builds no closure; on an admitted state the
teardown consumes the state and the clear writes the state the teardown left,
so neither copies a table (`vspaceUnmapFrameCap_eq_performAt`). -/
@[noinline] def vspaceUnmapFrameCapPerformAt (executingCore : Concurrency.CoreId)
    (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  (vspaceUnmapFrameCapTeardownAt executingCore cnode slot st).storeCNodeWith cnode
    (·.clearMappingCells slot)

/-- **The teardown leaves every object but the root and the leaf table it
rewrites as it was**: one page's unmap stores the root
over a present key and writes its leaf table's entry, each an in-place insert
(`ObjectStore.getElem?_insert_ne_of_findsKey`), on every table. -/
theorem vspaceUnmapFrameCapTeardownAt_objects_ne (ec : Concurrency.CoreId)
    (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) (x : SeLe4n.ObjId)
    (hX : ∀ r, st.objects[x]? ≠ some (.vspaceRoot r))
    (hXT : ∀ t, st.objects[x]? ≠ some (.pageTable t)) :
    (vspaceUnmapFrameCapTeardownAt ec cnode slot st).objects[x]? = st.objects[x]? := by
  have hPage : ∀ (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr),
      (unmapPageState ec asid vaddr st).objects[x]? = st.objects[x]? := by
    intro asid vaddr
    cases hR : Architecture.resolveAsidRoot st asid with
    | none => unfold unmapPageState; rw [hR]
    | some p =>
      obtain ⟨rid, r⟩ := p
      cases hT : (vaddr.pageOffset != 0 || Architecture.leafDescriptorAt st rid vaddr == 0) with
      | true => unfold unmapPageState; rw [hR]; simp only [hT, ↓reduceIte]
      | false =>
        obtain ⟨-, hObj, -⟩ := Architecture.resolveAsidRoot_some_implies_obj st asid rid r hR
        rw [(unmapPageState_tables hR hT).1]
        have hNe : rid ≠ x := fun h => hX r (h ▸ hObj)
        have hIn := ObjectStore.findsKey_of_getElem? hObj
        have hS : (storeObjectState rid (.vspaceRoot (r.unmapPage vaddr))
            (Architecture.recordPhysicalWrites st
              (Architecture.descriptorStore? st (r.unmapPage vaddr) vaddr 0).toList)).objects
            = st.objects.insert rid (.vspaceRoot (r.unmapPage vaddr)) := by
          unfold storeObjectState storeObject; rfl
        have hS0 : (storeObjectState rid (.vspaceRoot (r.unmapPage vaddr))
            (Architecture.recordPhysicalWrites st
              (Architecture.descriptorStore? st (r.unmapPage vaddr) vaddr 0).toList)).objects[x]?
            = st.objects[x]? := by
          rw [hS]
          exact ObjectStore.getElem?_insert_ne_of_findsKey x _ hIn hNe
        rw [Architecture.writeSlotEntryState_get?_of_not_table (by decide)
          (fun t h => hXT t (hS0 ▸ h)), hS0]
  unfold vspaceUnmapFrameCapTeardownAt
  split
  · split
    · split
      · split
        · exact hPage _ _
        · rfl
      · rfl
    · rfl
  · rfl

/-- **`Page_Unmap` admitted is its in-place form**: the CNode the clear reads is
the one the teardown left where it stood, so the clear succeeds and writes the
torn-down state. -/
theorem vspaceUnmapFrameCap_eq_performAt (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState)
    (hA : vspaceUnmapFrameCapAdmittedAt cnode slot st = true) :
    cspaceClearFrameMappingImpl ⟨cnode, slot⟩ (vspaceUnmapFrameCapTeardownAt ec cnode slot st) =
      .ok ((), vspaceUnmapFrameCapPerformAt ec cnode slot st) := by
  unfold vspaceUnmapFrameCapAdmittedAt at hA
  split at hA
  · next cn hG0 =>
    have hO := (SystemState.getCNode?_eq_some_iff st cnode cn).1 hG0
    have hT := vspaceUnmapFrameCapTeardownAt_objects_ne ec cnode slot st cnode
      (fun r h => by rw [hO] at h; cases h) (fun t h => by rw [hO] at h; cases h)
    rw [hO] at hT
    have hG : (vspaceUnmapFrameCapTeardownAt ec cnode slot st).getCNode? cnode = some cn :=
      (SystemState.getCNode?_eq_some_iff _ _ _).2 hT
    obtain ⟨cap, hL⟩ := Option.isSome_iff_exists.1 hA
    unfold cspaceClearFrameMappingImpl vspaceUnmapFrameCapPerformAt
    simp only [hG, hL]
  · cases hA

/-- **A property the teardown and the record clear both keep, and that
composes, holds across a `Page_Unmap`.** -/
theorem vspaceUnmapFrameCap_closed {ec : Concurrency.CoreId} {addr : CSpaceAddr}
    {st st' : SystemState} (R : SystemState → SystemState → Prop)
    (hUnmap : ∀ s s', unmapLivePages ec (slotMappedPages st addr) s = .ok ((), s') → R s s')
    (hClear : ∀ s s', cspaceClearFrameMapping addr s = .ok ((), s') → R s s')
    (hTrans : ∀ a b c, R a b → R b c → R a c)
    (h : vspaceUnmapFrameCap ec addr st = .ok ((), st')) : R st st' := by
  obtain ⟨st1, hU, hC⟩ := vspaceUnmapFrameCap_cases h
  exact hTrans _ _ _ (hUnmap _ _ hU) (hClear _ _ hC)

/-- **The record clear keeps the teardown's state well formed**: it writes a
CNode where a CNode stands, never an address-space root or the ASID table. -/
theorem cspaceClearFrameMapping_preserves_teardownWellFormed {addr : CSpaceAddr}
    {st st' : SystemState} (hW : teardownWellFormed st)
    (h : cspaceClearFrameMapping addr st = .ok ((), st')) : teardownWellFormed st' := by
  obtain ⟨cn, cap, hC, -, hS⟩ := cspaceClearFrameMapping_ok_decompose addr st st' h
  have hO := (SystemState.getCNode?_eq_some_iff st addr.cnode cn).1 hC
  refine teardownWellFormed_of_roots_eq
    (storeObject_preserves_objects_invExt st _ _ _ hW.1 hS) ?_ (fun oid r => ?_) hW
  · exact storeObject_asidLookup hS hW.1 (SystemState.asidPoolAt?_of_kind hO)
  · by_cases hK : oid = addr.cnode
    · subst hK
      rw [storeObject_objects_eq st _ _ _ hW.1 hS, hO]
      simp
    · rw [storeObject_objects_ne st _ _ oid _ hK hW.1 hS]

/-- **A capability whose destruction finalises nothing**: it records no mapping
and names no page table, so destroying it leaves every address space as it is
(seL4's `finaliseCap` on such a capability does no work). -/
@[inline] def capabilityFinalisesNothing (st : SystemState) (cap : Capability) : Bool :=
  cap.mapping.isNone &&
    (match cap.target with
     | .object id => (st.getPageTable? id).isNone
     | _ => true)

/-- WS-ZA ZA5.3: **a finalising delete's checks**, read before any write: the
address names an object that holds slots (a CNode, a thread), and the slot's
capability, if any, finalises nothing and retires nothing
(`capabilityRetiresNothing`: it is not the final capability to a memory
object).  An admitted delete is its two writes
(`cspaceDeleteSlotFinalising_of_admitted`). -/
@[inline] def cspaceDeleteAdmitted (addr : CSpaceAddr) (st : SystemState) : Bool :=
  match st.getObject? addr.cnode with
  | some o =>
    o.holdsSlots &&
      (match o.slotCap addr.slot with
       | some cap =>
         capabilityFinalisesNothing st cap && capabilityRetiresNothing st addr.cnode addr.slot cap
       | none => true)
  | none => false

/-- The thread arm of the compiled `cspaceDeleteAdmitted`, out of line, on the
address's two words. -/
@[noinline] def threadSlotDeleteAdmitted (tcbId : SeLe4n.ObjId) (slot : SeLe4n.Slot)
    (st : SystemState) : Bool :=
  match st.getObject? tcbId with
  | some (.tcb t) =>
    match t.spaceSlotCap slot with
    | some cap => capabilityFinalisesNothing st cap && capabilityRetiresNothing st tcbId slot cap
    | none => true
  | _ => false

/-- `cspaceDeleteAdmitted` as compiled: the CNode arm inline, as before a
thread's slots joined it. -/
@[inline] def cspaceDeleteAdmittedImpl (addr : CSpaceAddr) (st : SystemState) : Bool :=
  match st.getCNode? addr.cnode with
  | some cn =>
    match cn.lookup addr.slot with
    | some cap =>
      capabilityFinalisesNothing st cap && capabilityRetiresNothing st addr.cnode addr.slot cap
    | none => true
  | none => threadSlotDeleteAdmitted addr.cnode addr.slot st

@[csimp] theorem cspaceDeleteAdmitted_eq_impl : @cspaceDeleteAdmitted = @cspaceDeleteAdmittedImpl := by
  funext addr st
  unfold cspaceDeleteAdmitted cspaceDeleteAdmittedImpl threadSlotDeleteAdmitted
  cases hO : st.objects[addr.cnode]? with
  | none => simp [SystemState.getObject?, SystemState.getCNode?, hO]
  | some o =>
    cases o <;> simp [SystemState.getObject?, SystemState.getCNode?, hO, KernelObject.holdsSlots,
      KernelObject.slotCap]

/-- WS-ZA ZA5.3: **an admitted delete's writes**: the slot emptied where its
object stands (`slotCleared`), then spliced out of the derivation tree
(`spliceDeletedCdtNode`). -/
@[inline] def cspaceDeletePerform (addr : CSpaceAddr) (st : SystemState) : SystemState :=
  spliceDeletedCdtNode (slotCleared addr st) addr

/-- A finalisation of nothing is the identity. -/
theorem finaliseDestroyedCapabilities_nil (ec : Concurrency.CoreId) (st : SystemState) :
    finaliseDestroyedCapabilities ec [] [] st = .ok ((), st) := by
  simp [finaliseDestroyedCapabilities, pageTablesOrphaned, detachPageTables, unmapLivePages]

/-- WS-ZA ZA5.3: an admitted finalising delete is its writes. -/
theorem cspaceDeleteSlotFinalising_of_admitted {ec : Concurrency.CoreId} {addr : CSpaceAddr}
    {st : SystemState} (h : cspaceDeleteAdmitted addr st = true) :
    cspaceDeleteSlotFinalising ec addr st = .ok ((), cspaceDeletePerform addr st) := by
  unfold cspaceDeleteAdmitted SystemState.getObject? at h
  cases hO : st.objects[addr.cnode]? with
  | none => rw [hO] at h; cases h
  | some o =>
    rw [hO] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hH, h⟩ := h
    have hLk : st.slotCapAt addr = o.slotCap addr.slot := SystemState.slotCapAt_of_object hO
    have hNamed : slotPageTables st addr = [] ∧ slotMappedPages st addr = [] ∧
        slotRetireTarget st addr.cnode addr.slot = 0 := by
      cases hC : o.slotCap addr.slot with
      | none =>
        refine ⟨by simp [slotPageTables, hLk, hC],
          by simp [slotMappedPages, hLk, hC], slotRetireTarget_of_empty ?_⟩
        rw [hLk, hC]
      | some cap =>
        rw [hC] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨h, hRet⟩ := h
        simp only [capabilityFinalisesNothing, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
        obtain ⟨hM, hT⟩ := h
        refine ⟨?_, ?_, (slotRetireTarget_eq_zero_iff (by rw [hLk, hC])).mpr hRet⟩
        · cases hTg : cap.target <;> simp_all [slotPageTables, capabilityPageTable]
        · simp [slotMappedPages, hLk, hC, capabilityMappedPage, hM]
    unfold cspaceDeleteSlotFinalising cspaceDeleteThenFinalise
    rw [hNamed.1, hNamed.2.1, hNamed.2.2]
    have hDel : cspaceDeleteSlot addr st = .ok ((), cspaceDeletePerform addr st) := by
      unfold cspaceDeleteSlot cspaceDeletePerform
      rw [cspaceDeleteSlotCore_eq_slotCleared hO hH]
    simp only [hDel, finaliseDestroyedCapabilities_nil, retireFinalisedObject_zero]

/-- WS-ZA ZA5.3 part 7: **a finalising delete's one check**, read before any
write: the address names an object that holds slots, a CNode or a thread.
Nothing else can refuse a finalising delete: the delete itself refuses only for
such a missing object, and the teardown never refuses
(`finaliseDestroyedCapabilities_eq_ok_state`).  The revocation loop asks it of
each child; a user's delete asks the CNode-only `cnodeInvoked` first. -/
@[inline] def cspaceDeleteFinalisingAdmitted (addr : CSpaceAddr) (st : SystemState) : Bool :=
  match st.getObject? addr.cnode with
  | some o => o.holdsSlots
  | none => false

/-- A CNode invocation's object holds slots, so its delete is admitted. -/
theorem cspaceDeleteFinalisingAdmitted_of_cnodeInvoked {addr : CSpaceAddr} {st : SystemState}
    (h : cnodeInvoked addr.cnode st = true) : cspaceDeleteFinalisingAdmitted addr st = true := by
  unfold cnodeInvoked SystemState.getCNode? at h
  unfold cspaceDeleteFinalisingAdmitted SystemState.getObject?
  cases hO : st.objects[addr.cnode]? with
  | none => rw [hO] at h; cases h
  | some o => rw [hO] at h; cases o <;> simp_all [KernelObject.holdsSlots]

/-- **A slot whose holder stands and whose plain delete is refused holds a
capability**: an empty slot's plain delete is admitted. -/
theorem slotCapAt_isSome_of_not_deleteAdmitted {addr : CSpaceAddr} {st : SystemState}
    (hA : cspaceDeleteFinalisingAdmitted addr st = true)
    (hD : cspaceDeleteAdmitted addr st = false) :
    (st.slotCapAt ⟨addr.cnode, addr.slot⟩).isSome = true := by
  unfold cspaceDeleteFinalisingAdmitted at hA
  unfold cspaceDeleteAdmitted at hD
  unfold SystemState.slotCapAt
  cases hO : st.getObject? addr.cnode with
  | none => rw [hO] at hA; cases hA
  | some o =>
    rw [hO] at hA hD
    dsimp only at hA hD ⊢
    cases hc : o.slotCap addr.slot with
    | none => rw [hc] at hD; simp [hA] at hD
    | some _ => rfl

/-- **A delete that finalises something**: what the capability in slot `slot`
of `cnode` names and records, and what it retires, is read first, then the slot
is emptied and spliced out, then the teardown of what it named, then the
retire.  Out of line, so the plain delete builds neither the slot's address nor
the lists. -/
@[noinline] noncomputable def cspaceDeleteTeardownAt (executingCore : Concurrency.CoreId)
    (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  let addr : CSpaceAddr := ⟨cnode, slot⟩
  let named := slotPageTables st addr
  let pages := slotMappedPages st addr
  let target := slotRetireTarget st cnode slot
  let recorder := recorderFor st target cnode slot
  retireFinalisedObject executingCore target recorder
    (finaliseDestroyedCapabilitiesState executingCore named pages (cspaceDeletePerform addr st))

/-- `cspaceDeletePerform` on slot `slot` of `cnode`: the dispatcher hands the
step the slot's two words, so no address record is built (WS-ZA ZA5.3 part 6). -/
def cspaceDeletePerformAt (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) :
    SystemState :=
  cspaceDeletePerform ⟨cnode, slot⟩ st

/-- WS-ZA ZA5.4: **`cspaceDeleteTeardownAt` for a frame's capability**, on the
record's words: the capability's mapping record, its frame's base and what the
delete retires are read before the delete, then the slot is emptied, then the
one page is unmapped if the capability recorded one and it is still live
(`mappedPageLiveWords`), then the frame is retired if the capability was its
last (`retireFinalisedObject`, whose finalisation does nothing to a frame).  A frame names no page table, so the table pass has
nothing to do and no list, page record or slot address is built.  A capability
to a page table is `cspaceDeleteTeardownAtTable`'s, which takes every other
capability here; for those this is `cspaceDeleteTeardownAt`
(`cspaceDeleteTeardownAt_eq_frame_of`). -/
@[noinline] def cspaceDeleteTeardownAtFrame (executingCore : Concurrency.CoreId)
    (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  match st.slotCapAt ⟨cnode, slot⟩ with
  | some cap =>
    match cap.target with
    | .object frameId =>
      match st.getFrame? frameId with
      | some f =>
        let target := slotRetireTarget st cnode slot
        let recorder := recorderFor st target cnode slot
        let st1 := cspaceDeletePerformAt cnode slot st
        retireFinalisedObject executingCore target recorder
          (match cap.mapping with
           | some m =>
             if mappedPageLiveWords st1 m.asid m.vaddr f.base m.epoch then
               unmapPageState executingCore m.asid m.vaddr st1
             else st1
           | none => st1)
      | none =>
        let target := slotRetireTarget st cnode slot
        let recorder := recorderFor st target cnode slot
        retireFinalisedObject executingCore target recorder (cspaceDeletePerformAt cnode slot st)
    | _ =>
      let target := slotRetireTarget st cnode slot
      let recorder := recorderFor st target cnode slot
      retireFinalisedObject executingCore target recorder (cspaceDeletePerformAt cnode slot st)
  | none =>
    let target := slotRetireTarget st cnode slot
    let recorder := recorderFor st target cnode slot
    retireFinalisedObject executingCore target recorder (cspaceDeletePerformAt cnode slot st)

/-- A teardown of nothing is the identity. -/
theorem finaliseDestroyedCapabilitiesState_nil (ec : Concurrency.CoreId) (st : SystemState) :
    finaliseDestroyedCapabilitiesState ec [] [] st = st := by
  simp [finaliseDestroyedCapabilitiesState, pageTablesOrphaned, detachPageTablesState,
    unmapLivePagesState]

/-- **A teardown with nothing to tear down**: when the slot's capability names
no page table and records no page, `cspaceDeleteTeardownAt` is the delete then
the retire, with no list and no slot address built. -/
theorem cspaceDeleteTeardownAt_of_nothing (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState)
    (hNamed : slotPageTables st ⟨cnode, slot⟩ = [])
    (hPages : slotMappedPages st ⟨cnode, slot⟩ = []) :
    cspaceDeleteTeardownAt ec cnode slot st =
      retireFinalisedObject ec (slotRetireTarget st cnode slot)
        (recorderFor st (slotRetireTarget st cnode slot) cnode slot)
        (cspaceDeletePerformAt cnode slot st) := by
  unfold cspaceDeleteTeardownAt
  dsimp only
  rw [hNamed, hPages, finaliseDestroyedCapabilitiesState_nil]
  rfl

/-- Whether the capability in slot `slot` of `cnode` names a page table. -/
noncomputable def slotNamesPageTable (st : SystemState) (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) : Bool :=
  match st.slotCapAt ⟨cnode, slot⟩ with
  | some cap =>
    match cap.target with
    | .object id => (st.getPageTable? id).isSome
    | _ => false
  | none => false

theorem cspaceDeleteTeardownAt_eq_frame_of (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) (hNT : slotNamesPageTable st cnode slot = false) :
    cspaceDeleteTeardownAt ec cnode slot st = cspaceDeleteTeardownAtFrame ec cnode slot st := by
  unfold cspaceDeleteTeardownAtFrame
  cases hL : st.slotCapAt ⟨cnode, slot⟩ with
  | none =>
    exact cspaceDeleteTeardownAt_of_nothing ec cnode slot st
      (by simp [slotPageTables, hL]) (by simp [slotMappedPages, hL])
  | some cap =>
    dsimp only
    cases hT : cap.target with
    | replyCap _ =>
      refine cspaceDeleteTeardownAt_of_nothing ec cnode slot st ?_ ?_
      · simp [slotPageTables, hL, capabilityPageTable, hT]
      · cases hM : cap.mapping <;> simp [slotMappedPages, hL, capabilityMappedPage, hT, hM]
    | auditTrail _ =>
      refine cspaceDeleteTeardownAt_of_nothing ec cnode slot st ?_ ?_
      · simp [slotPageTables, hL, capabilityPageTable, hT]
      · cases hM : cap.mapping <;> simp [slotMappedPages, hL, capabilityMappedPage, hT, hM]
    | schedControl _ =>
      refine cspaceDeleteTeardownAt_of_nothing ec cnode slot st ?_ ?_
      · simp [slotPageTables, hL, capabilityPageTable, hT]
      · cases hM : cap.mapping <;> simp [slotMappedPages, hL, capabilityMappedPage, hT, hM]
    | irqControl _ =>
      refine cspaceDeleteTeardownAt_of_nothing ec cnode slot st ?_ ?_
      · simp [slotPageTables, hL, capabilityPageTable, hT]
      · cases hM : cap.mapping <;> simp [slotMappedPages, hL, capabilityMappedPage, hT, hM]
    | asidControl _ =>
      refine cspaceDeleteTeardownAt_of_nothing ec cnode slot st ?_ ?_
      · simp [slotPageTables, hL, capabilityPageTable, hT]
      · cases hM : cap.mapping <;> simp [slotMappedPages, hL, capabilityMappedPage, hT, hM]
    | asidPool _ =>
      refine cspaceDeleteTeardownAt_of_nothing ec cnode slot st ?_ ?_
      · simp [slotPageTables, hL, capabilityPageTable, hT]
      · cases hM : cap.mapping <;> simp [slotMappedPages, hL, capabilityMappedPage, hT, hM]
    | serviceRegistry _ =>
      refine cspaceDeleteTeardownAt_of_nothing ec cnode slot st ?_ ?_
      · simp [slotPageTables, hL, capabilityPageTable, hT]
      · cases hM : cap.mapping <;> simp [slotMappedPages, hL, capabilityMappedPage, hT, hM]
    | irqHandler _ =>
      refine cspaceDeleteTeardownAt_of_nothing ec cnode slot st ?_ ?_
      · simp [slotPageTables, hL, capabilityPageTable, hT]
      · cases hM : cap.mapping <;> simp [slotMappedPages, hL, capabilityMappedPage, hT, hM]
    | object frameId =>
      dsimp only
      cases hF : st.getFrame? frameId with
      | none =>
        dsimp only
        cases hPT : (st.getPageTable? frameId).isSome with
        | true => simp [slotNamesPageTable, hL, hT, hPT] at hNT
        | false =>
          refine cspaceDeleteTeardownAt_of_nothing ec cnode slot st ?_ ?_
          · simp [slotPageTables, hL, capabilityPageTable, hT, hPT]
          · cases hM : cap.mapping <;>
              simp [slotMappedPages, hL, capabilityMappedPage, hT, hF, hM]
      | some f =>
        dsimp only
        have hPT : st.getPageTable? frameId = none := by
          unfold SystemState.getFrame? at hF
          unfold SystemState.getPageTable?
          cases hO : st.objects[frameId]? with
          | none => rfl
          | some o => rw [hO] at hF; cases o <;> simp_all
        have hNamed : slotPageTables st ⟨cnode, slot⟩ = [] := by
          simp [slotPageTables, hL, capabilityPageTable, hT, hPT]
        unfold cspaceDeleteTeardownAt
        dsimp only
        rw [hNamed]
        cases hM : cap.mapping with
        | none =>
          have hPages : slotMappedPages st ⟨cnode, slot⟩ = [] := by
            simp [slotMappedPages, hL, capabilityMappedPage, hM]
          rw [hPages, finaliseDestroyedCapabilitiesState_nil]
          rfl
        | some m =>
          have hPages : slotMappedPages st ⟨cnode, slot⟩ =
              [{ asid := m.asid, vaddr := m.vaddr, paddr := f.base,
                 byEpoch := true, epoch := m.epoch }] := by
            simp [slotMappedPages, hL, capabilityMappedPage, hM, hT, hF]
          rw [hPages]
          dsimp only
          simp only [finaliseDestroyedCapabilitiesState, pageTablesOrphaned, List.foldl_nil,
            detachPageTablesState,
            unmapLivePagesState, cspaceDeletePerformAt, mappedPageLive_eq_words]

-- ============================================================================
-- §4a  The detach of one installed table, written in place
-- ============================================================================

/-- **Whether the detach of `table`, installed at `(level, index)`, keeps the
root slot `s`** (`VSpaceRoot.withoutTablesBeneath`), on words, so the slot
record `PageTableInstall.slotFor` is not built.  Out of line, so a walk
branches once on its answer and a kept slot's list cell is reused. -/
@[noinline] def detachKeepsSlot (level index : UInt64) (_table : SeLe4n.ObjId) (s : PageTableSlot) :
    Bool :=
  !(s.levelWord == level && s.indexWord == index) &&
    !(level < s.levelWord &&
      (if s.levelWord - level < 8 then s.indexWord >>> ((s.levelWord - level) * 9) == index
       else index == 0))

/-- The cover test on words: a shift of a word by `9 * d` levels, `d < 8`, is
the shift of its number, and by eight levels or more it leaves nothing. -/
theorem detachCoversWord_eq (dl di lw iw : UInt64) :
    (dl < lw && (if lw - dl < 8 then iw >>> ((lw - dl) * 9) == di else di == 0)) =
      (decide (dl.toNat < lw.toNat) && iw.toNat >>> (9 * (lw.toNat - dl.toNat)) == di.toNat) := by
  have hiw := iw.toNat_lt
  by_cases h : dl.toNat < lw.toNat
  · have hlt : dl < lw := UInt64.lt_iff_toNat_lt.mpr h
    have hsub : (lw - dl).toNat = lw.toNat - dl.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    by_cases h8 : lw.toNat - dl.toNat < 8
    · have h8' : lw - dl < 8 := UInt64.lt_iff_toNat_lt.mpr (by rw [hsub]; exact h8)
      have hsh : (iw >>> ((lw - dl) * 9)).toNat = iw.toNat >>> (9 * (lw.toNat - dl.toNat)) := by
        rw [UInt64.toNat_shiftRight, UInt64.toNat_mul, hsub]
        congr 1
        have : (9 : UInt64).toNat = 9 := rfl
        rw [this]; omega
      simp only [hlt, h8', h, decide_true, Bool.true_and, ↓reduceIte]
      rw [← hsh, PageTableSlot.toNat_beq]
    · have h8' : ¬ lw - dl < 8 := fun hc => h8 (by
        have := UInt64.lt_iff_toNat_lt.mp hc; rw [hsub] at this; exact this)
      have hz : iw.toNat >>> (9 * (lw.toNat - dl.toNat)) = 0 := by
        rw [Nat.shiftRight_eq_div_pow]
        apply Nat.div_eq_of_lt
        calc iw.toNat < 2 ^ 64 := hiw
          _ ≤ 2 ^ (9 * (lw.toNat - dl.toNat)) := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [hlt, h8', h, decide_true, Bool.true_and, ↓reduceIte, hz]
      rw [show (0 : Nat) = (0 : UInt64).toNat from rfl, PageTableSlot.toNat_beq]
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm
  · have hlt : ¬ dl < lw := fun hc => h (UInt64.lt_iff_toNat_lt.mp hc)
    simp [hlt, h]

/-- The detach's keep test on words is `VSpaceRoot.withoutTablesBeneath`'s. -/
theorem detachKeepsSlot_eq (inst : PageTableInstall) (table : SeLe4n.ObjId) :
    detachKeepsSlot inst.levelWord inst.indexWord table = fun s =>
      !(s.level == inst.level && s.index == inst.index) && !inst.coversSlot s := by
  funext s
  unfold detachKeepsSlot PageTableInstall.coversSlot
  rw [detachCoversWord_eq]
  simp only [PageTableSlot.level, PageTableSlot.index, PageTableInstall.level,
    PageTableInstall.index, PageTableSlot.toNat_beq]

/-- Whether a slot the detach keeps holds a table at `(level, index)`. -/
def slotPresentKeptIn (level index dl di : UInt64) (table : SeLe4n.ObjId) :
    List PageTableSlot → Bool
  | [] => false
  | s :: rest => (detachKeepsSlot dl di table s && (s.levelWord == level && s.indexWord == index)) ||
      slotPresentKeptIn level index dl di table rest

/-- The table of the first slot the detach keeps at `(level, index)`. -/
def slotTableKeptIn (level index dl di : UInt64) (table : SeLe4n.ObjId) :
    List PageTableSlot → SeLe4n.ObjId
  | [] => ⟨0⟩
  | s :: rest =>
    if detachKeepsSlot dl di table s && (s.levelWord == level && s.indexWord == index) then s.table
    else slotTableKeptIn level index dl di table rest

theorem slotPresentKeptIn_eq (level index dl di : UInt64) (table : SeLe4n.ObjId)
    (ts : List PageTableSlot) :
    slotPresentKeptIn level index dl di table ts =
      VSpaceRoot.slotPresentIn level.toNat index.toNat (ts.filter (detachKeepsSlot dl di table)) := by
  rw [← VSpaceRoot.slotPresentInW_eq]
  induction ts with
  | nil => rfl
  | cons s rest ih =>
    simp only [slotPresentKeptIn, List.filter_cons]
    cases h : detachKeepsSlot dl di table s
    · simp [ih]
    · simp [ih, VSpaceRoot.slotPresentInW]

theorem slotTableKeptIn_eq (level index dl di : UInt64) (table : SeLe4n.ObjId)
    (ts : List PageTableSlot) :
    slotTableKeptIn level index dl di table ts =
      VSpaceRoot.slotTableIn level.toNat index.toNat (ts.filter (detachKeepsSlot dl di table)) := by
  rw [← VSpaceRoot.slotTableInW_eq]
  induction ts with
  | nil => rfl
  | cons s rest ih =>
    simp only [slotTableKeptIn, List.filter_cons]
    cases h : detachKeepsSlot dl di table s
    · simp [ih]
    · simp [ih, VSpaceRoot.slotTableInW]

/-- **The table page at `(level, index)` of the root the detach leaves**, read
off the root before it: `Architecture.tablePageAt?` of
`VSpaceRoot.withoutTablesBeneath` with the kept slots found by first-order
loops, so neither the detached root nor its slot list is built
(`tablePageAtKept_eq`). -/
@[inline] def tablePageAtKept (st : SystemState) (root : VSpaceRoot) (dl di : UInt64)
    (table : SeLe4n.ObjId) (level index : UInt64) : Option SeLe4n.PAddr :=
  if level == 0 then root.tableBase
  else if slotPresentKeptIn level index dl di table root.tables then
    (st.getPageTable? (slotTableKeptIn level index dl di table root.tables)).map (·.base)
  else none

theorem tablePageAtKept_eq (st : SystemState) (root : VSpaceRoot) (inst : PageTableInstall)
    (table : SeLe4n.ObjId) (level index : UInt64) :
    tablePageAtKept st root inst.levelWord inst.indexWord table level index =
      Architecture.tablePageAt? st (root.withoutTablesBeneath inst table) level.toNat index.toNat := by
  rw [Architecture.tablePageAt?_eq_loops]
  unfold tablePageAtKept Architecture.tablePageAtLoops VSpaceRoot.withoutTablesBeneath
  simp only [slotPresentKeptIn_eq, slotTableKeptIn_eq, detachKeepsSlot_eq]
  have h0 : (level == 0) = decide (level.toNat = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj]; rfl
  by_cases hz : level.toNat = 0 <;> simp only [h0, hz, decide_true, decide_false] <;> rfl

/-- The descriptor word the detach's parent-entry store writes, out of line, as
`Architecture.slotDescriptorWord` is. -/
@[noinline] def detachDescriptorWord (st : SystemState) (root : VSpaceRoot) (dl di : UInt64)
    (table : SeLe4n.ObjId) : UInt64 :=
  match tablePageAtKept st root dl di table dl di with
  | some base => Architecture.tableDescriptorValue base
  | none => 0

/-- **The detach's parent-entry store, recorded**, read off the root before the
detach (`recordDetachSlotStore_eq`). -/
@[inline] def recordDetachSlotStore (st : SystemState) (root : VSpaceRoot) (dl di : UInt64)
    (table : SeLe4n.ObjId) : SystemState :=
  match tablePageAtKept st root dl di table (Architecture.parentLevelWord dl) (di >>> 9) with
  | some parent =>
    st.recordPhysicalWrite (.storeTableDescriptor (Architecture.tableEntryAddressW parent di)
      (detachDescriptorWord st root dl di table))
  | none => st

theorem recordDetachSlotStore_eq (st : SystemState) (root : VSpaceRoot) (inst : PageTableInstall)
    (table : SeLe4n.ObjId) :
    recordDetachSlotStore st root inst.levelWord inst.indexWord table =
      Architecture.recordPhysicalWrites st
        (Architecture.slotStore? st (root.withoutTablesBeneath inst table) inst.level inst.index).toList := by
  unfold recordDetachSlotStore detachDescriptorWord Architecture.slotStore?
  rw [tablePageAtKept_eq, tablePageAtKept_eq, Architecture.parentLevelWord_toNat,
    Architecture.word_shiftRight_nine_toNat]
  simp only [Architecture.tableEntryAddressW_eq]
  rw [show inst.level = inst.levelWord.toNat from rfl, show inst.index = inst.indexWord.toNat from rfl]
  cases Architecture.tablePageAt? st (root.withoutTablesBeneath inst table)
    (inst.levelWord.toNat - 1) (inst.indexWord.toNat >>> 9) <;> rfl

/-- **The zeroing of the detached table's own page**, recorded in place
(`recordTablePageZero_eq`); WS-SX SX53.3 part 1: a table beneath it keeps its
page, which `Architecture.pageTableMap` keeps out of every walk until the
table's own unmap zeroes it. -/
@[inline] def recordTablePageZero (table : SeLe4n.ObjId) (st : SystemState) : SystemState :=
  match st.getPageTable? table with
  | some p => st.recordPhysicalWrite (.zeroPage p.base)
  | none => st

theorem recordTablePageZero_eq (table : SeLe4n.ObjId) (st : SystemState) :
    recordTablePageZero table st =
      Architecture.recordPhysicalWrites st (Architecture.tablePageZero? st table).toList := by
  unfold recordTablePageZero Architecture.tablePageZero?
  cases st.getPageTable? table <;> rfl

/-- WS-SX SX42.1: the walk of a root's slots `ts` for a detach or an unmap of
`table` at `(dl, di)`: the slots kept (`detachKeepsSlot`) in `kept` (reversed)
and the slots removed, the table's own and every one beneath it, in `gone`, each
moved with its own list cell, so nothing is built.  The removed slots become the
root's slot cells in transit (`VSpaceRoot.tableSlotSpare`), each then handed
back to its table (`handRootSpareCells`).  The root's other fields are `r0`'s.
Equal to the filter (`rootDetachSplitLoop_eq`). -/
def rootDetachSplitLoop (dl di : UInt64) (table : SeLe4n.ObjId) (r0 : VSpaceRoot) :
    List PageTableSlot → List PageTableSlot → List PageTableSlot → VSpaceRoot
  | kept, gone, [] => { r0 with tables := kept.reverse, tableSlotSpare := Squash.mk gone }
  | kept, gone, s :: tl =>
    if detachKeepsSlot dl di table s then
      rootDetachSplitLoop dl di table r0 (s :: kept) gone tl
    else
      rootDetachSplitLoop dl di table r0 kept (s :: gone) tl

theorem rootDetachSplitLoop_eq (dl di : UInt64) (table : SeLe4n.ObjId) (r0 : VSpaceRoot)
    (kept gone ts : List PageTableSlot) :
    rootDetachSplitLoop dl di table r0 kept gone ts =
      { r0 with tables := kept.reverse ++ ts.filter (detachKeepsSlot dl di table) } := by
  induction ts generalizing kept gone with
  | nil =>
    unfold rootDetachSplitLoop
    cases r0
    simp only [List.filter_nil, List.append_nil, VSpaceRoot.mk.injEq, true_and]
    exact Subsingleton.elim _ _
  | cons s tl ih =>
    unfold rootDetachSplitLoop
    split
    · next h => rw [ih, List.filter_cons_of_pos h]; simp
    · next h => rw [ih, List.filter_cons_of_neg h]

/-- **The root the detach leaves**, its slot list split in place, the removed
slots' cells kept in transit (`rootDetachSplitLoop`;
`rootWithoutTablesBeneathCell_eq`).  Out of line, so the root arrives
exclusive. -/
@[noinline] def rootWithoutTablesBeneathCell (dl di : UInt64) (table : SeLe4n.ObjId)
    (r : VSpaceRoot) : VSpaceRoot :=
  rootDetachSplitLoop dl di table { r with tables := [] } [] [] r.tables

theorem rootWithoutTablesBeneathCell_eq (inst : PageTableInstall) (table : SeLe4n.ObjId) :
    rootWithoutTablesBeneathCell inst.levelWord inst.indexWord table =
      (·.withoutTablesBeneath inst table) := by
  funext r
  unfold rootWithoutTablesBeneathCell VSpaceRoot.withoutTablesBeneath
  rw [rootDetachSplitLoop_eq, List.reverse_nil, List.nil_append, detachKeepsSlot_eq]

/-- WS-ZA ZA5.4: the slot cells a root holds in transit. -/
@[inline] def rootSlotSpareOf (st : SystemState) (rootId : SeLe4n.ObjId) : TableSlotCell :=
  match st.getVSpaceRoot? rootId with
  | some r => r.tableSlotSpare
  | none => Squash.mk []

/-- WS-SX SX42.1: **the hand-over of the removed tables' slot cells from the root
to the tables**, at most `fuel` of them — the identity, since neither field is
anything a theorem reads (`VSpaceRoot.with_tableSlotSpare`,
`PageTableObject.with_slotCell`).  Compiled (`handRootSpareCells_eq_impl`), one
cell at a time leaves the root for its own table (`handFirstSpareCell`), so each
table holds its cell alone and a later install of it builds nothing. -/
noncomputable def handRootSpareCells (st : SystemState) (_rootId : SeLe4n.ObjId) (_fuel : Nat) :
    SystemState :=
  st

/-- WS-SX SX42.1: a root's slot cells in transit without their first. -/
@[inline] def rootSpareDropHead (r : VSpaceRoot) : VSpaceRoot :=
  let c : TableSlotCell :=
    Quot.lift (fun l => (Squash.mk l.tail : TableSlotCell)) (fun _ _ _ => Subsingleton.elim _ _)
      r.tableSlotSpare
  { r with tableSlotSpare := c }

/-- WS-SX SX42.1: a table's slot cells cut to their first. -/
@[inline] def tableCellKeepHead (t : PageTableObject) : PageTableObject :=
  let c : TableSlotCell :=
    Quot.lift (fun l => (Squash.mk (match l with | s :: _ => s :: [] | [] => []) : TableSlotCell))
      (fun _ _ _ => Subsingleton.elim _ _) t.slotCell
  { t with slotCell := c }

/-- WS-SX SX42.1: the root's cells in transit `l`, read from the root at
`rootId`, handed whole to the first one's table; then the root's list starts at
the second and the table's is cut to the first, each in its object's slot, so
the first cell's list node is the table's alone and nothing is built. -/
def handFirstSpareCellOn (rootId : SeLe4n.ObjId) : List PageTableSlot → SystemState → SystemState
  | [], st => st
  | l@(s :: _), st =>
    let cells : TableSlotCell := Squash.mk l
    let give := SystemState.mapPageTableObject (fun t => { t with slotCell := cells })
    let st1 := st.modifyObjectInPlace s.table give
    let st2 := st1.modifyObjectInPlace rootId (SystemState.mapVSpaceRootObject rootSpareDropHead)
    st2.modifyObjectInPlace s.table (SystemState.mapPageTableObject tableCellKeepHead)

theorem handFirstSpareCellOn_id (rootId : SeLe4n.ObjId) (l : List PageTableSlot)
    (st : SystemState) : handFirstSpareCellOn rootId l st = st := by
  cases l with
  | nil => rfl
  | cons s rest =>
    unfold handFirstSpareCellOn
    dsimp only
    rw [SystemState.modifyObjectInPlace_of_id _ _ _ (by
        intro o; cases o <;> simp [SystemState.mapPageTableObject, tableCellKeepHead] <;> rfl),
      SystemState.modifyObjectInPlace_of_id _ _ _ (by
        intro o; cases o <;> simp [SystemState.mapVSpaceRootObject, rootSpareDropHead] <;> rfl),
      SystemState.modifyObjectInPlace_of_id _ _ _ (by
        intro o; cases o <;> simp [SystemState.mapPageTableObject] <;> rfl)]

/-- WS-SX SX42.1: one cell handed back: the root's cells read and handed on
(`handFirstSpareCellOn`).  Out of line, so the state arrives exclusive. -/
@[noinline] def handFirstSpareCell (rootId : SeLe4n.ObjId) (st : SystemState) : SystemState :=
  Quot.lift (fun l => handFirstSpareCellOn rootId l st)
    (fun a b _ => by dsimp only; rw [handFirstSpareCellOn_id, handFirstSpareCellOn_id])
    (rootSlotSpareOf st rootId)

theorem handFirstSpareCell_id (rootId : SeLe4n.ObjId) (st : SystemState) :
    handFirstSpareCell rootId st = st := by
  unfold handFirstSpareCell
  generalize rootSlotSpareOf st rootId = c
  induction c using Quot.ind with
  | mk l => exact handFirstSpareCellOn_id rootId l st

/-- WS-SX SX42.1: `fuel` cells handed back, one at a time; the state alone is
carried, so no cell is held beside it. -/
def handRootSpareCellsFuel (rootId : SeLe4n.ObjId) : Nat → SystemState → SystemState
  | 0, st => st
  | n + 1, st => handRootSpareCellsFuel rootId n (handFirstSpareCell rootId st)

theorem handRootSpareCellsFuel_id (rootId : SeLe4n.ObjId) (n : Nat) (st : SystemState) :
    handRootSpareCellsFuel rootId n st = st := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih => unfold handRootSpareCellsFuel; rw [ih, handFirstSpareCell_id]

/-- WS-SX SX42.1: the compiled `handRootSpareCells`. -/
def handRootSpareCellsImpl (st : SystemState) (rootId : SeLe4n.ObjId) (fuel : Nat) :
    SystemState :=
  handRootSpareCellsFuel rootId fuel st

@[csimp] theorem handRootSpareCells_eq_impl : @handRootSpareCells = @handRootSpareCellsImpl := by
  funext st rootId fuel
  exact (handRootSpareCellsFuel_id rootId fuel st).symm

/-- WS-SX SX42.1: **the root an unmap or a detach leaves, written in place**: its
slot list split, the removed slots' cells kept in transit
(`rootWithoutTablesBeneathCell`); the proof-only translations and epochs drop
the addresses beneath the table (WS-SX words row: the pages beneath leave with
the table, as seL4's `unmapPageTable`; their leaf entries are reached by no
walk).  Out of line, so the root arrives exclusive.  Equal to the
specification (`rootWithoutSubtreeCell_eq`). -/
@[noinline] def rootWithoutSubtreeCell (level index : UInt64) (table : SeLe4n.ObjId)
    (r : VSpaceRoot) : VSpaceRoot :=
  ((rootWithoutTablesBeneathCell level index table r).withMappings
    (·.filter fun v _ => !Architecture.addressBeneath level.toNat index.toNat v)).withEpochs
    (·.filter fun v _ => !Architecture.addressBeneath level.toNat index.toNat v)

theorem rootWithoutSubtreeCell_eq (inst : PageTableInstall) (table : SeLe4n.ObjId) :
    rootWithoutSubtreeCell inst.levelWord inst.indexWord table =
      (·.withoutSubtree inst table) := by
  funext r
  unfold rootWithoutSubtreeCell
  rw [show rootWithoutTablesBeneathCell inst.levelWord inst.indexWord table = _ from
    rootWithoutTablesBeneathCell_eq inst table]
  rfl

/-- WS-SX SX42.1: **the unmap of `table`, installed at `(level, index)` of the
root at `rootId`, written in place**: the parent entry's store, the table's
own page's zeroing and the ASID invalidate recorded one by one, read off the root
before it is written, the ASID's entries retired on every core's modelled view
(`Architecture.tlbInvalidateAsidBroadcast`) and every core's instruction cache
invalidated (`Architecture.detachIcacheBroadcast`), then the root rewritten in its slot
(`rootWithoutSubtreeCell`) and each removed table's slot cell handed back to it
(`handRootSpareCells`, at most as many as the root held).  Out of line, so the
state arrives exclusive.  Equal to the specification's store of the unmapped
root over its writes (`unmapTableAt_eq`); shared by `PageTable_Unmap` and the
finalising detach. -/
@[noinline] def unmapTableAt (rootId : SeLe4n.ObjId) (level index : UInt64) (table : SeLe4n.ObjId)
    (st : SystemState) : SystemState :=
  match st.getVSpaceRoot? rootId with
  | some root =>
    let fuel := root.tables.length
    -- the binding is read before the first write, so no write holds `st`
    let live := Architecture.rootAsidLive st rootId root
    let st1 := recordDetachSlotStore st root level index table
    let st2 := if live then st1.recordPhysicalWrite (.invalidateAsid root.asid) else st1
    let st3 := recordTablePageZero table st2
    let st4 := Architecture.detachIcacheBroadcast (if live then
        Architecture.tlbInvalidateAsidBroadcast st3 root.asid
      else st3)
    handRootSpareCells (st4.storeVSpaceRootWith rootId (rootWithoutSubtreeCell level index table))
      rootId fuel
  | none => st

theorem unmapTableAt_eq (inst : PageTableInstall) (table : SeLe4n.ObjId) (st : SystemState)
    (root : VSpaceRoot) (hR : st.getVSpaceRoot? inst.root = some root) :
    unmapTableAt inst.root inst.levelWord inst.indexWord table st =
      storeObjectState inst.root (.vspaceRoot (root.withoutSubtree inst table))
        (Architecture.performDetachWrites st root inst table) := by
  have hO : st.objects[inst.root]? = some (.vspaceRoot root) :=
    (SystemState.getVSpaceRoot?_eq_some_iff st inst.root root).1 hR
  have hO2 : (Architecture.performDetachWrites st root inst table).objects[inst.root]? =
      some (.vspaceRoot root) := by
    rw [Architecture.performDetachWrites_objects]
    exact hO
  unfold storeObjectState
  rw [SystemState.storeObject_vspaceRoot_eq_storeVSpaceRootWith hO2
    (fun r => r.withoutSubtree inst table)]
  dsimp only
  unfold unmapTableAt handRootSpareCells
  rw [hR]
  dsimp only
  rw [recordDetachSlotStore_eq, recordTablePageZero_eq, rootWithoutSubtreeCell_eq inst]
  unfold Architecture.performDetachWrites Architecture.detachWrites
  rw [Architecture.recordPhysicalWrites_append, Architecture.recordPhysicalWrites_append]
  by_cases hL : Architecture.rootAsidLive st inst.root root = true
  · simp only [hL, ↓reduceIte]; rfl
  · simp only [hL, Bool.false_eq_true, ↓reduceIte, Architecture.recordPhysicalWrites_nil]; rfl

/-- **The detach of `table`, installed at `(level, index)` of the root at
`rootId`, written in place**: the unmap of the table (`unmapTableAt`), then the
parent's entry cleared in its array (`Architecture.writeSlotEntryState`).  Out of
line, so the state arrives exclusive.  Equal to the specification's store of
the detached root over its writes, then the entry write (`detachTableAt_eq`). -/
@[noinline] def detachTableAt (rootId : SeLe4n.ObjId) (dl di : UInt64) (table : SeLe4n.ObjId)
    (st : SystemState) : SystemState :=
  match st.getVSpaceRoot? rootId with
  | some _ => Architecture.writeSlotEntryStateW rootId dl di 0 0 (unmapTableAt rootId dl di table st)
  | none => st

theorem detachTableAt_eq (inst : PageTableInstall) (table : SeLe4n.ObjId) (st : SystemState)
    (root : VSpaceRoot) (hR : st.getVSpaceRoot? inst.root = some root) :
    detachTableAt inst.root inst.levelWord inst.indexWord table st =
      Architecture.writeSlotEntryState inst.root inst.level inst.index 0 0
        (storeObjectState inst.root (.vspaceRoot (root.withoutSubtree inst table))
          (Architecture.performDetachWrites st root inst table)) := by
  unfold detachTableAt
  rw [hR]
  dsimp only
  rw [unmapTableAt_eq inst table st root hR, Architecture.writeSlotEntryStateW_eq]
  rfl

/-- **The finalisation of a deleted page-table capability, as compiled**: when
the table is installed and its root still holds the slot, the table and every
table beneath it leave the root in place (`detachTableAt`), the pages beneath
leaving with them, as seL4's `unmapPageTable`; no list, page record or copy of
the table is built.  In any other case the table is installed nowhere live, and
the specification changes nothing (`finaliseDestroyedCapabilitiesState_of_not_live`).
Equal to it (`finaliseInstalledTableCells_eq`). -/
def finaliseInstalledTableCells (_executingCore : Concurrency.CoreId) (tableId : SeLe4n.ObjId)
    (st : SystemState) : SystemState :=
  match st.getPageTable? tableId with
  | some p =>
    if p.installed then
      match st.getVSpaceRoot? p.installRoot with
      | some root =>
        if VSpaceRoot.slotHeldInW p.installLevel p.installIndex tableId root.tables then
          detachTableAt p.installRoot p.installLevel p.installIndex tableId st
        else st
      | none => st
    else st
  | none => st

/-- **The finalisation of a table installed nowhere live changes nothing**: the
table is no orphan, and no page is named. -/
theorem finaliseDestroyedCapabilitiesState_of_not_live (ec : Concurrency.CoreId)
    {tableId : SeLe4n.ObjId} {st : SystemState}
    (h : Architecture.pageTableInstallLive st tableId = false) :
    finaliseDestroyedCapabilitiesState ec [tableId] [] st = st := by
  unfold finaliseDestroyedCapabilitiesState
  have hO : pageTablesOrphaned [tableId] st = [] := by
    simp only [pageTablesOrphaned, List.foldl_cons, List.foldl_nil, List.any_nil,
      Bool.false_eq_true, ↓reduceIte]
    split
    · split
      · simp [h]
      · rfl
    · rfl
  simp only [hO, detachPageTablesState, unmapLivePagesState]

theorem finaliseInstalledTableCells_eq (ec : Concurrency.CoreId) (tableId : SeLe4n.ObjId)
    (st : SystemState) :
    finaliseInstalledTableCells ec tableId st = finaliseDestroyedCapabilitiesState ec [tableId] [] st := by
  unfold finaliseInstalledTableCells
  have hLoop := Architecture.pageTableInstallLive_eq_loop
  cases hP : st.getPageTable? tableId with
  | none =>
    refine (finaliseDestroyedCapabilitiesState_of_not_live ec (st := st) ?_).symm
    rw [hLoop]; unfold Architecture.pageTableInstallLiveLoop; rw [hP]
  | some p =>
    dsimp only
    cases hI : p.installed with
    | false =>
      refine (finaliseDestroyedCapabilitiesState_of_not_live ec (st := st) ?_).symm
      rw [hLoop]; unfold Architecture.pageTableInstallLiveLoop; rw [hP]
      simp [PageTableObject.installedIn, hI]
    | true =>
      simp only [↓reduceIte]
      have hIn' : p.installedIn = some ⟨p.installRoot, p.installLevel, p.installIndex⟩ := by
        simp [PageTableObject.installedIn, hI]
      cases hR : st.getVSpaceRoot? p.installRoot with
      | none =>
        refine (finaliseDestroyedCapabilitiesState_of_not_live ec (st := st) ?_).symm
        rw [hLoop]; unfold Architecture.pageTableInstallLiveLoop; rw [hP]; dsimp only
        rw [hIn']; dsimp only; rw [hR]
      | some root =>
        dsimp only
        split
        · next hHeld =>
          let inst : PageTableInstall := ⟨p.installRoot, p.installLevel, p.installIndex⟩
          have hIn : p.installedIn = some inst := by
            simp [PageTableObject.installedIn, hI, inst]
          have hLive : Architecture.pageTableInstallLive st tableId = true := by
            rw [Architecture.pageTableInstallLive_eq_loop]
            unfold Architecture.pageTableInstallLiveLoop
            rw [hP]; dsimp only; rw [hIn]; dsimp only [inst]; rw [hR]; exact hHeld
          unfold finaliseDestroyedCapabilitiesState
          have hO : pageTablesOrphaned [tableId] st = [(tableId, inst)] := by
            simp only [pageTablesOrphaned, List.foldl_cons, List.foldl_nil, List.any_nil,
              Bool.false_eq_true, ↓reduceIte, hP, hIn, hLive]
          rw [hO]
          simp only [detachPageTablesState, unmapLivePagesState]
          rw [show st.getVSpaceRoot? inst.root = some root from hR]
          exact (detachTableAt_eq inst tableId st root hR)
        · next hHeld =>
          refine (finaliseDestroyedCapabilitiesState_of_not_live ec (st := st) ?_).symm
          rw [hLoop]; unfold Architecture.pageTableInstallLiveLoop; rw [hP]; dsimp only
          rw [hIn']; dsimp only; rw [hR]; exact eq_false_of_ne_true hHeld

/-- WS-ZA ZA5.4: **`cspaceDeleteTeardownAt` for a page table's capability**, on
the slot's words: the capability names the table and records no page.  When it
is the table's final capability (`SystemState.capIsFinal`, read from the slot's
four derivation links before the delete), the slot is emptied and the table is
taken out of its root only if it is still installed there after the delete
(`pageTablesOrphaned`); a capability that is not final, or a table installed
nowhere, leaves nothing to finalise.  Then the table is retired if the
capability was its last (`retireFinalisedObject`, whose finalisation does nothing
to a page table).  No list or slot address is
built.  Any other capability takes `cspaceDeleteTeardownAtFrame`
(`cspaceDeleteTeardownAt_eq_table`). -/
@[noinline] def cspaceDeleteTeardownAtTable (executingCore : Concurrency.CoreId)
    (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  match st.slotCapAt ⟨cnode, slot⟩ with
  | some cap =>
    match cap.target with
    | .object tableId =>
      match st.getPageTable? tableId with
      | some _ =>
        let target := slotRetireTarget st cnode slot
        let recorder := recorderFor st target cnode slot
        retireFinalisedObject executingCore target recorder
          (if st.capIsFinal cnode slot then
            let st1 := cspaceDeletePerformAt cnode slot st
            if Architecture.pageTableInstallLive st1 tableId then
              finaliseInstalledTableCells executingCore tableId st1
            else st1
          else cspaceDeletePerformAt cnode slot st)
      | none => cspaceDeleteTeardownAtFrame executingCore cnode slot st
    | _ => cspaceDeleteTeardownAtFrame executingCore cnode slot st
  | none => cspaceDeleteTeardownAtFrame executingCore cnode slot st

@[csimp] theorem cspaceDeleteTeardownAt_eq_table :
    @cspaceDeleteTeardownAt = @cspaceDeleteTeardownAtTable := by
  funext ec cnode slot st
  unfold cspaceDeleteTeardownAtTable
  simp only [finaliseInstalledTableCells_eq]
  cases hL : st.slotCapAt ⟨cnode, slot⟩ with
  | none =>
    exact cspaceDeleteTeardownAt_eq_frame_of ec cnode slot st (by simp [slotNamesPageTable, hL])
  | some cap =>
    dsimp only
    cases hT : cap.target with
    | object tableId =>
      dsimp only
      cases hPT : st.getPageTable? tableId with
      | none =>
        exact cspaceDeleteTeardownAt_eq_frame_of ec cnode slot st
          (by simp [slotNamesPageTable, hL, hT, hPT])
      | some p =>
        dsimp only
        have hF : st.getFrame? tableId = none := by
          unfold SystemState.getPageTable? at hPT
          unfold SystemState.getFrame?
          cases hO : st.objects[tableId]? with
          | none => rfl
          | some o => rw [hO] at hPT; cases o <;> simp_all
        have hPages : slotMappedPages st ⟨cnode, slot⟩ = [] := by
          cases hM : cap.mapping <;> simp [slotMappedPages, hL, capabilityMappedPage, hM, hT, hF]
        unfold cspaceDeleteTeardownAt
        dsimp only
        rw [hPages]
        simp only [cspaceDeletePerformAt]
        congr 1
        cases hFin : st.capIsFinal cnode slot with
        | false =>
          have hNamed : slotPageTables st ⟨cnode, slot⟩ = [] := by
            simp [slotPageTables, hL, capabilityPageTable, hT, hPT, hFin]
          rw [hNamed]
          simp only [Bool.false_eq_true, ↓reduceIte, finaliseDestroyedCapabilitiesState,
            pageTablesOrphaned, List.foldl_nil, detachPageTablesState, unmapLivePagesState]
        | true =>
        have hNamed : slotPageTables st ⟨cnode, slot⟩ = [tableId] := by
          simp [slotPageTables, hL, capabilityPageTable, hT, hPT, hFin]
        rw [hNamed]
        simp only [↓reduceIte]
        split
        · rfl
        · next hLive =>
          unfold finaliseDestroyedCapabilitiesState
          have hO : pageTablesOrphaned [tableId] (cspaceDeletePerform ⟨cnode, slot⟩ st) = [] := by
            simp only [pageTablesOrphaned, List.foldl_cons, List.foldl_nil, List.any_nil,
              Bool.false_eq_true, ↓reduceIte]
            split
            · split
              · simp [hLive]
              · rfl
            · rfl
          simp only [hO, detachPageTablesState, unmapLivePagesState]
    | _ =>
      exact cspaceDeleteTeardownAt_eq_frame_of ec cnode slot st
        (by simp [slotNamesPageTable, hL, hT])

/-- WS-ZA ZA5.3 part 7: **an admitted finalising delete's writes**, on slot
`slot` of `cnode`: a capability that finalises nothing (`cspaceDeleteAdmitted`)
is the slot emptied and spliced out (`cspaceDeletePerformAt`) alone; otherwise
the out-of-line teardown (`cspaceDeleteTeardownAt`).  Inline, so the plain
delete's branch is the dispatcher's own check and a call of
`cspaceDeletePerformAt`, as before the teardown joined it. -/
@[inline] def cspaceDeleteFinalisingPerformAt (executingCore : Concurrency.CoreId)
    (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  if cspaceDeleteAdmitted ⟨cnode, slot⟩ st then cspaceDeletePerformAt cnode slot st
  else cspaceDeleteTeardownAt executingCore cnode slot st

/-- The delete, when its address names an object that holds slots, is the slot
emptied and spliced out. -/
theorem cspaceDeleteSlot_of_slotHolder {addr : CSpaceAddr} {st : SystemState}
    (h : cspaceDeleteFinalisingAdmitted addr st = true) :
    cspaceDeleteSlot addr st = .ok ((), cspaceDeletePerform addr st) := by
  unfold cspaceDeleteFinalisingAdmitted SystemState.getObject? at h
  cases hO : st.objects[addr.cnode]? with
  | none => rw [hO] at h; cases h
  | some o =>
    rw [hO] at h
    unfold cspaceDeleteSlot cspaceDeletePerform
    rw [cspaceDeleteSlotCore_eq_slotCleared hO h]

/-- WS-ZA ZA5.3 part 7: **an admitted finalising delete is its writes**, whatever
its capability names. -/
theorem cspaceDeleteSlotFinalising_of_slotHolder {ec : Concurrency.CoreId} {cnode : SeLe4n.ObjId}
    {slot : SeLe4n.Slot} {st : SystemState}
    (h : cspaceDeleteFinalisingAdmitted ⟨cnode, slot⟩ st = true) :
    cspaceDeleteSlotFinalising ec ⟨cnode, slot⟩ st =
      .ok ((), cspaceDeleteFinalisingPerformAt ec cnode slot st) := by
  unfold cspaceDeleteFinalisingPerformAt cspaceDeletePerformAt
  split
  · next hA => exact cspaceDeleteSlotFinalising_of_admitted hA
  · unfold cspaceDeleteSlotFinalising cspaceDeleteThenFinalise cspaceDeleteTeardownAt
    rw [cspaceDeleteSlot_of_slotHolder h]
    dsimp only
    rw [finaliseDestroyedCapabilities_eq_ok_state]
    rfl

-- Extracts no boot-time constants into the kernel image.
set_option compiler.extract_closed false in
/-- **The finalising delete as compiled**: refused where the address names no
object that holds slots, as the core delete refuses it; otherwise its writes
(`cspaceDeleteFinalisingPerformAt`), so no list or page record is built. -/
def cspaceDeleteSlotFinalisingCells (executingCore : Concurrency.CoreId) (addr : CSpaceAddr) :
    Kernel Unit :=
  fun st =>
    if cspaceDeleteFinalisingAdmitted addr st then
      .ok ((), cspaceDeleteFinalisingPerformAt executingCore addr.cnode addr.slot st)
    else .error .objectNotFound

@[csimp] theorem cspaceDeleteSlotFinalising_eq_cells :
    @cspaceDeleteSlotFinalising = @cspaceDeleteSlotFinalisingCells := by
  funext ec addr st
  unfold cspaceDeleteSlotFinalisingCells
  split
  · next h => exact cspaceDeleteSlotFinalising_of_slotHolder h
  · next h =>
    unfold cspaceDeleteSlotFinalising cspaceDeleteThenFinalise cspaceDeleteSlot cspaceDeleteSlotCore
    unfold cspaceDeleteFinalisingAdmitted at h
    cases hO : st.getObject? addr.cnode with
    | none => rfl
    | some o =>
      rw [hO] at h
      simp only [Bool.not_eq_true] at h
      simp only [h, Bool.false_eq_true, ↓reduceIte]

-- ============================================================================
-- §4  The finalising revocation
-- ============================================================================

/-- A step that keeps every address-space root it leaves, and every ASID's
binding, shrinks the roots. -/
theorem vspaceRootsShrink_of_roots {st st' : SystemState}
    (h : ∀ (oid : SeLe4n.ObjId) (r : VSpaceRoot),
      st'.objects[oid]? = some (KernelObject.vspaceRoot r) →
        st.objects[oid]? = some (KernelObject.vspaceRoot r))
    (hT : ∀ (oid : SeLe4n.ObjId) (t : PageTableObject),
      st'.objects[oid]? = some (KernelObject.pageTable t) →
        st.objects[oid]? = some (KernelObject.pageTable t))
    (hA : st'.asidLookup = st.asidLookup) :
    vspaceRootsShrink st st' :=
  have hF := Architecture.leafWordsFall_of_objectsFall
    ⟨fun oid r' hr => ⟨r', h oid r' hr, Architecture.tablesFall.refl _⟩,
      fun oid t' ht => ⟨t', hT oid t' ht, Architecture.entriesFall.refl _⟩⟩
  fun oid r' h' => ⟨r', h oid r' h', rfl, fun _ _ hm => hm, hF oid, fun _ hs => hs,
    fun hb => by rwa [hA] at hb⟩

/-- **The core delete keeps every address-space root**: it writes a CNode where
a CNode stands. -/
theorem cspaceDeleteSlotCore_shrinks {addr : CSpaceAddr} {st st' : SystemState}
    (hObjInv : st.objects.invExt) (hC : cspaceDeleteSlotCore addr st = .ok ((), st')) :
    vspaceRootsShrink st st' := by
  obtain ⟨o, hO, hH, hS⟩ := cspaceDeleteSlotCore_ok hC
  refine vspaceRootsShrink_of_roots (fun oid r hR => ?_) (fun oid t hR => ?_)
    (storeObject_asidLookup hS hObjInv
      (SystemState.asidPoolAt?_of_kind hO (by
        cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.objectType]))
      (by cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.removeSlotCap,
        KernelObject.objectType]))
  by_cases hK : oid = addr.cnode
  · subst hK
    rw [storeObject_objects_eq st _ _ _ hObjInv hS] at hR
    cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.removeSlotCap]
  · rwa [storeObject_objects_ne st _ _ oid _ hK hObjInv hS] at hR
  by_cases hK : oid = addr.cnode
  · subst hK
    rw [storeObject_objects_eq st _ _ _ hObjInv hS] at hR
    cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.removeSlotCap]
  · rwa [storeObject_objects_ne st _ _ oid _ hK hObjInv hS] at hR

/-- **The delete keeps every address-space root**: the core delete, then a write
of derivation links. -/
theorem cspaceDeleteSlot_shrinks {addr : CSpaceAddr} {st st' : SystemState}
    (hW : teardownWellFormed st) (h : cspaceDeleteSlot addr st = .ok ((), st')) :
    vspaceRootsShrink st st' := by
  obtain ⟨stC, hC, rfl⟩ := cspaceDeleteSlot_ok_decompose addr st st' h
  have hWC := cspaceDeleteSlotCore_preserves_teardownWellFormed hW hC
  have hR := (spliceDeletedCdtNode_reach stC addr).agree hWC.1
  exact (cspaceDeleteSlotCore_shrinks hW.1 hC).trans
    (vspaceRootsShrink_of_roots (fun oid r h => (vspaceRoot_iff_of_agree hR oid r).1 h)
      (fun oid t h => pageTable_of_agree hR oid t h)
      (SystemState.asidLookup_congr ((spliceDeletedCdtNode_reach stC addr).asidPoolView hWC.1)))

/-- **The finalisation only shrinks roots**: the table detach, then the unmap
pass. -/
theorem finaliseDestroyedCapabilities_shrinks (ec : Concurrency.CoreId)
    (named : List SeLe4n.ObjId) (pages : List MappedPage) (st st' : SystemState)
    (hW : teardownWellFormed st)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) :
    vspaceRootsShrink st st' := by
  rw [finaliseDestroyedCapabilities_eq_ok_state] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  obtain ⟨hW1, hS1, -⟩ := detachPageTablesState_wellFormed (pageTablesOrphaned named st) st hW
  exact hS1.trans (unmapLivePagesState_clears ec _ _ hW1).2.1

/-- **The finalising delete only shrinks roots.** -/
theorem cspaceDeleteSlotFinalising_shrinks (ec : Concurrency.CoreId) {addr : CSpaceAddr}
    {st st' : SystemState} (hW : teardownWellFormed st)
    (h : cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) : vspaceRootsShrink st st' := by
  obtain ⟨st1, st2, hD, hF, rfl⟩ := cspaceDeleteSlotFinalising_ok ec addr st st' h
  have hW1 := cspaceDeleteSlot_preserves_teardownWellFormed hW hD
  exact ((cspaceDeleteSlot_shrinks hW hD).trans
    (finaliseDestroyedCapabilities_shrinks ec _ _ st1 st2 hW1 hF)).trans
    (retireFinalisedObject_preserves_teardownWellFormed ec _ _ st2
      (finaliseDestroyedCapabilities_ok_wellFormed ec _ _ _ st2 hW1 hF)).2

/-- **Filling a slot of a slot-holding object keeps the teardown's state well
formed and every address-space root**: it writes a CNode or a thread where one
stands. -/
theorem slotFilled_teardown {s s' : SystemState} {r : SlotRef} {o : KernelObject}
    {cap : Capability} (hW : teardownWellFormed s) (hO : s.objects[r.cnode]? = some o)
    (hH : o.holdsSlots = true)
    (hS : storeObject r.cnode (o.insertSlotCap r.slot cap) s = .ok ((), s')) :
    teardownWellFormed s' ∧ vspaceRootsShrink s s' := by
  have hA : s'.asidLookup = s.asidLookup := storeObject_asidLookup hS hW.1
    (SystemState.asidPoolAt?_of_kind hO (by
      cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.objectType]))
    (by cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.insertSlotCap,
      KernelObject.objectType])
  have hNR : ∀ (x : SeLe4n.ObjId) (r' : VSpaceRoot), s'.objects[x]? = some (KernelObject.vspaceRoot r') ↔
      s.objects[x]? = some (KernelObject.vspaceRoot r') := by
    intro x r'
    by_cases hK : x = r.cnode
    · subst hK
      rw [storeObject_objects_eq s _ _ _ hW.1 hS, hO]
      cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.insertSlotCap]
    · rw [storeObject_objects_ne s _ _ x _ hK hW.1 hS]
  refine ⟨teardownWellFormed_of_roots_eq
    (storeObject_preserves_objects_invExt s _ _ _ hW.1 hS) hA hNR hW,
    vspaceRootsShrink_of_roots (fun x r' h => (hNR x r').mp h) (fun x t hR => ?_) hA⟩
  by_cases hK : x = r.cnode
  · subst hK
    rw [storeObject_objects_eq s _ _ _ hW.1 hS] at hR
    cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.insertSlotCap]
  · rwa [storeObject_objects_ne s _ _ x _ hK hW.1 hS] at hR

/-- **An exchange of two slots keeps the teardown's state well formed and every
address-space root.** -/
theorem exchangeSlots_teardown {st : SystemState} (hW : teardownWellFormed st) (a b : SlotRef) :
    teardownWellFormed (st.exchangeSlots a b) ∧ vspaceRootsShrink st (st.exchangeSlots a b) := by
  refine SystemState.exchangeSlots_closed
    (fun s => teardownWellFormed s ∧ vspaceRootsShrink st s) ?_ ?_ ?_ hW.1 a b
    ⟨hW, vspaceRootsShrink.refl st⟩
  · intro s s' r o cap _ hQ hO hH _ hS
    have h := slotFilled_teardown hQ.1 hO hH hS
    exact ⟨h.1, hQ.2.trans h.2⟩
  · intro s t hQ
    exact ⟨teardownWellFormed_of_tables_eq (st := s) rfl rfl hQ.1, hQ.2⟩
  · intro s s' hI hQ hR
    have hA := hR.agree hI
    exact ⟨teardownWellFormed_of_linkReach hR hQ.1, hQ.2.trans
      (vspaceRootsShrink_of_roots (fun oid r h => (vspaceRoot_iff_of_agree hA oid r).1 h)
        (fun oid t h => pageTable_of_agree hA oid t h)
        (SystemState.asidLookup_congr (hR.asidPoolView hI)))⟩

/-- **A run of finalising deletes, finalisations and slot exchanges**, one after
another: what seL4's `cteRevoke` and `cteDelete`'s zombie loop are made of.  A
finalisation step is the finalisation of a thread the zombie loop reaches before
it deletes the thread's space slots, and an exchange is the loop's step at an
object nested too deep to be reached in one unit (`deleteLoopK`, inside a pass):
seL4's `capSwapForDelete`, between two slots that both name an object holding
slots. -/
inductive FinalisingDeleteChain (ec : Concurrency.CoreId) : SystemState → SystemState → Prop
  | refl (st : SystemState) : FinalisingDeleteChain ec st st
  | step {s1 s2 s3 : SystemState} (c : CSpaceAddr)
      (hD : cspaceDeleteSlotFinalising ec c s1 = .ok ((), s2))
      (hRest : FinalisingDeleteChain ec s2 s3) : FinalisingDeleteChain ec s1 s3
  | finalise {s1 s3 : SystemState} (target : UInt64)
      (hRest : FinalisingDeleteChain ec (finaliseFinalObject target s1) s3) :
      FinalisingDeleteChain ec s1 s3
  | exchange {s1 s3 : SystemState} (a b : SlotRef) (hA : s1.slotNamesHolder a)
      (hB : s1.slotNamesHolder b) (hRest : FinalisingDeleteChain ec (s1.exchangeSlots a b) s3) :
      FinalisingDeleteChain ec s1 s3

/-- **A chain keeps whatever every finalising delete, every finalisation and
every exchange keeps.** -/
theorem FinalisingDeleteChain.closed {ec : Concurrency.CoreId} (Q : SystemState → Prop)
    (hStep : ∀ (c : CSpaceAddr) (s s' : SystemState), Q s →
      cspaceDeleteSlotFinalising ec c s = .ok ((), s') → Q s')
    (hFin : ∀ (target : UInt64) (s : SystemState), Q s → Q (finaliseFinalObject target s))
    (hExch : ∀ (a b : SlotRef) (s : SystemState), Q s → s.slotNamesHolder a →
      s.slotNamesHolder b → Q (s.exchangeSlots a b)) :
    ∀ {st st' : SystemState}, FinalisingDeleteChain ec st st' → Q st → Q st'
  | _, _, .refl _, h => h
  | _, _, .step c hD hRest, h =>
    FinalisingDeleteChain.closed Q hStep hFin hExch hRest (hStep c _ _ h hD)
  | _, _, .finalise d hRest, h =>
    FinalisingDeleteChain.closed Q hStep hFin hExch hRest (hFin d _ h)
  | _, _, .exchange a b hA hB hRest, h =>
    FinalisingDeleteChain.closed Q hStep hFin hExch hRest (hExch a b _ h hA hB)

/-- **Two chains run one after the other are a chain.** -/
theorem FinalisingDeleteChain.trans {ec : Concurrency.CoreId} :
    ∀ {s1 s2 s3 : SystemState}, FinalisingDeleteChain ec s1 s2 → FinalisingDeleteChain ec s2 s3 →
      FinalisingDeleteChain ec s1 s3
  | _, _, _, .refl _, h => h
  | _, _, _, .step c hD hRest, h => .step c hD (hRest.trans h)
  | _, _, _, .finalise d hRest, h => .finalise d (hRest.trans h)
  | _, _, _, .exchange a b hA hB hRest, h => .exchange a b hA hB (hRest.trans h)

/-- **A chain keeps the teardown's state well formed and only shrinks roots.** -/
theorem FinalisingDeleteChain.wellFormed {ec : Concurrency.CoreId} :
    ∀ {st st' : SystemState}, FinalisingDeleteChain ec st st' → teardownWellFormed st →
      teardownWellFormed st' ∧ vspaceRootsShrink st st'
  | _, _, .refl st, hW => ⟨hW, vspaceRootsShrink.refl st⟩
  | _, _, .step _ hD hRest, hW =>
    have hW1 := cspaceDeleteSlotFinalising_preserves_teardownWellFormed ec hW hD
    have hR := FinalisingDeleteChain.wellFormed hRest hW1
    ⟨hR.1, (cspaceDeleteSlotFinalising_shrinks ec hW hD).trans hR.2⟩
  | _, _, .finalise d hRest, hW =>
    have hF := finaliseFinalObject_preserves_teardownWellFormed d _ hW
    have hR := FinalisingDeleteChain.wellFormed hRest hF.1
    ⟨hR.1, hF.2.trans hR.2⟩
  | _, _, .exchange a b _ _ hRest, hW =>
    have hF := exchangeSlots_teardown hW a b
    have hR := FinalisingDeleteChain.wellFormed hRest hF.1
    ⟨hR.1, hF.2.trans hR.2⟩

/-- **No page a chain's delete destroyed survives the chain.**  The delete
leaves the page its capability recorded not live
(`cspaceDeleteSlotFinalising_ok_unmapped`), and every later delete only shrinks
roots, so no later step brings it back (`mappedPageLive_false_of_shrink`). -/
theorem FinalisingDeleteChain.unmapped {ec : Concurrency.CoreId} {s s2 st' : SystemState}
    {c : CSpaceAddr} (hW : teardownWellFormed s)
    (hD : cspaceDeleteSlotFinalising ec c s = .ok ((), s2))
    (hRest : FinalisingDeleteChain ec s2 st')
    (cap : Capability) (hCap : s.slotCapAt c = some cap)
    (p : MappedPage) (hP : capabilityMappedPage s cap = some p) :
    mappedPageLive st' p = false := by
  have hW2 := cspaceDeleteSlotFinalising_preserves_teardownWellFormed ec hW hD
  exact mappedPageLive_false_of_shrink hW2 (hRest.wellFormed hW2).2
    (cspaceDeleteSlotFinalising_ok_unmapped ec c s s2 hW hD cap hCap p hP)

-- ============================================================================
-- §4a  The zombie loop: the final delete of an object that holds capabilities
-- ============================================================================

/-- **The slot of `o` a final delete empties next**, as a code word (`k + 1` for
slot `k`, `0` when `o` holds no capability past `skip`), passing over the slot
whose code is `skip` (`0` passes over none): a CNode's most recently filled
occupied slot, the head of its occupancy links (`CNode.occHead`), or the one
linked after it when the head is `skip`; a thread's CSpace root slot, then its
other slots in order.  The one place the order is chosen: seL4's zombie empties
a CNode from its highest slot down, and this loop empties the most recently
filled first, the order the occupancy links give without a scan (decided by Adam
on the ZA5.4 thread, card, 2026-10-25: "list order"). -/
@[inline] def zombieNextSlot (o : KernelObject) (skip : UInt64) : UInt64 :=
  match o with
  | .cnode cn =>
    if skip != 0 && cn.occHead == skip then SlotOccupancy.nextAt cn.occ (cn.occHead - 1)
    else cn.occHead
  | .tcb t =>
    if t.cspaceRootCap.isSome && skip != 1 then 1
    else if t.vspaceRootCap.isSome && skip != 2 then 2
    else if t.ipcBufferCap.isSome && skip != 3 then 3
    else if t.faultHandlerCap.isSome && skip != 4 then 4 else 0
  | _ => 0

/-- **Whether a thread the loop reaches is finalised**: its own record quiescent
but for its space slots (`threadLinksQuiescent`) and held by no core, so its
space slots are what is left to delete. -/
@[inline] def zombieThreadFinalised (st : SystemState) (t : TCB) : Bool :=
  threadLinksQuiescent t && !threadHeldOnSomeCore st t.tid

/-- The code of slot `slot` of `cnode` inside the object `x`: passed over when
the loop empties `x` because that slot names it, so an object that holds its own
last capability loses that capability last.  The last slot's code wraps to `0`,
which passes over none: no object holds a slot of that code. -/
@[inline] def zombieSkip (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (x : SeLe4n.ObjId) : UInt64 :=
  if x == cnode then slot.word + 1 else 0

/-- **What the delete loop finds at a slot**: a leaf, a thread to finalise, or an
object to empty. -/
inductive ZombieClass
  /-- One finalising delete empties the slot: its capability is not final, or
  what it names holds no other capability. -/
  | leaf
  /-- Its final capability names a thread not yet finalised. -/
  | thread
  /-- Its final capability names an object that holds another capability. -/
  | holder
  deriving DecidableEq

/-- **What the delete loop finds at slot `slot` of `cnode`** (`ZombieClass`).
The object's own slot `slot` is passed over when it is the object named. -/
@[inline] def zombieSlotClass (st : SystemState) (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) :
    ZombieClass :=
  let d := slotRetireTarget st cnode slot
  if d = 0 then .leaf
  else
    let x := (⟨d⟩ : SeLe4n.ObjId)
    match st.getObject? x with
    | some o =>
      if zombieNextSlot o (zombieSkip cnode slot x) = 0 then .leaf
      else
        match o with
        | .tcb t => if zombieThreadFinalised st t then .holder else .thread
        | _ => .holder
    | none => .leaf

/-- **The slot the loop empties next in the object `x` slot `slot` of `cnode`
names**, read where `zombieSlotClass` found one. -/
@[inline] def zombieChildSlot (st : SystemState) (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot)
    (x : SeLe4n.ObjId) : SeLe4n.Slot :=
  match st.getObject? x with
  | some o => ⟨zombieNextSlot o (zombieSkip cnode slot x) - 1⟩
  | none => ⟨0⟩

/-- **One finalising delete of slot `slot` of `cnode`**, when an object holding
slots stands there (`cspaceDeleteFinalisingAdmitted`); nothing otherwise. -/
@[inline] def zombieDeleteSlot (executingCore : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  if cspaceDeleteFinalisingAdmitted ⟨cnode, slot⟩ st then
    cspaceDeleteFinalisingPerformAt executingCore cnode slot st
  else st

/-- **The unit at a slot naming a thread not yet finalised**: seL4's `finaliseCap`
on the thread, before its Zombie's slots are emptied.  A thread the finalisation
leaves unfinalised, which no reachable state has, would be deleted in the same
unit, so every unit makes progress (`deleteUnit_lower`). -/
@[noinline] def zombieFinaliseSlot (executingCore : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  let st1 := finaliseFinalObject (slotRetireTarget st cnode slot) st
  if zombieSlotClass st1 cnode slot = .holder then st1
  else zombieDeleteSlot executingCore cnode slot st1

-- ============================================================================
-- §5a  seL4's preemption points: the delete loop, one bounded unit a turn
-- ============================================================================

/-- **How many objects one unit of the delete loop may go down through**: the
nesting it empties completely.  A deeper object is brought up by slot exchanges
(`deleteUnitAt`), as seL4 brings up any nested one. -/
noncomputable def deleteDescentLimit : UInt64 := 8

/-- **One unit of the delete loop, at slot `slot` of `cnode`, whose class is
`cls`**, with `depth` objects left to go down through.  At a leaf the slot is
deleted; at a thread the thread is finalised; at an object holding a capability
the unit goes down to that capability's slot, and when that slot itself names an
object to empty or finalise and `depth` is spent, the two slots exchange
capabilities (`SystemState.exchangeSlots`, seL4's `capSwapForDelete`): the inner
object then holds its own last capability, and what it held is one object closer
to the top.  At most `depth` slots are read and one is written, so a unit's cost
does not depend on what the caller built. -/
def deleteUnitAt (ec : Concurrency.CoreId) (depth : UInt64) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (cls : ZombieClass) (st : SystemState) : SystemState :=
  match cls with
  | .leaf => zombieDeleteSlot ec cnode slot st
  | .thread => zombieFinaliseSlot ec cnode slot st
  | .holder =>
    let x := (⟨slotRetireTarget st cnode slot⟩ : SeLe4n.ObjId)
    let s := zombieChildSlot st cnode slot x
    let c := zombieSlotClass st x s
    if c = .leaf then zombieDeleteSlot ec x s st
    else if _hd : depth = 0 then st.exchangeSlots ⟨cnode, slot⟩ ⟨x, s⟩
    else deleteUnitAt ec (depth - 1) x s c st
  termination_by depth.toNat
  decreasing_by
    have h0 : depth.toNat ≠ 0 := fun h => _hd (UInt64.toNat_inj.mp h)
    have h1 : (1 : UInt64) ≤ depth := by
      rw [UInt64.le_iff_toNat_le]; exact Nat.one_le_iff_ne_zero.mpr h0
    rw [UInt64.toNat_sub_of_le _ _ h1]
    show depth.toNat - 1 < depth.toNat
    omega

/-- **One unit of the delete loop, at its goal's slot**: a capability that
finalises and retires nothing is emptied and spliced out
(`cspaceDeletePerformAt`); any other is worked on from the slot down
(`deleteUnitAt`, `deleteDescentLimit`). -/
@[noinline] def deleteUnit (ec : Concurrency.CoreId) (zc : SeLe4n.ObjId) (zs : SeLe4n.Slot)
    (st : SystemState) : SystemState :=
  if cspaceDeleteAdmitted ⟨zc, zs⟩ st then cspaceDeletePerformAt zc zs st
  else deleteUnitAt ec 8 zc zs (zombieSlotClass st zc zs) st

/-- WS-SX SX53.3 part 2: **seL4's `CONFIG_MAX_NUM_WORK_UNITS_PER_PREEMPTION`**:
the units a delete call runs before it stops and restarts (D91: whether or not
an interrupt is pending). -/
noncomputable def deleteWorkUnitLimit : UInt64 := 100

theorem deleteWorkUnitLimit_eq : deleteWorkUnitLimit = 100 := rfl

/-- WS-SX SX53.3 part 2: **the ledger entries the delete loop keeps free for
its next unit**: a call stops before a unit when fewer remain below
`Architecture.ledgerCapacity`. -/
noncomputable def deleteUnitLedgerMargin : Nat := 512

theorem deleteUnitLedgerMargin_eq : deleteUnitLedgerMargin = 512 := rfl

/-- WS-SX SX53.3 part 2: **the compiled decision of `deleteWorkUnitLimit ≤
units`**: against the literal (`deleteWorkUnitLimit_eq`), so compiled code holds
no module-level constant for the limit; `deleteWorkUnitLimit` is the one owner. -/
@[inline] instance (priority := high) decLeDeleteWorkUnitLimit (units : UInt64) :
    Decidable (deleteWorkUnitLimit ≤ units) :=
  decidable_of_iff (100 ≤ units) (by rw [deleteWorkUnitLimit_eq])

/-- WS-SX SX53.3 part 2: **the compiled decision of the ledger check**
`ledgerCapacity < n + deleteUnitLedgerMargin`, against the literals
(`ledgerCapacity_eq`, `deleteUnitLedgerMargin_eq`), with no addition to run;
part 3.7.1: the capacity is the one the ledger is provisioned with at boot
(`Architecture.ledgerCapacity`). -/
@[inline] instance (priority := high) decLtLedgerCapacity (n : Nat) :
    Decidable (Architecture.ledgerCapacity < n + deleteUnitLedgerMargin) :=
  decidable_of_iff (512 < n)
    (by rw [Architecture.ledgerCapacity_eq, deleteUnitLedgerMargin_eq]; omega)

/-- WS-SX SX53.3 part 2: **whether the delete loop stops before its next unit**:
the call has run `deleteWorkUnitLimit` units, or the next could overrun the
per-call ledger, the buffer provisioned at boot (D91: no interrupt is read). -/
@[inline] def deletePreemptAfter (units : UInt64) (st : SystemState) : Bool :=
  deleteWorkUnitLimit ≤ units ||
    Architecture.ledgerCapacity < st.physicalWrites.baseCount st.physicalWritesDrained +
      deleteUnitLedgerMargin

/-- WS-SX SX53.3 part 3.7.1: **a unit the delete loop goes on to has the
margin's room in the provisioned ledger**: when the loop does not stop before a
unit, the entries owed plus `deleteUnitLedgerMargin` fit in
`ledgerCapacity`. -/
theorem deletePreemptAfter_false_room {units : UInt64} {st : SystemState}
    (h : deletePreemptAfter units st = false) :
    st.physicalWrites.baseCount st.physicalWritesDrained + deleteUnitLedgerMargin ≤
      Architecture.ledgerCapacity := by
  unfold deletePreemptAfter at h
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  exact Nat.le_of_not_lt h.2

/-- A turn of the delete loop that goes on has run fewer units than its limit. -/
theorem deleteUnits_lt_limit {units : UInt64} {st : SystemState}
    (h : ¬(units ≠ 0 ∧ deletePreemptAfter units st = true)) : units.toNat < 100 := by
  by_cases h0 : units = 0
  · subst h0; decide
  · have hp : deletePreemptAfter units st ≠ true := fun e => h ⟨h0, e⟩
    unfold deletePreemptAfter at hp
    rw [ne_eq, Bool.or_eq_true, not_or, decide_eq_true_eq, UInt64.not_le] at hp
    exact UInt64.lt_iff_toNat_lt.mp hp.1

/-- **The slot the delete loop works on**, its node: a revocation's source's first
child (`0` when it has none), or the slot being deleted. -/
@[inline] def deleteGoalNode (revoking : Bool) (src : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (st : SystemState) : SeLe4n.ObjId :=
  if revoking then ⟨st.slotLinkNodeWord src srcSlot .firstChild⟩ else src

/-- The slot the delete loop works on, its slot number (`deleteGoalNode`). -/
@[inline] def deleteGoalSlot (revoking : Bool) (src : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (st : SystemState) : SeLe4n.Slot :=
  if revoking then ⟨st.slotLinkSlotWord src srcSlot .firstChild⟩ else srcSlot

/-- WS-SX SX53.3 part 2: **seL4's `cteRevoke` and `cteDelete`, with their
preemption points, as one tail-recursive loop.**  Each turn reads the goal
afresh: a revocation (`revoking`) works on its source's first child and is done
when there is none; a delete works on its own slot and is done when that is
empty.  A turn that has work left stops, its writes committed, when the call has
run `deleteWorkUnitLimit` units or the ledger is short (`deletePreemptAfter`),
as seL4's `preemptionPoint` returns `EXCEPTION_PREEMPTED` (D91, D92); otherwise
it runs one unit (`deleteUnit`) and counts it.  Every turn that does not end the
loop runs exactly one unit, and a unit's cost is bounded, so a call's cost is:
no way down, exhausted pass or revisited child goes uncounted.  A first child
that holds no capability, which no state the capability invariants hold in has,
is the loop's illegal exit. -/
@[specialize] def deleteLoopK {α : Type} (done stopped illegal : SystemState → α)
    (ec : Concurrency.CoreId) (src : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (revoking : Bool)
    (units : UInt64) (st : SystemState) : α :=
  let zc := deleteGoalNode revoking src srcSlot st
  let zs := deleteGoalSlot revoking src srcSlot st
  if revoking && zc.word == 0 then done st
  else if (st.slotCapAt ⟨zc, zs⟩).isNone then (if revoking then illegal st else done st)
  else if _hU : units ≠ 0 ∧ deletePreemptAfter units st = true then stopped st
  else deleteLoopK done stopped illegal ec src srcSlot revoking (units + 1) (deleteUnit ec zc zs st)
  termination_by 100 - units.toNat
  decreasing_by
    have hlt : units.toNat < 100 := deleteUnits_lt_limit _hU
    rw [UInt64.toNat_add]
    show 100 - (units.toNat + 1) % 2 ^ 64 < 100 - units.toNat
    omega

/-- WS-SX SX53.3 part 2: **the state the delete loop leaves**, at whichever
exit. -/
noncomputable def deleteLoop (ec : Concurrency.CoreId) (src : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (revoking : Bool) (units : UInt64) (st : SystemState) : SystemState :=
  deleteLoopK id id id ec src srcSlot revoking units st

/-- WS-SX SX53.3 part 2: **whether the delete loop stops before its goal**:
`true` when the run ends at a preemption point (its unit count, or the ledger's
margin, `deletePreemptAfter`).  It states which of the loop's exits a run takes,
the loop at fixed exits. -/
noncomputable def deleteLoopStops (ec : Concurrency.CoreId) (src : SeLe4n.ObjId)
    (srcSlot : SeLe4n.Slot) (revoking : Bool) (units : UInt64) (st : SystemState) : Bool :=
  deleteLoopK (fun _ => false) (fun _ => true) (fun _ => false) ec src srcSlot revoking units st

/-- WS-SX SX53.3 part 2: **whether the delete loop meets a unit it cannot
run**: `true` when the run ends at a first child holding no capability, where a
restart would not progress. -/
noncomputable def deleteLoopIllegal (ec : Concurrency.CoreId) (src : SeLe4n.ObjId)
    (srcSlot : SeLe4n.Slot) (revoking : Bool) (units : UInt64) (st : SystemState) : Bool :=
  deleteLoopK (fun _ => false) (fun _ => false) (fun _ => true) ec src srcSlot revoking units st

/-- WS-SX SX53.3 part 2: **the loop's answer through a map is the loop with
the map on each exit**: whatever is made of the state the loop leaves, the loop
can make at that exit. -/
theorem deleteLoopK_map {α β : Type} (f : α → β) (done stopped illegal : SystemState → α)
    (ec : Concurrency.CoreId) (src : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (revoking : Bool)
    (units : UInt64) (st : SystemState) :
    f (deleteLoopK done stopped illegal ec src srcSlot revoking units st) =
      deleteLoopK (f ∘ done) (f ∘ stopped) (f ∘ illegal) ec src srcSlot revoking units st := by
  fun_induction deleteLoopK done stopped illegal ec src srcSlot revoking units st
  all_goals conv => rhs; rw [deleteLoopK.eq_def]
  all_goals dsimp only
  case case1 h => rw [if_pos h]; rfl
  case case2 h1 h2 h3 => rw [if_neg h1, if_pos h2, if_pos h3]; rfl
  case case3 h1 h2 h3 => rw [if_neg h1, if_pos h2, if_neg h3]; rfl
  case case4 h1 h2 h3 => rw [if_neg h1, if_neg h2, dif_pos h3]; rfl
  case case5 h1 h2 h3 ih => rw [if_neg h1, if_neg h2, dif_neg h3]; exact ih

/-- **A delete loop's exit, pushed onto the state's report word**: code `0`
finished, `1` preempted, `2` stuck, with no payload
(`SystemState.pushEntryReport`).  The loop is a recursion, so what it returns
is built before the arm can take it apart: an exit that returned a
`DeleteRunResult` would be two heap cells on every delete.  Pushed, the exit is
a write to the state the loop already owns. -/
@[inline] def deleteExitReported (code : Nat) (s : SystemState) : SystemState :=
  s.pushEntryReport code 0 0 0 0 0

/-- **The delete loop as it runs**: its exits pushed onto the report word
(`deleteExitReported`), out of line, so every caller calls one function and
none hands the loop its exits as closures. -/
@[noinline] def deleteLoopReported (ec : Concurrency.CoreId) (src : SeLe4n.ObjId)
    (srcSlot : SeLe4n.Slot) (revoking : Bool) (units : UInt64) (st : SystemState) : SystemState :=
  deleteLoopK (deleteExitReported 0) (deleteExitReported 1) (deleteExitReported 2) ec src srcSlot
    revoking units st

/-- A pushed exit, popped, is the state the exit was handed. -/
theorem popEntryReport_deleteExitReported {code : Nat} (h : code < entryReportBase) :
    SystemState.popEntryReport ∘ deleteExitReported code = id := by
  funext s
  exact s.popEntryReport_pushEntryReport h

/-- `deleteLoop` as it runs: the loop with its exits pushed, the push popped. -/
@[inline] def deleteLoopPopped (ec : Concurrency.CoreId) (src : SeLe4n.ObjId)
    (srcSlot : SeLe4n.Slot) (revoking : Bool) (units : UInt64) (st : SystemState) : SystemState :=
  (deleteLoopReported ec src srcSlot revoking units st).popEntryReport

@[csimp] theorem deleteLoop_eq_popped : @deleteLoop = @deleteLoopPopped := by
  funext ec src srcSlot revoking units st
  unfold deleteLoop deleteLoopPopped deleteLoopReported
  rw [deleteLoopK_map SystemState.popEntryReport,
    popEntryReport_deleteExitReported (by decide : (0 : Nat) < entryReportBase),
    popEntryReport_deleteExitReported (by decide : (1 : Nat) < entryReportBase),
    popEntryReport_deleteExitReported (by decide : (2 : Nat) < entryReportBase)]

/-- WS-SX SX53.3 part 2: **every answer of the loop is its state and its
exit**: the exit the loop takes is read by `deleteLoopStops` and
`deleteLoopIllegal`, and the state it hands that exit is `deleteLoop`. -/
theorem deleteLoopK_eq {α : Type} (done stopped illegal : SystemState → α)
    (ec : Concurrency.CoreId) (src : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (revoking : Bool)
    (units : UInt64) (st : SystemState) :
    deleteLoopK done stopped illegal ec src srcSlot revoking units st =
      if deleteLoopStops ec src srcSlot revoking units st then
        stopped (deleteLoop ec src srcSlot revoking units st)
      else if deleteLoopIllegal ec src srcSlot revoking units st
      then illegal (deleteLoop ec src srcSlot revoking units st)
      else done (deleteLoop ec src srcSlot revoking units st) := by
  unfold deleteLoopStops deleteLoopIllegal deleteLoop
  let pr := deleteLoopK (fun s => (s, 0)) (fun s => (s, 1)) (fun s => (s, 2)) ec src srcSlot
    revoking units st
  have hm : ∀ {β : Type} (f : SystemState × Nat → β), f pr =
      deleteLoopK (fun s => f (s, 0)) (fun s => f (s, 1)) (fun s => f (s, 2)) ec src srcSlot
        revoking units st := fun f => deleteLoopK_map f _ _ _ ec src srcSlot revoking units st
  have h1 : _ = pr.1 := (hm Prod.fst).symm
  have h2 : _ = (pr.2 == 1) := (hm fun p => p.2 == 1).symm
  have h3 : _ = (pr.2 == 2) := (hm fun p => p.2 == 2).symm
  have h4 := hm fun p =>
    if p.2 == 1 then stopped p.1 else if p.2 == 2 then illegal p.1 else done p.1
  exact (h4.symm.trans (by rw [← h1, ← h2, ← h3]; rfl))

/-- WS-SX SX53.3 part 2: **a revoke the loop does not stop ends at its goal**:
the source has no first child, the only way a revocation is done. -/
theorem deleteLoop_revoke_goal (ec : Concurrency.CoreId) (src : SeLe4n.ObjId)
    (srcSlot : SeLe4n.Slot) (units : UInt64) (st : SystemState)
    (hS : deleteLoopStops ec src srcSlot true units st = false)
    (hI : deleteLoopIllegal ec src srcSlot true units st = false) :
    (deleteLoop ec src srcSlot true units st).slotLinkNodeWord src srcSlot .firstChild = 0 := by
  have key : ∀ (units : UInt64) (st : SystemState),
      deleteLoopK (fun s => s.slotLinkNodeWord src srcSlot .firstChild = 0) (fun _ => True)
        (fun _ => True) ec src srcSlot true units st := by
    intro units st
    fun_induction deleteLoopK (fun s : SystemState => s.slotLinkNodeWord src srcSlot .firstChild = 0)
      (fun _ => True) (fun _ => True) ec src srcSlot true units st
    all_goals simp_all (config := { zetaDelta := true }) [deleteGoalNode]
  have h := key units st
  rw [deleteLoopK_eq, hS, hI] at h
  simpa using h

/-- WS-SX SX53.3 part 2: **the zombie delete of a slot, with its preemption
points**: a capability that finalises and retires nothing is the slot emptied
and spliced out (`cspaceDeletePerformAt`); one whose object holds no other
capability is one finalising delete; any other runs the delete loop on the slot
(`deleteLoop`), which stops after `deleteWorkUnitLimit` units with its writes
committed. -/
@[inline] def zombieDeleteRun (executingCore : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  if cspaceDeleteAdmitted ⟨cnode, slot⟩ st then cspaceDeletePerformAt cnode slot st
  else if zombieSlotClass st cnode slot = .leaf then zombieDeleteSlot executingCore cnode slot st
  else deleteLoop executingCore cnode slot false 0 st

/-- **The zombie delete with its exits as continuations**: `zombieDeleteRun`
whose finished, preempted and stuck ends go to `done`, `stopped` and `illegal`
(the delete loop's own exits, `deleteLoopK`), so a dispatch arm hands the loop's
stop bit on as it answers, never re-deriving it (`zombieDeleteRunK_eq`). -/
@[specialize] def zombieDeleteRunK {α : Type} (done stopped illegal : SystemState → α)
    (executingCore : Concurrency.CoreId) (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot)
    (st : SystemState) : α :=
  if cspaceDeleteAdmitted ⟨cnode, slot⟩ st then done (cspaceDeletePerformAt cnode slot st)
  else if zombieSlotClass st cnode slot = .leaf then
    done (zombieDeleteSlot executingCore cnode slot st)
  else deleteLoopK done stopped illegal executingCore cnode slot false 0 st

/-- Whether the zombie delete stops at a preemption point. -/
noncomputable def zombieDeleteStops (executingCore : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) : Bool :=
  zombieDeleteRunK (fun _ => false) (fun _ => true) (fun _ => false) executingCore cnode slot st

/-- Whether the zombie delete meets a unit that is not admitted. -/
noncomputable def zombieDeleteIllegal (executingCore : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) : Bool :=
  zombieDeleteRunK (fun _ => false) (fun _ => false) (fun _ => true) executingCore cnode slot st

/-- **The zombie delete's three ends, decomposed**: the run is the state it
leaves (`zombieDeleteRun`) handed to the exit its stop bits name. -/
theorem zombieDeleteRunK_eq {α : Type} (done stopped illegal : SystemState → α)
    (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) :
    zombieDeleteRunK done stopped illegal ec cnode slot st =
      if zombieDeleteStops ec cnode slot st then stopped (zombieDeleteRun ec cnode slot st)
      else if zombieDeleteIllegal ec cnode slot st then illegal (zombieDeleteRun ec cnode slot st)
      else done (zombieDeleteRun ec cnode slot st) := by
  unfold zombieDeleteStops zombieDeleteIllegal zombieDeleteRunK zombieDeleteRun
  by_cases hA : cspaceDeleteAdmitted ⟨cnode, slot⟩ st = true
  · simp only [hA, if_true, Bool.false_eq_true, if_false]
  · by_cases hL : zombieSlotClass st cnode slot = .leaf
    · simp only [hA, hL, if_true, Bool.false_eq_true, if_false]
    · simp only [hA, hL, Bool.false_eq_true, if_false]
      exact deleteLoopK_eq done stopped illegal ec cnode slot false 0 st

/-- A dispatch arm's result. -/
abbrev DeleteRunResult := Except (KernelError × SystemState) (Unit × SystemState)

/-- A delete run that finished: its committed state. -/
@[inline] def deleteRunDone (s : SystemState) : DeleteRunResult := .ok ((), s)

/-- A delete run stopped at a preemption point: the internal code `preempted`
with the committed state, which the seam answers by restarting the syscall. -/
@[inline] def deleteRunPreempted (s : SystemState) : DeleteRunResult := .error (.preempted, s)

/-- A delete run whose next unit is not admitted: the internal code
`deleteStuck` with the committed state, which the seam answers with
`illegalState`. -/
@[inline] def deleteRunStuck (s : SystemState) : DeleteRunResult := .error (.deleteStuck, s)

/-- **The zombie delete as a dispatch arm runs it**: the loop's ends answered as
`deleteRunDone`, `deleteRunPreempted` and `deleteRunStuck`. -/
noncomputable def zombieDeleteRunR (executingCore : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) : DeleteRunResult :=
  zombieDeleteRunK deleteRunDone deleteRunPreempted deleteRunStuck executingCore cnode slot st

/-- **A delete loop's exit, read off the report it pushed**
(`deleteExitReported`): the exit the code names, handed the state with the code
popped. -/
@[inline] def deleteReportK {α : Type} (done stopped illegal : SystemState → α)
    (s : SystemState) : α :=
  let c := s.entryReportCode
  let s' := s.popEntryReport
  if c = 0 then done s'
  else if c = 1 then stopped s'
  else illegal s'

theorem deleteReportK_exit {α : Type} (done stopped illegal : SystemState → α) :
    deleteReportK done stopped illegal ∘ deleteExitReported 0 = done ∧
      deleteReportK done stopped illegal ∘ deleteExitReported 1 = stopped ∧
      deleteReportK done stopped illegal ∘ deleteExitReported 2 = illegal := by
  have h0 : (0 : Nat) < entryReportBase := by decide
  have h1 : (1 : Nat) < entryReportBase := by decide
  have h2 : (2 : Nat) < entryReportBase := by decide
  refine ⟨?_, ?_, ?_⟩ <;> funext s <;>
    simp only [Function.comp, deleteReportK, deleteExitReported,
      s.entryReportCode_pushEntryReport h0, s.popEntryReport_pushEntryReport h0,
      s.entryReportCode_pushEntryReport h1, s.popEntryReport_pushEntryReport h1,
      s.entryReportCode_pushEntryReport h2, s.popEntryReport_pushEntryReport h2] <;> rfl

/-- A map of a report's exit is the report read into the mapped exits. -/
theorem deleteReportK_map {α β : Type} (f : α → β) (done stopped illegal : SystemState → α)
    (s : SystemState) :
    f (deleteReportK done stopped illegal s) =
      deleteReportK (f ∘ done) (f ∘ stopped) (f ∘ illegal) s := by
  unfold deleteReportK
  dsimp only
  by_cases h0 : s.entryReportCode = 0
  · simp only [h0, if_true, Function.comp]
  · by_cases h1 : s.entryReportCode = 1 <;> simp [h0, h1, Function.comp]

/-- **A delete run's result, popped off the report its exit pushed**
(`deleteExitReported`): built in the inlined arm, where the dispatch takes it
apart as it is built. -/
@[inline] def deleteRunOfReport (s : SystemState) : DeleteRunResult :=
  deleteReportK deleteRunDone deleteRunPreempted deleteRunStuck s

theorem deleteRunOfReport_done : deleteRunOfReport ∘ deleteExitReported 0 = deleteRunDone :=
  (deleteReportK_exit deleteRunDone deleteRunPreempted deleteRunStuck).1

theorem deleteRunOfReport_preempted :
    deleteRunOfReport ∘ deleteExitReported 1 = deleteRunPreempted :=
  (deleteReportK_exit deleteRunDone deleteRunPreempted deleteRunStuck).2.1

theorem deleteRunOfReport_stuck : deleteRunOfReport ∘ deleteExitReported 2 = deleteRunStuck :=
  (deleteReportK_exit deleteRunDone deleteRunPreempted deleteRunStuck).2.2

/-- **The zombie delete as it runs**: its end pushed onto the report word, the
loop's out of line (`deleteLoopReported`). -/
@[inline] def zombieDeleteReported (executingCore : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  if cspaceDeleteAdmitted ⟨cnode, slot⟩ st then deleteExitReported 0 (cspaceDeletePerformAt cnode slot st)
  else if zombieSlotClass st cnode slot = .leaf then
    deleteExitReported 0 (zombieDeleteSlot executingCore cnode slot st)
  else deleteLoopReported executingCore cnode slot false 0 st

/-- **The zombie delete's ends are read off its report**. -/
theorem zombieDeleteRunK_eq_report {α : Type} (done stopped illegal : SystemState → α)
    (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) :
    zombieDeleteRunK done stopped illegal ec cnode slot st =
      deleteReportK done stopped illegal (zombieDeleteReported ec cnode slot st) := by
  obtain ⟨h0, h1, h2⟩ := deleteReportK_exit done stopped illegal
  unfold zombieDeleteRunK zombieDeleteReported deleteLoopReported
  split
  · exact (congrFun h0 _).symm
  split
  · exact (congrFun h0 _).symm
  · rw [deleteLoopK_map (deleteReportK done stopped illegal), h0, h1, h2]

/-- `zombieDeleteRunR` as it runs: the loop's exits pushed
(`deleteLoopReported`) and popped in the arm (`zombieDeleteRunR_eq_reported`). -/
@[inline] def zombieDeleteRunReported (executingCore : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) : DeleteRunResult :=
  deleteRunOfReport (zombieDeleteReported executingCore cnode slot st)

@[csimp] theorem zombieDeleteRunR_eq_reported : @zombieDeleteRunR = @zombieDeleteRunReported := by
  funext ec cnode slot st
  unfold zombieDeleteRunR zombieDeleteRunReported zombieDeleteReported zombieDeleteRunK
    deleteLoopReported
  split
  · rw [← deleteRunOfReport_done]; rfl
  split
  · rw [← deleteRunOfReport_done]; rfl
  · rw [deleteLoopK_map deleteRunOfReport, deleteRunOfReport_done, deleteRunOfReport_preempted,
      deleteRunOfReport_stuck]

/-- **`.cspaceDelete`: seL4's `cteDelete`**: when an object holding slots stands
at the address (`cspaceDeleteFinalisingAdmitted`), the zombie delete of its slot
(`zombieDeleteRun`); otherwise the finalising delete's refusal. -/
noncomputable def cspaceDeleteSlotZombie (executingCore : Concurrency.CoreId) (addr : CSpaceAddr) :
    Kernel Unit :=
  fun st =>
    if cspaceDeleteFinalisingAdmitted addr st then
      .ok ((), zombieDeleteRun executingCore addr.cnode addr.slot st)
    else cspaceDeleteSlotFinalising executingCore addr st

/-- **One slot's delete is a chain**: one finalising delete, or nothing. -/
theorem zombieDeleteSlot_chain (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) :
    FinalisingDeleteChain ec st (zombieDeleteSlot ec cnode slot st) := by
  unfold zombieDeleteSlot
  split
  · next hA => exact .step _ (cspaceDeleteSlotFinalising_of_slotHolder hA) (.refl _)
  · exact .refl st

/-- WS-SX SX53.3 part 2: **a child's plain delete is a chain** of one
finalising delete. -/
theorem cspaceDeletePerformAt_chain (ec : Concurrency.CoreId) {cnode : SeLe4n.ObjId}
    {slot : SeLe4n.Slot} {st : SystemState} (h : cspaceDeleteAdmitted ⟨cnode, slot⟩ st = true) :
    FinalisingDeleteChain ec st (cspaceDeletePerformAt cnode slot st) :=
  .step _ (cspaceDeleteSlotFinalising_of_admitted h) (.refl _)

/-- **A slot of class `holder` or `thread` names an object holding slots.** -/
theorem slotNamesHolder_of_class {st : SystemState} {cnode : SeLe4n.ObjId} {slot : SeLe4n.Slot}
    (h : zombieSlotClass st cnode slot ≠ .leaf) : st.slotNamesHolder ⟨cnode, slot⟩ := by
  unfold zombieSlotClass at h
  dsimp only at h
  split at h
  · exact absurd rfl h
  next hT =>
  obtain ⟨c, hc, hn, -⟩ := slotRetireTarget_names hT
  split at h
  · next o hO =>
    refine ⟨c, _, o, hc, hn, hO, ?_⟩
    cases o <;> first | rfl | exact absurd rfl h
  · exact absurd rfl h

/-- **The unit at a thread is a chain**: its finalisation, and at most one
finalising delete. -/
theorem zombieFinaliseSlot_chain (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) :
    FinalisingDeleteChain ec st (zombieFinaliseSlot ec cnode slot st) := by
  unfold zombieFinaliseSlot
  dsimp only
  split
  · exact .finalise _ (.refl _)
  · exact .finalise _ (zombieDeleteSlot_chain ec _ _ _)

/-- **A unit from a slot down is a chain** of at most two steps. -/
theorem deleteUnitAt_chain (ec : Concurrency.CoreId) (depth : UInt64) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) :
    FinalisingDeleteChain ec st
      (deleteUnitAt ec depth cnode slot (zombieSlotClass st cnode slot) st) := by
  generalize hc : zombieSlotClass st cnode slot = cls
  fun_induction deleteUnitAt ec depth cnode slot cls st
  case case1 => exact zombieDeleteSlot_chain ec _ _ _
  case case2 => exact zombieFinaliseSlot_chain ec _ _ _
  case case3 => exact zombieDeleteSlot_chain ec _ _ _
  case case4 h =>
    exact .exchange _ _ (slotNamesHolder_of_class (by rw [hc]; decide))
      (slotNamesHolder_of_class h) (.refl _)
  case case5 ih => exact ih rfl

/-- **One unit of the delete loop is a chain.** -/
theorem deleteUnit_chain (ec : Concurrency.CoreId) (zc : SeLe4n.ObjId) (zs : SeLe4n.Slot)
    (st : SystemState) : FinalisingDeleteChain ec st (deleteUnit ec zc zs st) := by
  unfold deleteUnit
  split
  · next h => exact cspaceDeletePerformAt_chain ec h
  · exact deleteUnitAt_chain ec _ _ _ _

/-- WS-SX SX53.3 part 2: **the delete loop is a run of finalising deletes,
finalisations and slot exchanges**, stopped or not: a preempted call's state is a
chain's end, so whatever each of the three keeps, it keeps. -/
theorem deleteLoop_chain (ec : Concurrency.CoreId) (src : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (revoking : Bool) (units : UInt64) (st : SystemState) :
    FinalisingDeleteChain ec st (deleteLoop ec src srcSlot revoking units st) := by
  unfold deleteLoop
  fun_induction deleteLoopK id id id ec src srcSlot revoking units st
  case case5 ih => exact (deleteUnit_chain ec _ _ _).trans ih
  all_goals exact .refl _

/-- WS-SX SX53.3 part 2: **the zombie delete of a slot is a chain**, stopped or
not. -/
theorem zombieDeleteRun_chain (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) :
    FinalisingDeleteChain ec st (zombieDeleteRun ec cnode slot st) := by
  unfold zombieDeleteRun
  split
  · next hD => exact cspaceDeletePerformAt_chain ec hD
  split
  · exact zombieDeleteSlot_chain ec _ _ _
  · exact deleteLoop_chain ec _ _ _ _ _

/-- **A zombie delete is a chain**, preempted or not. -/
theorem cspaceDeleteSlotZombie_chain (ec : Concurrency.CoreId) (addr : CSpaceAddr)
    {st st' : SystemState} (h : cspaceDeleteSlotZombie ec addr st = .ok ((), st')) :
    FinalisingDeleteChain ec st st' := by
  unfold cspaceDeleteSlotZombie at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
    subst h
    exact zombieDeleteRun_chain ec addr.cnode addr.slot st
  · exact .step addr h (.refl _)

/-- **A zombie delete keeps whatever every finalising delete and every
finalisation keeps.** -/
theorem cspaceDeleteSlotZombie_closed {ec : Concurrency.CoreId} {addr : CSpaceAddr}
    {st st' : SystemState} (Q : SystemState → Prop)
    (hDel : ∀ (c : CSpaceAddr) (s s' : SystemState), Q s →
      cspaceDeleteSlotFinalising ec c s = .ok ((), s') → Q s')
    (hFin : ∀ (target : UInt64) (s : SystemState), Q s → Q (finaliseFinalObject target s))
    (hExch : ∀ (a b : SlotRef) (s : SystemState), Q s → s.slotNamesHolder a →
      s.slotNamesHolder b → Q (s.exchangeSlots a b))
    (hQ : Q st) (h : cspaceDeleteSlotZombie ec addr st = .ok ((), st')) : Q st' :=
  (cspaceDeleteSlotZombie_chain ec addr h).closed Q hDel hFin hExch hQ

/-- An admitted zombie delete is its writes. -/
theorem cspaceDeleteSlotZombie_of_admitted {ec : Concurrency.CoreId} {addr : CSpaceAddr}
    {st : SystemState} (h : cspaceDeleteFinalisingAdmitted addr st = true) :
    cspaceDeleteSlotZombie ec addr st = .ok ((), zombieDeleteRun ec addr.cnode addr.slot st) := by
  unfold cspaceDeleteSlotZombie; rw [if_pos h]

/-- **A zombie delete whose slot names no object left holding a capability is the
finalising delete** (`zombieSlotClass` is `leaf`: the slot retires nothing, or the
object it retires holds no other capability). -/
theorem cspaceDeleteSlotZombie_of_leaf {ec : Concurrency.CoreId} {addr : CSpaceAddr}
    {st : SystemState} (h0 : zombieSlotClass st addr.cnode addr.slot = .leaf) :
    cspaceDeleteSlotZombie ec addr st = cspaceDeleteSlotFinalising ec addr st := by
  unfold cspaceDeleteSlotZombie
  split
  · next hA =>
    unfold zombieDeleteRun
    split
    · next hD => rw [cspaceDeleteSlotFinalising_of_admitted hD]; rfl
    · unfold zombieDeleteSlot
      rw [if_pos hA, cspaceDeleteSlotFinalising_of_slotHolder hA]
  · rfl

/-- **The kinds whose final capability's destroy may write a core**: an
endpoint's or a notification's finalisation cancels its waiters and wakes each on
its own core; a thread's suspends it, and a scheduling context's and a reply's
unbind a reservation or suspend a caller, each on the core the state names; and
a CNode's or a thread's last capability is deleted by the zombie loop, which
deletes every capability the object holds, each a finalising delete of its own.
Every other kind's finalisation is nothing (`finaliseFinalObject`), and its
retire writes no scheduler and no machine state (`retireFinalObject_fields`). -/
noncomputable def finalObjectWritesCores : Option KernelObjectType → Bool
  | some .endpoint | some .notification | some .tcb | some .schedContext
  | some .reply | some .cnode => true
  | _ => false

/-- WS-ZA ZA5.4 part 23, WS-ZA ZA6.37: **the cores a finalising delete of slot
`addr` may write**, read off the state before the delete.  None when the delete
destroys no final capability (`slotRetireTarget` is `0`), or when the final
capability names an object whose destroy writes no core (`finalObjectWritesCores`:
a frame, a page table, a VSpace root, an untyped): the delete, the page teardown
and the retire write no scheduler and no machine state.  Every core when it names
an interrupt line's node, whose retire masks the line at the interrupt controller
every core shares, or an object whose destroy wakes, suspends or unbinds threads
or runs the zombie loop: the cores those threads are homed on are read by the
walk as it runs (`docs/REGISTERED_DEBT.md`, "The final delete's and the
revocation's core sets are every core"). -/
noncomputable def cspaceDeleteSlotFinalisingCores (st : SystemState) (addr : CSpaceAddr) :
    List Concurrency.CoreId :=
  let target := slotRetireTarget st addr.cnode addr.slot
  if target = 0 then []
  else if retireTargetsIrqNode target ||
      finalObjectWritesCores (st.getObjectType? (⟨target⟩ : SeLe4n.ObjId))
    then Concurrency.allCores
  else []

/-- The core set is none or every core. -/
theorem cspaceDeleteSlotFinalisingCores_cases (st : SystemState) (addr : CSpaceAddr) :
    cspaceDeleteSlotFinalisingCores st addr = [] ∨
      cspaceDeleteSlotFinalisingCores st addr = Concurrency.allCores := by
  unfold cspaceDeleteSlotFinalisingCores
  dsimp only
  split
  · exact .inl rfl
  · split
    · exact .inr rfl
    · exact .inl rfl

/-- An empty core set for a slot retiring an object: the object is no interrupt
line's node, and of a kind whose destroy writes no core. -/
theorem cspaceDeleteSlotFinalisingCores_quiet {st : SystemState} {addr : CSpaceAddr}
    (h0 : slotRetireTarget st addr.cnode addr.slot ≠ 0)
    (hNil : cspaceDeleteSlotFinalisingCores st addr = []) :
    retireTargetsIrqNode (slotRetireTarget st addr.cnode addr.slot) = false ∧
      finalObjectWritesCores (st.getObjectType?
        (⟨slotRetireTarget st addr.cnode addr.slot⟩ : SeLe4n.ObjId)) = false := by
  unfold cspaceDeleteSlotFinalisingCores at hNil
  dsimp only at hNil
  rw [if_neg h0] at hNil
  split at hNil
  · exact absurd hNil fun h => by
      have hm := Concurrency.mem_allCores Concurrency.bootCoreId; rw [h] at hm; cases hm
  · next hQ => simpa [Bool.or_eq_true, not_or] using hQ

/-- A slot whose core set is empty names no object left holding a capability:
it retires nothing, or an object of a kind holding none (a CNode and a thread
are `finalObjectWritesCores` kinds). -/
theorem zombieSlotClass_leaf_of_cores_nil {st : SystemState} {addr : CSpaceAddr}
    (hNil : cspaceDeleteSlotFinalisingCores st addr = []) :
    zombieSlotClass st addr.cnode addr.slot = .leaf := by
  unfold zombieSlotClass
  by_cases h0 : slotRetireTarget st addr.cnode addr.slot = 0
  · simp only [h0, if_true]
  have hQ := (cspaceDeleteSlotFinalisingCores_quiet h0 hNil).2
  simp only [h0, if_false]
  unfold SystemState.getObjectType? at hQ
  unfold SystemState.getObject?
  split
  · next o hO =>
    rw [hO] at hQ
    cases o <;> first | rfl | (simp [finalObjectWritesCores, KernelObject.objectType] at hQ)
  · rfl

/-- The space change's sets once its old CSpace root's delete has finished:
the sets when the old root names nothing holding a capability and the change is
still admitted, otherwise nothing. -/
@[inline] def copyThreadSpacesAfterDelete (executingCore : Concurrency.CoreId)
    (vtid : SeLe4n.ValidThreadId) (cnCNode : SeLe4n.ObjId) (cnSlot : SeLe4n.Slot)
    (vrCNode : SeLe4n.ObjId) (vrSlot : SeLe4n.Slot) (cnData : UInt64) (fhCNode : SeLe4n.ObjId)
    (fhSlot : SeLe4n.Slot) (s : SystemState) : SystemState :=
  if zombieSlotClass s vtid.val.toObjId TCB.cspaceRootSlot = .leaf &&
      copyThreadSpacesAdmitted s vtid ⟨cnCNode, cnSlot⟩ ⟨vrCNode, vrSlot⟩ cnData ⟨fhCNode, fhSlot⟩ then
    copyThreadSpacesPerform executingCore s vtid.val cnCNode cnSlot vrCNode vrSlot cnData fhCNode
      fhSlot
  else s

/-- WS-SX SX53.3 part 2: **a space change whose old CSpace root names an object
holding capabilities** (`zombieSlotClass` is not `leaf`: the old capability is that
object's last), after its checks have passed.  seL4's `TCB_SetSpace` deletes the
old root by `cteDelete`, preemptibly, before it checks and inserts the new one:
so here the zombie delete of the thread's CSpace root slot runs first
(`zombieDeleteRun`), which stops after `deleteWorkUnitLimit` units with its
writes committed.  When the delete stops (its own exit, `zombieDeleteRunK`)
nothing else is written: the call is restarted, and the re-issued call finds
the old root emptier and carries on.  Otherwise the checks are asked again of the state the delete leaves
(`copyThreadSpacesAdmitted`, so the set reads no state its checks did not) and
the three slots are set (`copyThreadSpacesPerform`).  When the thread no longer
passes the checks — the delete may have finalised it, its last capability inside
the CNode it emptied — the delete's work stands and nothing else is written, as
seL4's `checkCapAt` leaves the deleted root empty.  Out of line: only a space
change replacing the last capability to a populated CNode takes it.  The source
slots cross as words, so the call builds no address record. -/
@[noinline] def copyThreadSpacesAfterZombie (executingCore : Concurrency.CoreId) (st : SystemState)
    (vtid : SeLe4n.ValidThreadId) (cnCNode : SeLe4n.ObjId) (cnSlot : SeLe4n.Slot)
    (vrCNode : SeLe4n.ObjId) (vrSlot : SeLe4n.Slot) (cnData : UInt64) (fhCNode : SeLe4n.ObjId)
    (fhSlot : SeLe4n.Slot) : SystemState :=
  zombieDeleteRunK
    (copyThreadSpacesAfterDelete executingCore vtid cnCNode cnSlot vrCNode vrSlot cnData fhCNode
      fhSlot)
    id id executingCore vtid.val.toObjId TCB.cspaceRootSlot st

/-- **The space change as its dispatch arm runs it, seL4's `ThreadControl`
order**: the old CSpace root's delete first, with its preemption points; a
preempted or stuck delete answers its internal code with the deletes so far
committed and no check or set run, so the re-issued call finds the old root
emptier; a finished one goes on to the sets (`copyThreadSpacesAfterDelete`).
Out of line, as `copyThreadSpacesAfterZombie`. -/
noncomputable def copyThreadSpacesZombieRunR (executingCore : Concurrency.CoreId)
    (st : SystemState) (vtid : SeLe4n.ValidThreadId) (cnCNode : SeLe4n.ObjId)
    (cnSlot : SeLe4n.Slot) (vrCNode : SeLe4n.ObjId) (vrSlot : SeLe4n.Slot) (cnData : UInt64)
    (fhCNode : SeLe4n.ObjId) (fhSlot : SeLe4n.Slot) : DeleteRunResult :=
  if zombieSlotClass st vtid.val.toObjId TCB.cspaceRootSlot = .leaf then
    .ok ((), copyThreadSpacesPerform executingCore st vtid.val cnCNode cnSlot vrCNode vrSlot cnData
      fhCNode fhSlot)
  else
    zombieDeleteRunK
      (fun s => deleteRunDone (copyThreadSpacesAfterDelete executingCore vtid cnCNode cnSlot vrCNode
        vrSlot cnData fhCNode fhSlot s))
      deleteRunPreempted deleteRunStuck executingCore vtid.val.toObjId TCB.cspaceRootSlot st

/-- `copyThreadSpacesZombieRunR` as it runs: the old root's delete with its end
pushed, the space change run on a finished delete and its own end pushed, out of
line, so the arm pops one code (`copyThreadSpacesZombieRunR_eq_reported`). -/
@[noinline] def copyThreadSpacesZombieReported (executingCore : Concurrency.CoreId)
    (st : SystemState) (vtid : SeLe4n.ValidThreadId) (cnCNode : SeLe4n.ObjId)
    (cnSlot : SeLe4n.Slot) (vrCNode : SeLe4n.ObjId) (vrSlot : SeLe4n.Slot) (cnData : UInt64)
    (fhCNode : SeLe4n.ObjId) (fhSlot : SeLe4n.Slot) : SystemState :=
  if zombieSlotClass st vtid.val.toObjId TCB.cspaceRootSlot = .leaf then
    deleteExitReported 0 (copyThreadSpacesPerform executingCore st vtid.val cnCNode cnSlot vrCNode
      vrSlot cnData fhCNode fhSlot)
  else
    deleteReportK
      (fun s => deleteExitReported 0 (copyThreadSpacesAfterDelete executingCore vtid cnCNode cnSlot
        vrCNode vrSlot cnData fhCNode fhSlot s))
      (deleteExitReported 1) (deleteExitReported 2)
      (zombieDeleteReported executingCore vtid.val.toObjId TCB.cspaceRootSlot st)

/-- The space change's run, its end popped in the arm. -/
@[inline] def copyThreadSpacesZombieRunReportedR (executingCore : Concurrency.CoreId)
    (st : SystemState) (vtid : SeLe4n.ValidThreadId) (cnCNode : SeLe4n.ObjId)
    (cnSlot : SeLe4n.Slot) (vrCNode : SeLe4n.ObjId) (vrSlot : SeLe4n.Slot) (cnData : UInt64)
    (fhCNode : SeLe4n.ObjId) (fhSlot : SeLe4n.Slot) : DeleteRunResult :=
  deleteRunOfReport (copyThreadSpacesZombieReported executingCore st vtid cnCNode cnSlot vrCNode
    vrSlot cnData fhCNode fhSlot)

@[csimp] theorem copyThreadSpacesZombieRunR_eq_reported :
    @copyThreadSpacesZombieRunR = @copyThreadSpacesZombieRunReportedR := by
  funext ec st vtid cnCNode cnSlot vrCNode vrSlot cnData fhCNode fhSlot
  obtain ⟨h0, h1, h2⟩ := deleteReportK_exit deleteRunDone deleteRunPreempted deleteRunStuck
  unfold copyThreadSpacesZombieRunR copyThreadSpacesZombieRunReportedR
    copyThreadSpacesZombieReported
  split
  · exact (congrFun h0 _).symm
  · rw [zombieDeleteRunK_eq_report, deleteReportK_map deleteRunOfReport]
    congr 1
    · funext s; exact (congrFun h0 _).symm
    · exact h1.symm
    · exact h2.symm

/-- **An admitted space change's writes, the old CSpace root deleted as
`cteDelete` deletes it**: when the old root names nothing holding a capability
the three slot sets (`copyThreadSpacesPerform`) alone, as before the zombie loop;
otherwise the loop first (`copyThreadSpacesAfterZombie`).  A VSpace root holds
no slots, so the VSpace slot's old capability never needs the loop. -/
@[inline] def copyThreadSpacesZombiePerform (executingCore : Concurrency.CoreId) (st : SystemState)
    (vtid : SeLe4n.ValidThreadId) (cnCNode : SeLe4n.ObjId) (cnSlot : SeLe4n.Slot)
    (vrCNode : SeLe4n.ObjId) (vrSlot : SeLe4n.Slot) (cnData : UInt64) (fhCNode : SeLe4n.ObjId)
    (fhSlot : SeLe4n.Slot) : SystemState :=
  if zombieSlotClass st vtid.val.toObjId TCB.cspaceRootSlot = .leaf then
    copyThreadSpacesPerform executingCore st vtid.val cnCNode cnSlot vrCNode vrSlot cnData fhCNode
      fhSlot
  else
    copyThreadSpacesAfterZombie executingCore st vtid cnCNode cnSlot vrCNode vrSlot cnData fhCNode
      fhSlot

/-- **`.tcbSetSpace`: seL4's `TCB_SetSpace`**, the old roots deleted through the
zombie delete: refused, committing nothing, as `copyThreadSpaces` refuses
(its checks, read before any write); otherwise its writes with the old CSpace
root's object emptied first (`copyThreadSpacesZombiePerform`, on the source
slots' words, so the dispatcher builds no address record). -/
def copyThreadSpacesZombie (executingCore : Concurrency.CoreId) (st : SystemState)
    (vtid : SeLe4n.ValidThreadId) (cnSrc vrSrc : CSpaceAddr) (cnData : UInt64)
    (fhSrc : CSpaceAddr) : Except KernelError SystemState :=
  if copyThreadSpacesAdmitted st vtid cnSrc vrSrc cnData fhSrc then
    .ok (copyThreadSpacesZombiePerform executingCore st vtid cnSrc.cnode cnSrc.slot vrSrc.cnode
      vrSrc.slot cnData fhSrc.cnode fhSrc.slot)
  else copyThreadSpaces executingCore st vtid cnSrc vrSrc cnData fhSrc

/-- An admitted space change through the zombie delete is its writes. -/
theorem copyThreadSpacesZombie_of_admitted {ec : Concurrency.CoreId} {st : SystemState}
    {vtid : SeLe4n.ValidThreadId} {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64} {fhSrc : CSpaceAddr}
    (h : copyThreadSpacesAdmitted st vtid cnSrc vrSrc cnData fhSrc = true) :
    copyThreadSpacesZombie ec st vtid cnSrc vrSrc cnData fhSrc =
      .ok (copyThreadSpacesZombiePerform ec st vtid cnSrc.cnode cnSrc.slot vrSrc.cnode vrSrc.slot cnData
        fhSrc.cnode fhSrc.slot) := by
  unfold copyThreadSpacesZombie; rw [if_pos h]

/-- **What a successful space change through the zombie delete consists of**:
the plain space change from the pre-state (`copyThreadSpaces`), or the zombie
delete of the old CSpace root slot, stopped or not (a `FinalisingDeleteChain`),
and then either nothing more or the plain space change from the state it
leaves. -/
theorem copyThreadSpacesZombie_cases {ec : Concurrency.CoreId} {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64} {fhSrc : CSpaceAddr}
    (h : copyThreadSpacesZombie ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') :
    copyThreadSpaces ec st vtid cnSrc vrSrc cnData fhSrc = .ok st' ∨
      ∃ s, FinalisingDeleteChain ec st s ∧
        (st' = s ∨ copyThreadSpaces ec s vtid cnSrc vrSrc cnData fhSrc = .ok st') := by
  unfold copyThreadSpacesZombie at h
  split at h
  · next hA =>
    simp only [Except.ok.injEq] at h
    subst h
    unfold copyThreadSpacesZombiePerform
    split
    · exact .inl (copyThreadSpaces_of_admitted hA)
    · right
      refine ⟨_, zombieDeleteRun_chain ec vtid.val.toObjId TCB.cspaceRootSlot st, ?_⟩
      unfold copyThreadSpacesAfterZombie
      rw [zombieDeleteRunK_eq]
      split
      · exact .inl rfl
      split
      · exact .inl rfl
      unfold copyThreadSpacesAfterDelete
      split
      · next hB =>
        simp only [Bool.and_eq_true] at hB
        exact .inr (copyThreadSpaces_of_admitted hB.2)
      · exact .inl rfl
  · exact .inl h

/-- **A space change through the zombie delete keeps whatever every finalising
delete, every finalisation and every plain space change keeps.** -/
theorem copyThreadSpacesZombie_closed {ec : Concurrency.CoreId} {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64} {fhSrc : CSpaceAddr}
    (Q : SystemState → Prop)
    (hDel : ∀ (c : CSpaceAddr) (s s' : SystemState), Q s →
      cspaceDeleteSlotFinalising ec c s = .ok ((), s') → Q s')
    (hFin : ∀ (target : UInt64) (s : SystemState), Q s → Q (finaliseFinalObject target s))
    (hExch : ∀ (a b : SlotRef) (s : SystemState), Q s → s.slotNamesHolder a →
      s.slotNamesHolder b → Q (s.exchangeSlots a b))
    (hSet : ∀ s s', Q s → copyThreadSpaces ec s vtid cnSrc vrSrc cnData fhSrc = .ok s' → Q s')
    (hQ : Q st) (h : copyThreadSpacesZombie ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') :
    Q st' := by
  rcases copyThreadSpacesZombie_cases h with h1 | ⟨s, hR, rfl | h2⟩
  · exact hSet _ _ hQ h1
  · exact hR.closed Q hDel hFin hExch hQ
  · exact hSet _ _ (hR.closed Q hDel hFin hExch hQ) h2

/-- WS-ZA ZA5.3 part 8: **`.cspaceRevoke`'s check**, read before any write: the
source slot holds a capability. -/
@[inline] def cspaceRevokeAdmitted (addr : CSpaceAddr) (st : SystemState) : Bool :=
  (SystemState.lookupSlotCap st addr).isSome

/-- WS-SX SX53.3 part 2: **an admitted revocation's writes**: the delete loop
on the source's children (`deleteLoop`), which deletes the
source's first child, emptying a child that holds capabilities first, until the
source has none, and stops after `deleteWorkUnitLimit` units with its writes
committed. -/
def cspaceRevokePerformAt (executingCore : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  deleteLoop executingCore cnode slot true 0 st

/-- **An admitted revocation as its dispatch arm runs it**: the delete loop
from the revoke head with its ends answered as `deleteRunDone`,
`deleteRunPreempted` and `deleteRunStuck` (`cspaceRevokeRunR_eq`). -/
noncomputable def cspaceRevokeRunR (executingCore : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) : DeleteRunResult :=
  deleteLoopK deleteRunDone deleteRunPreempted deleteRunStuck executingCore cnode slot true 0 st

/-- The revocation arm's three ends, decomposed. -/
theorem cspaceRevokeRunR_eq (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot)
    (st : SystemState) :
    cspaceRevokeRunR ec cnode slot st =
      if deleteLoopStops ec cnode slot true 0 st then
        deleteRunPreempted (cspaceRevokePerformAt ec cnode slot st)
      else if deleteLoopIllegal ec cnode slot true 0 st then
        deleteRunStuck (cspaceRevokePerformAt ec cnode slot st)
      else deleteRunDone (cspaceRevokePerformAt ec cnode slot st) :=
  deleteLoopK_eq _ _ _ ec cnode slot true 0 st

/-- `cspaceRevokeRunR` as it runs: the loop's exits pushed
(`deleteExitReported`) and popped in the arm (`cspaceRevokeRunR_eq_reported`). -/
@[inline] def cspaceRevokeRunReported (executingCore : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) : DeleteRunResult :=
  deleteRunOfReport (deleteLoopReported executingCore cnode slot true 0 st)

@[csimp] theorem cspaceRevokeRunR_eq_reported : @cspaceRevokeRunR = @cspaceRevokeRunReported := by
  funext ec cnode slot st
  unfold cspaceRevokeRunR cspaceRevokeRunReported deleteLoopReported
  rw [deleteLoopK_map deleteRunOfReport, deleteRunOfReport_done, deleteRunOfReport_preempted,
    deleteRunOfReport_stuck]

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **`.cspaceRevoke`: revoke the capability in `addr`**, seL4's `cteRevoke`:
the source slot is looked up, then its first child deleted and finalised until
it has none (`cspaceRevokePerformAt`, the delete loop from its revocation head),
so every mapping a destroyed frame
capability recorded and every page table that lost its last capability is
torn down with the capability (`FinalisingDeleteChain.unmapped`).  The check
reads the state before any write, so the dispatcher runs the step through
`RefusalCarrying.ofCheckedRunRefusing` and the store is written in place. -/
def cspaceRevokeCdtFinalising (executingCore : Concurrency.CoreId) (addr : CSpaceAddr) :
    Kernel Unit :=
  fun st =>
    match SystemState.lookupSlotCap st addr with
    | some _ => .ok ((), cspaceRevokePerformAt executingCore addr.cnode addr.slot st)
    | none =>
      match st.getCNode? addr.cnode with
      | some _ => .error (.invalidCapability 0)
      | none => .error .objectNotFound

/-- An admitted revocation is its writes. -/
theorem cspaceRevokeCdtFinalising_of_admitted {ec : Concurrency.CoreId} {addr : CSpaceAddr}
    {st : SystemState} (h : cspaceRevokeAdmitted addr st = true) :
    cspaceRevokeCdtFinalising ec addr st =
      .ok ((), cspaceRevokePerformAt ec addr.cnode addr.slot st) := by
  unfold cspaceRevokeAdmitted at h
  unfold cspaceRevokeCdtFinalising
  cases hL : SystemState.lookupSlotCap st addr with
  | none => rw [hL] at h; cases h
  | some _ => rfl

/-- **A successful revocation witnesses an occupied source slot**: the tie that
keeps `cdtNodeIsRevocable` revocation's own precondition rather than a second
opinion about it. -/
theorem cspaceRevokeCdtFinalising_ok_implies_slot_occupied {ec : Concurrency.CoreId}
    {addr : CSpaceAddr} {st st' : SystemState}
    (h : cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) :
    (SystemState.lookupSlotCap st addr).isSome := by
  unfold cspaceRevokeCdtFinalising at h
  split at h
  · next hL => rw [hL]; rfl
  · split at h <;> cases h

/-- **A node `cdtNodeIsRevocable` refuses is a node no revocation can enter.**
Were an IPC transfer to install beneath it anyway, the edge would hang beneath a
slot that cannot be revoked, so nothing could destroy the installed
capability. -/
theorem cdtNodeIsRevocable_false_revoke_refuses (st : SystemState) (node : SlotRef)
    (hNot : cdtNodeIsRevocable st node = false) (ec : Concurrency.CoreId)
    (st' : SystemState) : cspaceRevokeCdtFinalising ec node st ≠ .ok ((), st') := by
  intro hOk
  have hOcc := cspaceRevokeCdtFinalising_ok_implies_slot_occupied hOk
  unfold cdtNodeIsRevocable at hNot
  rw [hOcc] at hNot
  cases hNot

/-- **What a successful finalising revocation is: a run of finalising
deletes.** -/
theorem cspaceRevokeCdtFinalising_chain (ec : Concurrency.CoreId) (addr : CSpaceAddr)
    (st st' : SystemState) (h : cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) :
    FinalisingDeleteChain ec st st' := by
  unfold cspaceRevokeCdtFinalising at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
    subst h
    exact deleteLoop_chain ec _ _ _ _ st
  · split at h <;> cases h

/-- **The finalising revocation keeps whatever every finalising delete keeps.**
The consumers' one argument: the revocation is a chain of them. -/
theorem cspaceRevokeCdtFinalising_closed {ec : Concurrency.CoreId} {addr : CSpaceAddr}
    {st st' : SystemState} (Q : SystemState → Prop)
    (hDel : ∀ (c : CSpaceAddr) (s s' : SystemState), Q s →
      cspaceDeleteSlotFinalising ec c s = .ok ((), s') → Q s')
    (hFin : ∀ (target : UInt64) (s : SystemState), Q s → Q (finaliseFinalObject target s))
    (hExch : ∀ (a b : SlotRef) (s : SystemState), Q s → s.slotNamesHolder a →
      s.slotNamesHolder b → Q (s.exchangeSlots a b))
    (hQ : Q st) (h : cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) : Q st' :=
  (cspaceRevokeCdtFinalising_chain ec addr st st' h).closed Q hDel hFin hExch hQ

/-- **The payoff: the finalising revocation keeps the teardown's state well
formed, and no page a capability it destroyed recorded survives it.**  Every
step is a finalising delete (`cspaceRevokeCdtFinalising_chain`), so each
destroyed capability's page is not live after the whole revocation
(`FinalisingDeleteChain.unmapped`). -/
theorem cspaceRevokeCdtFinalising_ok_unmapped (ec : Concurrency.CoreId) (addr : CSpaceAddr)
    (st st' : SystemState) (hW : teardownWellFormed st)
    (h : cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) :
    teardownWellFormed st' ∧
      ∀ (s s2 : SystemState) (c : CSpaceAddr), FinalisingDeleteChain ec st s →
        cspaceDeleteSlotFinalising ec c s = .ok ((), s2) → FinalisingDeleteChain ec s2 st' →
        ∀ (cap : Capability), s.slotCapAt c = some cap →
        ∀ (p : MappedPage), capabilityMappedPage s cap = some p → mappedPageLive st' p = false :=
  ⟨((cspaceRevokeCdtFinalising_chain ec addr st st' h).wellFormed hW).1,
   fun _ _ _ hPre hD hRest cap hCap p hP =>
     FinalisingDeleteChain.unmapped (hPre.wellFormed hW).1 hD hRest cap hCap p hP⟩

end SeLe4n.Kernel
