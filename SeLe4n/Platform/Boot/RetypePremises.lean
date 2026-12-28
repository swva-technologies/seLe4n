-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Platform.Boot.HardwareMemory
import SeLe4n.Kernel.Lifecycle.Invariant.CarvePlacement
import SeLe4n.Kernel.MappingRecordStage.PageSteps

/-!
# The boot establishes the retype's page premises

WS-UC UC8.  A retype's page step rests on two named premises
(`retypePagePremises`): the bytes it hands out lie in no page an object owns
(R1, `retypeHandOutOwnsNoPage`), and they are required zero through its source
alone (R2, `retypeHandOutRequiredAtSourceOnly`).  The started boot establishes
both.

* **R1.**  Every page an object of the started boot owns is clear of every
  configured untyped (`bootPageClear`): a configured root's table page, a page
  the kernel's boot root maps and the root server's four pages are each placed
  so by a boot check, and no later boot stage gives an object a page of its own
  but the root server's (`bootFromPlatformCheckedStartedFor_ownedPagesClear`).
  Every untyped the started boot holds is a configured one.
* **R2.**  Every untyped capability the boot hands out is full
  (`bootFromPlatformCheckedStartedFor_untypedCapsFull`), so no byte of any
  region lies above a capability's free index.
-/

namespace SeLe4n.Platform.Boot

open SeLe4n.Model
open SeLe4n.Kernel

/-- **Every page an object of `st` owns is clear of every configured untyped.** -/
def ownedPagesClear (config : PlatformConfig) (st : SystemState) : Prop :=
  ∀ (oid : SeLe4n.ObjId) (o : KernelObject) (p : SeLe4n.PAddr),
    st.objects[oid]? = some o → o.ownsPage p → bootPageClear config p

/-- A step whose every owned page an earlier state's object owned keeps the
fact. -/
theorem ownedPagesClear_of_back {config : PlatformConfig} {st st' : SystemState}
    (hBack : ∀ (oid : SeLe4n.ObjId) (o : KernelObject) (p : SeLe4n.PAddr),
      st'.objects[oid]? = some o → o.ownsPage p →
      ∃ o', st.objects[oid]? = some o' ∧ o'.ownsPage p)
    (h : ownedPagesClear config st) : ownedPagesClear config st' := fun oid o p hO hp => by
  obtain ⟨o', hO', hp'⟩ := hBack oid o p hO hp
  exact h oid o' p hO' hp'

/-- An object agreeing off its derivation links owns what it owned: only a
CNode or a thread differs, and neither owns a page. -/
theorem ownsPage_back_of_agreesOffLinks {st st' : SystemState} {oid : SeLe4n.ObjId}
    (hA : SystemState.objectAgreesOffDerivationLinksAt st' st oid) {o : KernelObject}
    {p : SeLe4n.PAddr} (hO : st'.objects[oid]? = some o) (hp : o.ownsPage p) :
    ∃ o', st.objects[oid]? = some o' ∧ o'.ownsPage p := by
  rcases hA with e | ⟨-, cn', -, h', -⟩ | ⟨-, t', -, h', -⟩
  · exact ⟨o, e ▸ hO, hp⟩
  · rw [hO] at h'; cases h'; exact hp.elim
  · rw [hO] at h'; cases h'; exact hp.elim

/-- ...and so does one agreeing off its derivation metadata. -/
theorem ownsPage_back_of_agreesOffMetadata {st st' : SystemState} {oid : SeLe4n.ObjId}
    (hA : SystemState.objectAgreesOffDerivationMetadataAt st' st oid) {o : KernelObject}
    {p : SeLe4n.PAddr} (hO : st'.objects[oid]? = some o) (hp : o.ownsPage p) :
    ∃ o', st.objects[oid]? = some o' ∧ o'.ownsPage p := by
  rcases hA with e | ⟨-, cn', -, h', -⟩ | ⟨-, t', -, h', -⟩
  · exact ⟨o, e ▸ hO, hp⟩
  · rw [hO] at h'; cases h'; exact hp.elim
  · rw [hO] at h'; cases h'; exact hp.elim

/-- **The idle-storing boot's owned pages are clear**: what
`bootFromPlatformCheckedWithIdleThreadsFor_ok_pagesClear` says of each kind. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_ok_ownedPagesClear
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist) :
    ownedPagesClear config ist.state := by
  intro oid o p hO hp
  obtain ⟨hF, hT, hV⟩ := bootFromPlatformCheckedWithIdleThreadsFor_ok_pagesClear cores config ist h
    oid o hO
  cases o with
  | frame f => exact absurd rfl (hF f)
  | pageTable t => exact absurd rfl (hT t)
  | vspaceRoot r =>
    obtain ⟨h1, h2⟩ := hV r rfl
    rcases hp with hp | ⟨v, perms, hp⟩
    · exact h1 p hp
    · exact h2 v p perms hp
  | _ => exact hp.elim

/-- **The starts give no object a page**: each rewrites a thread. -/
theorem startInitialThreads_ownedPagesClear (config : PlatformConfig) (L : List SeLe4n.ThreadId)
    (ist ist' : IntermediateState) (h : startInitialThreads L ist = .ok ist')
    (hP : ownedPagesClear config ist.state) : ownedPagesClear config ist'.state :=
  startInitialThreads_induct (fun i => ownedPagesClear config i.state)
    (fun i tid _ hI => ownedPagesClear_of_back (fun oid o p hO hp => by
      rcases startInitialThreadOnCore_objects_cases i.state tid i.hAllTables.objects.1 oid o hO
        with e | ⟨-, t', -, rfl, -⟩
      · exact ⟨o, e, hp⟩
      · exact hp.elim) hI)
    L ist ist' h hP

/-- **The interrupt nodes own no page**: each is a CNode. -/
theorem installIrqNodes_ownedPagesClear {config : PlatformConfig} {n : Nat}
    {ist : IntermediateState} (hFresh : irqNodesFresh n ist.state = true)
    (hP : ownedPagesClear config ist.state) : ownedPagesClear config (installIrqNodes n ist).state :=
  ownedPagesClear_of_back (fun oid o p hO hp => by
    rcases installIrqNodes_objects_cases hFresh oid with e | ⟨-, e⟩
    · exact ⟨o, e ▸ hO, hp⟩
    · rw [hO] at e; cases e; exact hp.elim) hP

/-- **What the root server's stage gives an object of its own**: a page its
state's object owned, or one of the reservation's four pages — the buffer
frame's, a table's, or the buffer page its address space now maps. -/
theorem installRootServer_ownsPage_back (config : PlatformConfig) (ist : IntermediateState)
    (oid : SeLe4n.ObjId) (o : KernelObject) (p : SeLe4n.PAddr)
    (hO : (installRootServer config ist).state.objects[oid]? = some o) (hp : o.ownsPage p) :
    (∃ o', ist.state.objects[oid]? = some o' ∧ o'.ownsPage p) ∨
      ∃ r, config.rootServer = some r ∧ ∃ l, l < rootServerPages ∧ p = r.pageAddr l := by
  unfold installRootServer at hO
  split at hO
  · exact .inl ⟨o, hO, hp⟩
  · next r hr =>
    rcases installRootServerAt_cases r ist with e | ⟨t, cn, vs, hT, hC, hV, hI, e⟩
    · rw [e] at hO; exact .inl ⟨o, hO, hp⟩
    · rw [e, recordBootPhysicalWrites_objects,
        createEntries_rootServerEntries_objects hT hC hV hI] at hO
      unfold rootServerObjects at hO
      split at hO
      · cases hO; exact .inr ⟨r, hr, 0, by decide, hp⟩
      split at hO
      · cases hO
        exact .inr ⟨r, hr, 1, by decide, by rw [← rootServerTable_base r t.vspaceRoot 1]; exact hp⟩
      split at hO
      · cases hO
        exact .inr ⟨r, hr, 2, by decide, by rw [← rootServerTable_base r t.vspaceRoot 2]; exact hp⟩
      split at hO
      · cases hO
        exact .inr ⟨r, hr, 3, by decide, by rw [← rootServerTable_base r t.vspaceRoot 3]; exact hp⟩
      split at hO
      · next hk =>
        cases hO
        rcases hp with hp | ⟨v, perms, hp⟩
        · refine .inl ⟨.vspaceRoot vs, hk ▸ hV, .inl ?_⟩
          rw [← hp]
          simp only [rootServerVSpace, VSpaceRoot.tableBase_withEpochs,
            VSpaceRoot.tableBase_withMappings, rootServerTableLinks, tableBase_withTopEntry]
        · unfold VSpaceRoot.lookup at hp
          rw [show (rootServerVSpace r vs).mappings[v]? = (rootServerVSpace r vs).mappings.get? v
            from rfl, rootServerVSpace_mappings, GhostMap.get?_insert] at hp
          split at hp
          · cases hp; exact .inr ⟨r, hr, 0, by decide, rfl⟩
          · exact .inl ⟨.vspaceRoot vs, hk ▸ hV, .inr ⟨v, perms, hp⟩⟩
      split at hO
      · cases hO; exact hp.elim
      split at hO
      · cases hO; exact hp.elim
      · exact .inl ⟨o, hO, hp⟩

/-- **A byte of a page that ends inside the address space lies in the page**:
its offset from the page's base, taken in machine words, does not wrap. -/
theorem page_bounds_of_offset {a p : SeLe4n.PAddr} (hw : (a.word - p.word).toNat < SeLe4n.pageBytes)
    (hp : p.toNat + SeLe4n.pageBytes ≤ 2 ^ 64) :
    p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + SeLe4n.pageBytes := by
  have hp' : p.word.toNat = p.toNat := rfl
  have ha' : a.word.toNat = a.toNat := rfl
  have hE : a.word = (a.word - p.word) + p.word := (UInt64.sub_add_cancel _ _).symm
  have hN := congrArg UInt64.toNat hE
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)] at hN
  omega

/-- **The started boot's owned pages are clear.** -/
theorem bootFromPlatformCheckedStartedFor_ownedPagesClear
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    ownedPagesClear config ist.state := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  obtain ⟨_, hCk⟩ := bootFromPlatformCheckedWithIdleThreadsFor_ok_checked cores config base hBase
  have hFresh := bootFromPlatformCheckedStartedFor_irqNodesFresh cores config base started hBase hStart
  have h1 := startInitialThreads_ownedPagesClear config _ _ _ hStart
    (bootFromPlatformCheckedWithIdleThreadsFor_ok_ownedPagesClear cores config base hBase)
  have h2 := installIrqNodes_ownedPagesClear hFresh h1
  have h3 : ownedPagesClear config
      (installRootServer config (installIrqNodes (irqNodeLineCount config) started)).state :=
    fun oid o p hO hp => by
      rcases installRootServer_ownsPage_back config _ oid o p hO hp with
        ⟨o', hO', hp'⟩ | ⟨r, hr, l, hl, rfl⟩
      · exact h2 oid o' p hO' hp'
      · exact bootPageClear_of_rootServer hCk hr hl
  have hMF := markBootUntypedsFull_frame config
    (installRootServer config (installIrqNodes (irqNodeLineCount config) started))
  have h4 := ownedPagesClear_of_back
    (fun oid o p hO hp => ownsPage_back_of_agreesOffMetadata (hMF.agree oid) hO hp) h3
  have hA := linkBootCapabilities_agree config (markBootUntypedsFull config
    (installRootServer config (installIrqNodes (irqNodeLineCount config) started)))
  exact ownedPagesClear_of_back
    (fun oid o p hO hp => ownsPage_back_of_agreesOffLinks (hA oid) hO hp) h4

/-- **Every untyped the started boot holds is a configured one**: no stage
after the idle boot writes an untyped record. -/
theorem bootFromPlatformCheckedStartedFor_untyped_of_config
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist)
    (oid : SeLe4n.ObjId) (ut : UntypedObject) (hO : ist.state.objects[oid]? = some (.untyped ut)) :
    ∃ e ∈ config.initialObjects, e.obj = .untyped ut := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  have hFresh := bootFromPlatformCheckedStartedFor_irqNodesFresh cores config base started hBase hStart
  have hS : started.state.getUntyped? = base.state.getUntyped? :=
    startInitialThreads_induct (fun i => i.state.getUntyped? = base.state.getUntyped?)
      (fun i tid _ hP => by
        show (startInitialThreadOnCore i.state tid).getUntyped? = _
        rw [startInitialThreadOnCore_getUntyped? i.state tid i.hAllTables.objects.1]; exact hP)
      _ _ _ hStart rfl
  have hMF := markBootUntypedsFull_frame config
    (installRootServer config (installIrqNodes (irqNodeLineCount config) started))
  have hA := linkBootCapabilities_agree config (markBootUntypedsFull config
    (installRootServer config (installIrqNodes (irqNodeLineCount config) started)))
  have hU := (SystemState.getUntyped?_eq_some_iff _ _ _).mpr hO
  rw [hA.getUntyped?] at hU
  have hM := (hMF.other oid _ (fun _ e => by cases e)).mp
    ((SystemState.getUntyped?_eq_some_iff _ _ _).mp hU)
  have hU' := (SystemState.getUntyped?_eq_some_iff _ _ _).mpr hM
  rw [installRootServer_getUntyped?, installIrqNodes_getUntyped? hFresh, hS] at hU'
  obtain ⟨e, he, -, hE⟩ := bootFromPlatformCheckedWithIdleThreadsFor_ok_untyped_of_config
    cores config base hBase oid ut ((SystemState.getUntyped?_eq_some_iff _ _ _).mp hU')
  exact ⟨e, he, hE⟩

/-- **WS-UC UC8: R1 holds at boot** — no byte of any untyped the started boot
holds lies in a page an object owns, whatever the retype's free index. -/
theorem bootFromPlatformCheckedStartedFor_retypeHandOutOwnsNoPage
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist)
    (src : CSpaceAddr) : retypeHandOutOwnsNoPage ist.state src := by
  intro _ utId ut _ _ hu _ _ a ha1 ha2 ⟨oid, o, p, hO, hp, hw⟩
  obtain ⟨e, he, hE⟩ := bootFromPlatformCheckedStartedFor_untyped_of_config cores config ist h
    utId ut hu
  obtain ⟨hEnd, hCl⟩ := bootFromPlatformCheckedStartedFor_ownedPagesClear cores config ist h
    oid o p hO hp
  have hc := hCl e he ut hE
  have hB := page_bounds_of_offset hw hEnd
  omega

/-- **WS-UC UC8: the carve placement holds at boot** — no page an object owns
meets any untyped the started boot holds, and no untyped records a child. -/
theorem bootFromPlatformCheckedStartedFor_carvePlacement
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    carvePlacement ist.state := by
  refine ⟨fun utId ut a hu _ ha1 ha2 ⟨oid, o, p, hO, hp, hw⟩ => ?_,
    (bootFromPlatformCheckedStartedFor_untypedMemoryInvariant cores config ist h).2.1⟩
  obtain ⟨e, he, hE⟩ := bootFromPlatformCheckedStartedFor_untyped_of_config cores config ist h
    utId ut hu
  obtain ⟨hEnd, hCl⟩ := bootFromPlatformCheckedStartedFor_ownedPagesClear cores config ist h
    oid o p hO hp
  have hc := hCl e he ut hE
  have hB := page_bounds_of_offset hw hEnd
  omega

/-- **WS-UC UC8: the page invariant holds at boot** — no page an object owns
meets any untyped the started boot holds, so none lies above a free index. -/
theorem bootFromPlatformCheckedStartedFor_pagesBelowFreeIndex
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    pagesBelowFreeIndex ist.state := by
  rintro a ⟨oid, o, p, hO, hp, hw⟩ ⟨_, _, utId, ut, _, _, hu, _, ha1, ha2⟩
  obtain ⟨e, he, hE⟩ := bootFromPlatformCheckedStartedFor_untyped_of_config cores config ist h
    utId ut hu
  obtain ⟨hEnd, hCl⟩ := bootFromPlatformCheckedStartedFor_ownedPagesClear cores config ist h
    oid o p hO hp
  have hc := hCl e he ut hE
  have hB := page_bounds_of_offset hw hEnd
  omega

/-- **WS-UC UC8: R2 holds at boot** — every untyped capability the boot hands
out is full, so no byte lies above any capability's free index. -/
theorem bootFromPlatformCheckedStartedFor_retypeHandOutRequiredAtSourceOnly
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist)
    (src : CSpaceAddr) : retypeHandOutRequiredAtSourceOnly ist.state src := by
  intro _ _ _ _ _ _ a _ _ r c oid u hc ht hO _ h1 h2
  have hF := bootFromPlatformCheckedStartedFor_capsFull cores config ist h r c oid u hc ht hO
  omega

/-- **WS-UC UC8: the started boot establishes the retype's page premises**
(`retypePagePremises`): the capability bundle, every region inside the address
space, and R1 and R2 through every slot. -/
theorem bootFromPlatformCheckedStartedFor_retypePagePremises
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (hNodup : cores.Nodup) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    retypePagePremises ist.state :=
  ⟨(bootFromPlatformCheckedStartedFor_proofLayerInvariantBundle cores hNodup config ist h).2.1,
    bootFromPlatformCheckedStartedFor_untypedRegionsFit cores config ist h,
    fun src => ⟨bootFromPlatformCheckedStartedFor_retypeHandOutOwnsNoPage cores config ist h src,
      bootFromPlatformCheckedStartedFor_retypeHandOutRequiredAtSourceOnly cores config ist h src⟩⟩

/-- **...and so does the state a run starts from**, the boot's with its ledger
drained (`bootFromPlatformCheckedStartedFor_hwRunStart`): the drain touches no
object, capability or tree. -/
theorem bootFromPlatformCheckedStartedFor_retypePagePremises_drained
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (hNodup : cores.Nodup) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    retypePagePremises (Architecture.clearPhysicalWrites ist.state) :=
  bootFromPlatformCheckedStartedFor_retypePagePremises cores hNodup config ist h

end SeLe4n.Platform.Boot
