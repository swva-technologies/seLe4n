-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Platform.Boot.RootServerCoverage
import SeLe4n.Kernel.TableEntryLifecycle

/-!
# The root-server stage keeps the table entries agreeing

WS-SX SX53.3 part 3.3, second half: the root-server stage writes the entries
of the tables it installs (`rootServerTableLinks`, `rootServerTable`), as
seL4's `create_it_pt_cap` stores each table's entry in the table above it, so
the stage keeps the table entries agreeing
(`installRootServer_preserves_tableEntriesAgree`): every top-level entry of the
address space it writes was invalid, and its walks read the entries along the
one walk it links (`rootServerVSpace_entryWords`); every other walk reads what
it read (`rootServerObjects_entryWords_other`).

WS-SX SX53.3 part 3.5.3: the leaf clause too (`rootServerVSpace_leavesAgree`):
the address space, its top level invalid, mapped nothing before the stage
(`mappings_none_of_top_clear`), and gains the buffer's translation, whose
descriptor the level-3 table holds at the buffer's leaf entry, as seL4's
`map_it_frame_cap` stores the PTE; the buffer is page aligned by the
configuration's placement check (`rootServerBufferAligned_of_wellFormed`).
-/

namespace SeLe4n.Platform.Boot

open SeLe4n.Model
open SeLe4n.Model.Builder
open SeLe4n.Kernel
open SeLe4n.Kernel.Architecture

-- ============================================================================
-- What the root-server stage's address space maps
-- ============================================================================

/-- **An address space whose top level is invalid maps nothing**, where the leaf
entries agree with the translations. -/
theorem mappings_none_of_top_clear {st : SystemState} (hA : leafEntriesAgree st)
    {vsId : SeLe4n.ObjId} {vs : VSpaceRoot} (hV : st.objects[vsId]? = some (.vspaceRoot vs))
    (hBase : vs.tableBased = true) (hTop : ∀ j, vs.topEntries.entryIs j 0 0) (v : SeLe4n.VAddr) :
    vs.mappings[v]? = none := by
  cases hM : vs.mappings[v]? with
  | none => rfl
  | some e => exact absurd (walkTable_of_top_clear hV hTop _ _) (walk_of_mapped hA hV hBase hM)

/-- **The root task's address space agrees with its leaf entries**: its one
translation, the buffer's, is page aligned, and the one valid leaf entry its
walks read holds the buffer page's descriptor and epoch, as the address space
maps nothing else. -/
theorem rootServerVSpace_leavesAgree {st : SystemState} {r : RootServerReservation}
    {vsId : SeLe4n.ObjId} {vs : VSpaceRoot}
    (hNoMap : ∀ v : SeLe4n.VAddr, vs.mappings[v]? = none)
    (hAl : r.bufferVAddr.toNat % SeLe4n.pageBytes = 0)
    (hW : ∀ i, entryWords st vsId 4 i =
      if i = PageTableSlot.indexOf 4 r.bufferVAddr then rootServerEntryWords r 4 else (0, 0)) :
    (rootServerVSpace r vs).leavesAgree st vsId := by
  intro _
  have hM : ∀ v : SeLe4n.VAddr, v ≠ r.bufferVAddr → (rootServerVSpace r vs).mappings[v]? = none :=
    fun v hv => by
      rw [rootServerVSpace_mappings, SeLe4n.GhostMap.getElem?_eq_get?,
        SeLe4n.GhostMap.get?_insert_ne _ _ (Ne.symm hv)]
      exact hNoMap v
  have hMB : (rootServerVSpace r vs).mappings[r.bufferVAddr]? =
      some (r.pageAddr 0, rootServerBufferPerms) := by
    rw [rootServerVSpace_mappings, SeLe4n.GhostMap.getElem?_eq_get?,
      SeLe4n.GhostMap.get?_insert_self]
  have hD : mappingDescriptorWord (rootServerVSpace r vs) r.bufferVAddr =
      userPageDescriptorValue (r.pageAddr 0) rootServerBufferPerms := by
    unfold mappingDescriptorWord VSpaceRoot.lookup
    rw [hMB]
  have hEB : mappingEpochWord (rootServerVSpace r vs) r.bufferVAddr = 1 :=
    mappingEpochWord_of_some (n := 1) hMB
      (by rw [rootServerVSpace_mappingEpochs, SeLe4n.GhostMap.getElem?_eq_get?,
        SeLe4n.GhostMap.get?_insert_self])
  refine ⟨fun v e hv => ?_, fun v hv => ?_⟩
  · by_cases hb : v = r.bufferVAddr
    · subst hb; exact hAl
    · rw [hM v hb] at hv; cases hv
  · rw [hW]
    by_cases hb : v = r.bufferVAddr
    · subst hb
      rw [ite_eq_left (show leafEntryIndex r.bufferVAddr = PageTableSlot.indexOf 4 r.bufferVAddr from rfl)]
      exact Prod.ext hD.symm hEB.symm
    · rw [ite_eq_right (show leafEntryIndex v ≠ PageTableSlot.indexOf 4 r.bufferVAddr from
        fun hi => hb (leafEntryIndex_inj hv hAl hi)), mappingWords_of_unmapped (hM v hb)]

/-- **A well-formed configuration's root-server buffer is page aligned**
(`rootServerVAddrPlaced`, inside the fifteenth `wellFormed` conjunct). -/
theorem rootServerBufferAligned_of_wellFormed {config : PlatformConfig}
    (h : config.wellFormed = true) :
    ∀ r, config.rootServer = some r → r.bufferVAddr.toNat % SeLe4n.pageBytes = 0 := by
  intro r hr
  have hP : rootServerPlaced config = true := by
    simp_all only [PlatformConfig.wellFormed, Bool.and_eq_true]
  simp only [rootServerPlaced, hr, rootServerVAddrPlaced, Bool.and_eq_true, beq_iff_eq] at hP
  exact hP.2.1

/-- **The root server's stage at a reservation keeps the table entries
agreeing**: every top-level entry of the address space it writes was invalid,
so it mapped nothing; it gains the three tables with their links written
(`rootServerVSpace_entryWords`) and the buffer's translation with its leaf entry
written (`rootServerVSpace_leavesAgree`); every other walk reads what it read;
the tables it stores are installed. -/
theorem installRootServerAt_preserves_tableEntriesAgree (r : RootServerReservation)
    (ist : IntermediateState) (hR : tableRefsRecorded ist.state)
    (hAl : r.bufferVAddr.toNat % SeLe4n.pageBytes = 0) (hA : tableEntriesAgree ist.state) :
    tableEntriesAgree (installRootServerAt r ist).state := by
  rcases installRootServerAt_cases r ist with e | ⟨t, cn, vs, hT, hCn, hV, hI, e⟩
  · rw [e]; exact hA
  have hObj : ∀ k, (installRootServerAt r ist).state.objects[k]? =
      rootServerObjects r t cn vs (fun k => ist.state.objects[k]?) k := fun k => by
    rw [e, recordBootPhysicalWrites_objects, createEntries_rootServerEntries_objects hT hCn hV hI]
  generalize (installRootServerAt r ist).state = st' at hObj ⊢
  obtain ⟨-, hFresh, hBase, hTop, -, -, -, -, -, hCanon, -, hId, -⟩ := rootServerInstallable_spec hI
  have hTB : vs.tableBased = true := by
    cases hb : vs.tableBased with
    | true => rfl
    | false => simp [VSpaceRoot.tableBase, hb] at hBase
  have hVs : st'.objects[t.vspaceRoot]? = some (.vspaceRoot (rootServerVSpace r vs)) := by
    rw [hObj]; exact rootServerObjects_vspace hT hCn hV hI _
  have hTab : ∀ l, 1 ≤ l → l ≤ 3 →
      st'.objects[r.objId l]? = some (.pageTable (rootServerTable r t.vspaceRoot l)) :=
    fun l h1 h3 => by rw [hObj]; exact rootServerObjects_table _ h1 h3
  have hWords := @rootServerVSpace_entryWords st' r t.vspaceRoot vs hVs hBase hTop hCanon.1 hId hTab
  have hOther := fun (rid : SeLe4n.ObjId) (hk : rid ≠ t.vspaceRoot) (l i : Nat) (h1 : 1 ≤ l) =>
    rootServerObjects_entryWords_other hT hCn hV hI hObj hR hk h1 i
  refine ⟨⟨fun k l i h1 h3 => ?_, rootServerObjects_clearTablesInvalid hT hCn hV hI hObj hA.1.2.1,
    fun p hp => ?_⟩, fun k R hr => ?_⟩
  · by_cases hk : k = t.vspaceRoot
    · subst hk
      rw [hWords h1 (by omega)]
      by_cases hi : i = PageTableSlot.indexOf l r.bufferVAddr
      · have hE : rootServerEntryWords r l =
            (tableDescriptorWord (r.pageAddr l), (r.objId l).word64) := by
          unfold rootServerEntryWords; rw [ite_eq_left h3]; rfl
        have hG : st'.getPageTable? ⟨(r.objId l).word⟩ = some (rootServerTable r t.vspaceRoot l) :=
          (SystemState.getPageTable?_eq_some_iff _ _ _).2 (hTab l h1 h3)
        rw [ite_eq_left hi, hE]
        unfold linkDescriptor
        dsimp only
        rw [SeLe4n.ObjId.word64_toUInt32]
        rw [ite_eq_right (hId l (by unfold rootServerPages; omega)), hG]
        dsimp only
        rw [rootServerTable_base]
        rfl
      · rw [ite_eq_right hi]; exact (linkDescriptor_zero _).symm
    · rw [hOther k hk l i h1, hA.1.1 k l i h1 h3, ← walkTable_eq_words h1 h3]
      refine (linkDescriptor_congr fun h0 => ?_).symm
      obtain ⟨p, _, hp, -⟩ := hR k l i h0
      rw [(SystemState.getPageTable?_eq_some_iff _ _ _).2 hp,
        (SystemState.getPageTable?_eq_some_iff _ _ _).2
          (rootServerObjects_pageTable_old hT hCn hV hI hObj hp)]
  · rcases rootServerObjects_cases r t cn vs (fun k => ist.state.objects[k]?) ⟨0⟩ with
      h | ⟨i, hi, h⟩ | h | h | h
    · rw [hObj, h] at hp; exact hA.1.2.2 p hp
    · exact hId i hi (congrArg SeLe4n.ObjId.word h).symm
    · rw [h, hVs] at hp; cases hp
    · rw [hObj, h, rootServerObjects_cnode hT hCn hV hI] at hp; cases hp
    · rw [hObj, h, rootServerObjects_thread hT hCn hV hI] at hp; cases hp
  · by_cases hk : k = t.vspaceRoot
    · subst hk
      rw [hVs] at hr; cases hr
      exact rootServerVSpace_leavesAgree (mappings_none_of_top_clear hA.2 hV hTB hTop) hAl
        (hWords (by decide) (by decide))
    · have hO : ist.state.objects[k]? = some (.vspaceRoot R) := by
        rw [hObj] at hr
        rcases rootServerObjects_cases r t cn vs (fun k => ist.state.objects[k]?) k with
          h | ⟨i, hi, h⟩ | h | h | h
        · rw [h] at hr; exact hr
        · subst h
          rcases (by unfold rootServerPages at hi; omega : i = 0 ∨ 1 ≤ i ∧ i ≤ 3) with rfl | ⟨h1, h3⟩
          · rw [rootServerObjects_frame] at hr; cases hr
          · rw [rootServerObjects_table _ h1 h3] at hr; cases hr
        · exact absurd h hk
        · rw [h, rootServerObjects_cnode hT hCn hV hI] at hr; cases hr
        · rw [h, rootServerObjects_thread hT hCn hV hI] at hr; cases hr
      intro hB
      obtain ⟨hAl', hL⟩ := hA.2 k R hO hB
      exact ⟨hAl', fun v hv => (hOther k hk 4 _ (by decide)).trans (hL v hv)⟩

/-- **The root server's stage keeps the table entries agreeing**, its
reservation's buffer page aligned (`rootServerBufferAligned_of_wellFormed`). -/
theorem installRootServer_preserves_tableEntriesAgree (config : PlatformConfig)
    (ist : IntermediateState) (hR : tableRefsRecorded ist.state)
    (hAl : ∀ r, config.rootServer = some r → r.bufferVAddr.toNat % SeLe4n.pageBytes = 0)
    (hA : tableEntriesAgree ist.state) :
    tableEntriesAgree (installRootServer config ist).state := by
  unfold installRootServer
  split
  · exact hA
  · next r hr => exact installRootServerAt_preserves_tableEntriesAgree r ist hR (hAl r hr) hA

end SeLe4n.Platform.Boot
