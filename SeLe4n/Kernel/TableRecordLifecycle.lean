-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.MappingRecordPreservation
import SeLe4n.Kernel.Capability.FrameFinalise

/-!
# The retype, the delete and the map keep every table recorded

WS-SX SX53.3 part 3.2: every table a hardware walk finds records the position
it was found at (`Architecture.tableRefsRecorded`), across the carve, the
finalising delete, the revocation and the live map and unmap arms.  A carve
stores its child at an id no object held, so no walk finds the child: a new
root's top level is invalid and no entry names a table that was not there.  The
delete's finalisation only lets entries fall, and its retire erases a page
table only through the table's own final capability
(`slotRetireTarget_pageTable`), which the finalisation has detached from its
root, so no walk finds the table it erases.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture

/-- **A store over an object that is no page table, of an object that is
neither a root nor a page table, keeps every table recorded.** -/
theorem tableRefsRecorded_store {st st' : SystemState} {oid : SeLe4n.ObjId}
    {old obj : KernelObject} (hInv : tableRefsRecorded st) (hObjInv : st.objects.invExt)
    (hOld : st.objects[oid]? = some old) (hNO : ∀ pt, old ≠ .pageTable pt)
    (hNR : ∀ r, obj ≠ .vspaceRoot r) (hNP : ∀ pt, obj ≠ .pageTable pt)
    (hStore : storeObject oid obj st = .ok ((), st')) : tableRefsRecorded st' :=
  tableRefsRecorded_storeOther hInv hObjInv
    (objectsFall_storeObject hOld hStore (fun r h => absurd h (hNR r)) (fun t h => absurd h (hNP t)))
    (fun pt e => hNO pt (Option.some.inj (hOld.symm.trans e))) hStore

/-- **A store at an id no object held, of a root whose top level is invalid or
of any other object, keeps every table recorded**: no walk found a table
there. -/
theorem tableRefsRecorded_storeFresh {st st' : SystemState} {oid : SeLe4n.ObjId}
    {obj : KernelObject} (hInv : tableRefsRecorded st) (hObjInv : st.objects.invExt)
    (hFresh : st.objects[oid]? = none)
    (hTop : ∀ root, obj = .vspaceRoot root → ∀ j, root.topEntries.entryIs j 0 0)
    (hStore : storeObject oid obj st = .ok ((), st')) : tableRefsRecorded st' := by
  have hNe := fun j (hj : j ≠ oid) => storeObject_objects_ne _ _ _ _ _ hj hObjInv hStore
  refine tableRefsRecorded_of_fall hInv
    (fun r l i _ => walkTable_of_freshObject hInv hFresh (storeObject_get_self hStore) hNe hTop r l i)
    (fun r l i _ pt hp => ⟨pt, (hNe _ fun e => ?_).trans hp, rfl⟩)
  rw [e, hFresh] at hp; cases hp

/-- **Objects agreeing off the derivation links hold the same roots and page
tables**, so the fact carries across. -/
theorem tableRefsRecorded_of_agree {st st' : SystemState}
    (h : SystemState.objectsAgreeOffDerivationLinks st' st) (hT : tableRefsRecorded st) :
    tableRefsRecorded st' := by
  have hPT : ∀ (oid : SeLe4n.ObjId) (pt : PageTableObject),
      st'.objects[oid]? = some (.pageTable pt) ↔ st.objects[oid]? = some (.pageTable pt) := by
    intro oid pt
    rcases h oid with hE | ⟨cn, cn', h1, h2, -⟩ | ⟨t, t', h1, h2, -⟩
    · rw [hE]
    · rw [h1, h2]; exact ⟨fun e => (KernelObject.noConfusion (Option.some.inj e)),
        fun e => (KernelObject.noConfusion (Option.some.inj e))⟩
    · rw [h1, h2]; exact ⟨fun e => (KernelObject.noConfusion (Option.some.inj e)),
        fun e => (KernelObject.noConfusion (Option.some.inj e))⟩
  exact tableRefsRecorded_of_objectsFall hT
    ⟨fun id r' hr => ⟨r', (vspaceRoot_iff_of_agree h id r').1 hr, rootFalls.refl r'⟩,
      fun id t' ht => ⟨t', (hPT id t').1 ht, entriesFall.refl _⟩⟩
    (fun id pt hp => ⟨pt, (hPT id pt).2 hp, rfl⟩)

/-- **A carved address space's top level is invalid**: only a carved address
space is a root, and it is carved with every entry invalid. -/
theorem CarveRequest.object_rootTopClear (untypedId childId : SeLe4n.ObjId)
    (ut : UntypedObject) (idx : Nat) (req : CarveRequest) :
    ∀ root, req.object untypedId childId ut idx = .vspaceRoot root →
      ∀ j, root.topEntries.entryIs j 0 0 := by
  intro root hR
  cases req <;> simp only [CarveRequest.object] at hR <;> (try cases hR) <;>
    exact TableEntries.fresh_entryIs ()

/-- **The carve keeps every table recorded**: its untyped's watermark, its
child at an id no object held (a root whose top level is invalid, or an object
no walk finds), the free index and the capability insert in CNodes, the scrub
of memory alone, and the derivation edge's link words. -/
theorem untypedRetypeObject_preserves_tableRefsRecorded {src dst : CSpaceAddr}
    {childId : SeLe4n.ObjId} {req : CarveRequest} {st st' : SystemState}
    (hInv : st.objects.invExt) (hIdFresh : carveIdFresh st src childId)
    (hT : tableRefsRecorded st)
    (h : untypedRetypeObject src childId dst req st = .ok ((), st')) : tableRefsRecorded st' := by
  obtain ⟨utCap, untypedId, ut, st1, st2, _, _, _, hRt, hIns, rfl⟩ :=
    untypedRetypeObject_ok_decompose src dst childId req st st' hInv hIdFresh h
  have hFresh := untypedStage_childId_fresh src untypedId childId _ _ st st1 hRt
  obtain ⟨ut₀, ut', cap, stUt, _, stCh, cn, hUt, _, _, _, _, _, _, _, _, _, hStUt, hStCh, hOCh,
    hStIdx⟩ := untypedStage_ok_stores st st1 src untypedId childId _ _ hInv hRt
  have hNe : childId ≠ untypedId := by
    intro h; rw [h, hUt] at hFresh; simp at hFresh
  have hChildNone : stUt.objects[childId]? = none := by
    rw [storeObject_objects_ne _ _ _ _ _ hNe hInv hStUt]
    cases h : st.objects[childId]? with
    | none => rfl
    | some _ => rw [h] at hFresh; simp at hFresh
  have hInvUt := storeObject_preserves_objects_invExt _ _ _ _ hInv hStUt
  have hInvCh := storeObject_preserves_objects_invExt _ _ _ _ hInvUt hStCh
  have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hInvCh hStIdx
  have k1 := tableRefsRecorded_store hT hInv hUt (fun _ e => by cases e) (fun _ e => by cases e)
    (fun _ e => by cases e) hStUt
  have k2 := tableRefsRecorded_storeFresh k1 hInvUt hChildNone
    (CarveRequest.object_rootTopClear _ _ _ _ _) hStCh
  have k3 := tableRefsRecorded_store k2 hInvCh hOCh (fun _ e => by cases e)
    (fun _ e => by cases e) (fun _ e => by cases e) hStIdx
  have hZ := CarveRequest.scrub_objects st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap)) req
  have hInvZ : (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap))).objects.invExt := by
    rw [hZ]; exact hInv1
  obtain ⟨cnI, hCn, _, _, hS⟩ := cspaceInsertSlot_ok_decompose _ _ dst _ hIns
  have hCnO := (SystemState.getCNode?_eq_some_iff _ _ cnI).mp hCn
  have k4 := tableRefsRecorded_store (tableRefsRecorded_of_objects hZ k3) hInvZ hCnO
    (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e) hS
  have hInv2 := storeObject_preserves_objects_invExt _ _ _ _ hInvZ hS
  exact tableRefsRecorded_of_agree
    (SystemState.cdtAddChild_agreeObjects hInv2 src dst .retype).1 k4

/-- **The live `.untypedRetype` arm keeps every table recorded.** -/
theorem untypedRetypeFromCap_preserves_tableRefsRecorded {tid : SeLe4n.ThreadId}
    {ec : Concurrency.CoreId} {srcAddr : SeLe4n.CPtr} {root? : Option SeLe4n.CPtr}
    {args? : Except KernelError SeLe4n.Kernel.Architecture.SyscallArgDecode.UntypedRetypeArgs}
    {st st' : SystemState} (hReady : st.retypeReady) (hInv : st.objects.invExt)
    (hT : tableRefsRecorded st)
    (h : untypedRetypeFromCap tid ec srcAddr root? args? st = .ok ((), st')) :
    tableRefsRecorded st' :=
  ((untypedRetypeFromCap_chain hReady h).preserves
    (P := fun s => s.objects.invExt ∧ tableRefsRecorded s)
    (fun hP hF hS => ⟨untypedRetypeObject_preserves_objects_invExt hP.1 hF hS,
      untypedRetypeObject_preserves_tableRefsRecorded hP.1 hF hP.2 hS⟩)
    (fun _ hP => hP) ⟨hInv, hT⟩).2

/-- **The finalisation keeps every table recorded**: it only lets entries fall
(seL4's `unmapPageTable` clears the parent entry; the deeper tables' records go
stale and no walk reaches them), and a table it writes keeps its record. -/
theorem finaliseDestroyedCapabilities_preserves_tableRefsRecorded (ec : Concurrency.CoreId)
    (named : List SeLe4n.ObjId) (pages : List MappedPage) {st st' : SystemState}
    (hW : teardownWellFormed st) (hInv : tableRefsRecorded st)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) :
    tableRefsRecorded st' := by
  obtain ⟨-, hOnly, -⟩ := finaliseDestroyedCapabilities_ok_frame ec named pages st st' hW.1 h
  rw [finaliseDestroyedCapabilities_eq_ok_state] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  unfold finaliseDestroyedCapabilitiesState at hOnly ⊢
  obtain ⟨hW1, -, hF1, -⟩ := detachPageTablesState_wellFormed (pageTablesOrphaned named st) st hW
  refine tableRefsRecorded_of_objectsFall hInv
    (hF1.trans (unmapLivePagesState_objectsFall ec pages _ hW1)) fun id pt hpt => ?_
  rcases hOnly id with e | ⟨⟨x, hx⟩, -⟩ | ⟨t, t', ht, ht', hq⟩
  · exact ⟨pt, by rw [e]; exact hpt, rfl⟩
  · rw [hpt] at hx; cases hx
  · rw [hpt] at ht; cases ht
    exact ⟨t', ht', by rw [← hq]; rfl⟩

/-- **A named table installed live in its root is an orphan.** -/
theorem pageTablesOrphaned_complete {named : List SeLe4n.ObjId} {s : SystemState}
    {x : SeLe4n.ObjId} {p : PageTableObject} {inst : PageTableInstall} (hx : x ∈ named)
    (hp : s.getPageTable? x = some p) (hi : p.installedIn = some inst)
    (hL : Architecture.pageTableInstallLive s x = true) :
    ∃ q ∈ pageTablesOrphaned named s, q.1 = x := by
  unfold pageTablesOrphaned
  suffices hS : ∀ (l : List SeLe4n.ObjId) (acc : List (SeLe4n.ObjId × PageTableInstall)),
      (x ∈ l ∨ ∃ q ∈ acc, q.1 = x) →
      ∃ q ∈ l.foldl (fun acc id =>
        if acc.any (·.1 == id) then acc
        else
          match s.getPageTable? id with
          | some p =>
            match p.installedIn with
            | some inst => if Architecture.pageTableInstallLive s id then (id, inst) :: acc else acc
            | none => acc
          | none => acc) acc, q.1 = x from hS named [] (.inl hx)
  intro l
  induction l with
  | nil =>
    intro acc h
    rcases h with h | h
    · cases h
    · exact h
  | cons id rest ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    by_cases hId : id = x
    · subst hId
      right
      split
      · next hA =>
        obtain ⟨q, hq, hq1⟩ := List.any_eq_true.mp hA
        exact ⟨q, hq, beq_iff_eq.mp hq1⟩
      · rw [hp]; simp only [hi]
        exact ⟨_, List.mem_cons_self, rfl⟩
    · rcases h with h | ⟨q, hq, hq1⟩
      · rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hId
        · exact .inl h
      · right
        refine ⟨q, ?_, hq1⟩
        split
        · exact hq
        · split
          · split
            · split
              · exact List.mem_cons_of_mem _ hq
              · exact hq
            · exact hq
          · exact hq

/-- **A table the finalisation names is found by no walk after it**: a walk
finding it before found it at the position its record names, so the table was
installed live and is an orphan (`pageTablesOrphaned_complete`), and the detach
cleared that position, which the unmap pass after it leaves clear (seL4's
`finaliseCap` on a mapped page-table capability runs `unmapPageTable`). -/
theorem finaliseDestroyedCapabilities_unnames (ec : Concurrency.CoreId)
    {named : List SeLe4n.ObjId} {pages : List MappedPage} {st st' : SystemState}
    (hW : teardownWellFormed st) (hT : tableRefsRecorded st)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st'))
    {x : SeLe4n.ObjId} (hx : x ∈ named) (r : SeLe4n.ObjId) (l i : Nat)
    (h0 : walkTable st' r l i ≠ 0) : walkTable st' r l i ≠ x.word := by
  rw [finaliseDestroyedCapabilities_eq_ok_state] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  intro hEq
  unfold finaliseDestroyedCapabilitiesState at h0 hEq
  obtain ⟨hW1, -, hF1, hD1⟩ :=
    detachPageTablesState_wellFormed (pageTablesOrphaned named st) st hW
  have hE2 := (objectsFall_walk (unmapLivePagesState_objectsFall ec pages _ hW1) r l i).resolve_right h0
  rw [hE2] at h0 hEq
  have hE1 := (objectsFall_walk hF1 r l i).resolve_right h0
  have hE0 := hE1.symm.trans hEq
  obtain ⟨pt, inst, hpt, hi, hr, hl, hix⟩ := hT r l i (hE1 ▸ h0)
  rw [hE0] at hpt
  have hpt' : st.getPageTable? x = some pt := (SystemState.getPageTable?_eq_some_iff _ _ _).2 hpt
  have hLive : Architecture.pageTableInstallLive st x = true := by
    unfold Architecture.pageTableInstallLive Architecture.tableHeldAt
    rw [hpt']
    simp only [hi]
    rw [hr, hl, hix, hE0]
    simp only [beq_self_eq_true, Bool.and_true, bne_iff_ne, ne_eq]
    rw [← hE0]; exact hE1 ▸ h0
  obtain ⟨q, hq, hq1⟩ := pageTablesOrphaned_complete hx hpt' hi hLive
  obtain ⟨-, pt', hpt'', hi'⟩ := mem_pageTablesOrphaned hq
  rw [hq1, hpt'] at hpt''
  cases hpt''
  rw [hi] at hi'
  have hZ := (hD1 _ hq).1
  rw [← Option.some.inj hi', hr, hl, hix] at hZ
  exact h0 hZ

/-- A page table is no object a finalisation writes. -/
theorem not_finaliseWritableAny_pageTable (pt : PageTableObject) :
    ¬ finaliseWritableAny (.pageTable pt) := by
  simp [finaliseWritableAny, finaliseWritable, KernelObject.objectType]

/-- **The retire keeps every table recorded when no walk finds what it
retires**: an interrupt node's retire writes no object; the release and the
finalisation write no root and no page table; the object retire keeps every
root it does not erase, and erases a page table only at its target. -/
theorem retireFinalisedObject_preserves_tableRefsRecorded (ec : Concurrency.CoreId)
    (target recorder : UInt64) (st : SystemState) (hInv : st.objects.invExt)
    (hX : retireTargetsIrqNode target = false → target ≠ 0 →
      ∀ r l i, walkTable st r l i ≠ 0 → walkTable st r l i ≠ target)
    (hT : tableRefsRecorded st) :
    tableRefsRecorded (retireFinalisedObject ec target recorder st) := by
  rcases retireFinalisedObject_cases ec target recorder st with ⟨-, hR⟩ | ⟨hIrq, hR⟩ <;> rw [hR]
  · exact tableRefsRecorded_of_objects (retireIrqNode_objects _ _) hT
  have hFr := finaliseReleased_frame target st hInv
  generalize finaliseFinalObject target (releaseFinalRegistration target st) = sf at hFr ⊢
  have hFall : objectsFall st (retireFinalObject ec target recorder sf) :=
    ⟨fun id r' hr => ⟨r', (hFr.write.roots_iff id r').1
        (retireFinalObject_back ec target recorder sf hFr.invExt hr
          (fun _ e => KernelObject.noConfusion e)), rootFalls.refl r'⟩,
      fun id t' ht => ⟨t', hFr.write.keeps' (retireFinalObject_back ec target recorder sf
        hFr.invExt ht (fun _ e => KernelObject.noConfusion e))
        (not_finaliseWritableAny_pageTable t'), entriesFall.refl _⟩⟩
  refine tableRefsRecorded_of_fall hT
    (fun r l i h0 => (objectsFall_walk hFall r l i).resolve_right h0) fun r l i h0 pt hpt => ?_
  have hW0 : walkTable st r l i ≠ 0 := (objectsFall_walk hFall r l i).resolve_right h0 ▸ h0
  refine ⟨pt, ?_, rfl⟩
  have hpf := hFr.write.keeps hpt (not_finaliseWritableAny_pageTable pt)
  by_cases hz : target = 0
  · subst hz; rw [retireFinalObject_zero]; exact hpf
  rcases (retireFinalObject_frame ec target recorder sf hFr.invExt).2.2.2.2 ⟨walkTable st r l i⟩ with
    e | ⟨hx, -, -⟩ | ⟨U, U', -, hU, -, -⟩ | ⟨_, p, -, -, -, -, hp, -, -⟩
  · rw [e]; exact hpf
  · exact absurd (SeLe4n.ObjId.mk.inj hx) (hX hIrq hz r l i hW0)
  · rw [hpf] at hU; cases hU
  · rw [hpf] at hp; cases hp

/-- **The slot delete keeps every table recorded and moves no page table**: it
writes a CNode or a thread where one stands, then derivation links. -/
theorem cspaceDeleteSlot_tables {addr : CSpaceAddr} {st st' : SystemState}
    (hObjInv : st.objects.invExt) (h : cspaceDeleteSlot addr st = .ok ((), st')) :
    (tableRefsRecorded st → tableRefsRecorded st') ∧
      ∀ (oid : SeLe4n.ObjId) (pt : PageTableObject),
        st'.objects[oid]? = some (.pageTable pt) → st.objects[oid]? = some (.pageTable pt) := by
  obtain ⟨stC, hC, rfl⟩ := cspaceDeleteSlot_ok_decompose addr st st' h
  obtain ⟨o, hO, hH, hS⟩ := cspaceDeleteSlotCore_ok hC
  have hNR : ∀ r, o.removeSlotCap addr.slot ≠ .vspaceRoot r := by
    intro r h; cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.removeSlotCap]
  have hNP : ∀ pt, o.removeSlotCap addr.slot ≠ .pageTable pt := by
    intro pt h; cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.removeSlotCap]
  have hNO : ∀ pt, o ≠ .pageTable pt := by
    intro pt h; subst h; simp [KernelObject.holdsSlots] at hH
  have hInvC := storeObject_preserves_objects_invExt st _ _ _ hObjInv hS
  have hAg := (spliceDeletedCdtNode_reach stC addr).agree hInvC
  refine ⟨fun ht => tableRefsRecorded_of_agree hAg (tableRefsRecorded_of_objects (st := stC) rfl
    (tableRefsRecorded_store ht hObjInv hO hNO hNR hNP hS)), fun oid pt hp => ?_⟩
  have hpC : stC.objects[oid]? = some (.pageTable pt) := by
    rcases hAg oid with hE | ⟨cn, cn', h1, h2, -⟩ | ⟨t, t', h1, h2, -⟩
    · rw [← hE]; exact hp
    all_goals first | (rw [h1] at hp; cases hp) | (rw [h2] at hp; cases hp)
  by_cases hK : oid = addr.cnode
  · subst hK
    rw [storeObject_objects_eq _ _ _ _ hObjInv hS] at hpC
    exact absurd (Option.some.inj hpC) (hNP pt)
  · rwa [storeObject_objects_ne st _ _ oid _ hK hObjInv hS] at hpC

/-- **No walk finds the page table the delete retires**: the retire erases a
page table only through the final `.object` capability the delete destroyed
(`slotRetireTarget_pageTable`), which named the table to the finalisation,
whose detach cleared the entry naming it
(`finaliseDestroyedCapabilities_unnames`). -/
theorem finaliseDestroyedCapabilities_retireUnnamed (ec : Concurrency.CoreId) (addr : CSpaceAddr)
    {st st1 st2 : SystemState} (hW : teardownWellFormed st) (hT : tableRefsRecorded st)
    (hD : cspaceDeleteSlot addr st = .ok ((), st1))
    (hF : finaliseDestroyedCapabilities ec (slotPageTables st addr) (slotMappedPages st addr)
      st1 = .ok ((), st2)) :
    retireTargetsIrqNode (slotRetireTarget st addr.cnode addr.slot) = false →
      slotRetireTarget st addr.cnode addr.slot ≠ 0 →
      ∀ r l i, walkTable st2 r l i ≠ 0 →
        walkTable st2 r l i ≠ slotRetireTarget st addr.cnode addr.slot := by
  obtain ⟨k1T, k1P⟩ := cspaceDeleteSlot_tables hW.1 hD
  have hW1 := cspaceDeleteSlot_preserves_teardownWellFormed hW hD
  obtain ⟨-, hOnly, -⟩ := finaliseDestroyedCapabilities_ok_frame ec _ _ st1 st2 hW1.1 hF
  have hT1 := k1T hT
  intro hIrq h0 r l i hw hEq
  obtain ⟨pt, hpt⟩ :=
    (finaliseDestroyedCapabilities_preserves_tableRefsRecorded ec _ _ hW1 hT1 hF).isTable hw
  rw [hEq] at hpt
  obtain ⟨pt1, hpt1, -⟩ := hOnly.pageTable_back hpt
  have hpt0 := k1P _ pt1 hpt1
  have hN : isIrqNodeObjId InterruptLineSet.capacity
      (⟨slotRetireTarget st addr.cnode addr.slot⟩ : SeLe4n.ObjId) = false := by
    unfold retireTargetsIrqNode at hIrq
    simpa [h0] using hIrq
  obtain ⟨c, hc, hFin, hTg⟩ := slotRetireTarget_pageTable h0 hpt0 hN
  have hNamed : (⟨slotRetireTarget st addr.cnode addr.slot⟩ : SeLe4n.ObjId) ∈
      slotPageTables st addr := by
    have hG : (st.getPageTable? ⟨slotRetireTarget st addr.cnode addr.slot⟩).isSome = true := by
      rw [(SystemState.getPageTable?_eq_some_iff _ _ pt1).2 hpt0]; rfl
    unfold slotPageTables
    rw [show st.slotCapAt addr = some c from hc]
    simp [capabilityPageTable, hTg, hG, hFin]
  exact finaliseDestroyedCapabilities_unnames ec hW1 hT1 hF hNamed r l i hw hEq

/-- **`.cspaceDelete` keeps every table recorded**: the slot delete writes a
CNode or a thread, the finalisation only lets entries fall, and the retire
erases a page table only where no walk finds it
(`finaliseDestroyedCapabilities_retireUnnamed`). -/
theorem cspaceDeleteSlotFinalising_preserves_tableRefsRecorded (ec : Concurrency.CoreId)
    (addr : CSpaceAddr) {st st' : SystemState} (hW : teardownWellFormed st)
    (hT : tableRefsRecorded st)
    (h : cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) : tableRefsRecorded st' := by
  obtain ⟨st1, st2, hD, hF, rfl⟩ := cspaceDeleteSlotFinalising_ok ec addr st st' h
  have hW1 := cspaceDeleteSlot_preserves_teardownWellFormed hW hD
  obtain ⟨hI2, -, -⟩ := finaliseDestroyedCapabilities_ok_frame ec _ _ st1 st2 hW1.1 hF
  exact retireFinalisedObject_preserves_tableRefsRecorded ec _ _ st2 hI2
    (finaliseDestroyedCapabilities_retireUnnamed ec addr hW hT hD hF)
    (finaliseDestroyedCapabilities_preserves_tableRefsRecorded ec _ _ hW1
      ((cspaceDeleteSlot_tables hW.1 hD).1 hT) hF)

/-- The finalisation of one object alone keeps every table recorded: it writes
no root and no page table. -/
theorem finaliseFinalObject_preserves_tableRefsRecorded (target : UInt64) (st : SystemState)
    (hInv : st.objects.invExt) (hT : tableRefsRecorded st) :
    tableRefsRecorded (finaliseFinalObject target st) := by
  have hFr := finaliseFinalObject_frame target st hInv
  exact tableRefsRecorded_of_objectsFall hT
    ⟨fun id r' hr => ⟨r', (hFr.write.roots_iff id r').1 hr, rootFalls.refl r'⟩,
      fun id t' ht => ⟨t', hFr.write.keeps' ht (not_finaliseWritableAny_pageTable t'),
        entriesFall.refl _⟩⟩
    (fun id pt hp => ⟨pt, hFr.write.keeps hp (not_finaliseWritableAny_pageTable pt), rfl⟩)

/-- **An exchange of two slots keeps every table recorded**: it writes CNodes
and threads where they stand, then derivation links. -/
theorem exchangeSlots_preserves_tableRefsRecorded {st : SystemState} (hInv : st.objects.invExt)
    (a b : SlotRef) (hT : tableRefsRecorded st) : tableRefsRecorded (st.exchangeSlots a b) := by
  refine SystemState.exchangeSlots_closed tableRefsRecorded ?_ (fun _ _ h => h) ?_ hInv a b hT
  · intro s s' r o cap hI hQ hO hH _ hS
    refine tableRefsRecorded_store hQ hI hO (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) hS
    all_goals cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.insertSlotCap]
  · intro s s' hI hQ hR
    exact tableRefsRecorded_of_agree (hR.agree hI) hQ

/-- What the delete loops carry: the teardown's well-formedness with every
table recorded. -/
private def tablesCarried (s : SystemState) : Prop := teardownWellFormed s ∧ tableRefsRecorded s

private theorem tablesCarried_delete (ec : Concurrency.CoreId) (c : CSpaceAddr)
    (s s' : SystemState) (hQ : tablesCarried s)
    (hD : cspaceDeleteSlotFinalising ec c s = .ok ((), s')) : tablesCarried s' :=
  ⟨cspaceDeleteSlotFinalising_preserves_teardownWellFormed ec hQ.1 hD,
    cspaceDeleteSlotFinalising_preserves_tableRefsRecorded ec c hQ.1 hQ.2 hD⟩

private theorem tablesCarried_finalise (target : UInt64) (s : SystemState)
    (hQ : tablesCarried s) : tablesCarried (finaliseFinalObject target s) :=
  ⟨(finaliseFinalObject_preserves_teardownWellFormed target s hQ.1).1,
    finaliseFinalObject_preserves_tableRefsRecorded target s hQ.1.1 hQ.2⟩

private theorem tablesCarried_exchange (a b : SlotRef) (s : SystemState)
    (hQ : tablesCarried s) (_ : s.slotNamesHolder a) (_ : s.slotNamesHolder b) :
    tablesCarried (s.exchangeSlots a b) :=
  ⟨(exchangeSlots_teardown hQ.1 a b).1, exchangeSlots_preserves_tableRefsRecorded hQ.1.1 a b hQ.2⟩

/-- **The zombie delete keeps every table recorded**: each of its steps is a
finalising delete, an object's finalisation or an exchange of two slots. -/
theorem cspaceDeleteSlotZombie_preserves_tableRefsRecorded (ec : Concurrency.CoreId)
    (addr : CSpaceAddr) {st st' : SystemState} (hW : teardownWellFormed st)
    (hT : tableRefsRecorded st) (h : cspaceDeleteSlotZombie ec addr st = .ok ((), st')) :
    tableRefsRecorded st' :=
  (cspaceDeleteSlotZombie_closed tablesCarried (tablesCarried_delete ec)
    tablesCarried_finalise tablesCarried_exchange ⟨hW, hT⟩ h).2

/-- **The finalising revocation keeps every table recorded**: each of its steps
is a finalising delete, an object's finalisation or an exchange of two
slots. -/
theorem cspaceRevokeCdtFinalising_preserves_tableRefsRecorded (ec : Concurrency.CoreId)
    (addr : CSpaceAddr) {st st' : SystemState} (hW : teardownWellFormed st)
    (hT : tableRefsRecorded st) (h : cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) :
    tableRefsRecorded st' :=
  (cspaceRevokeCdtFinalising_closed tablesCarried (tablesCarried_delete ec)
    tablesCarried_finalise tablesCarried_exchange ⟨hW, hT⟩ h).2

/-- **The epoch tag keeps every table recorded**: it stores the root with a new
epoch and the same top level, writes a leaf entry, and stores the frame. -/
theorem tagFrameMapping_preserves_tableRefsRecorded {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {frameId : SeLe4n.ObjId} {perms : PagePermissions} {st st' : SystemState} {e : UInt64}
    (hObjInv : st.objects.invExt) (hInv : tableRefsRecorded st)
    (h : tagFrameMapping asid vaddr frameId perms st = .ok (e, st')) :
    tableRefsRecorded st' ∧ st'.objects.invExt := by
  obtain ⟨f, rootId, root, st1, stW, -, hObj, -, -, -, h1, hW, h2, hIT, hIW, hFW⟩ :=
    tagFrameMapping_ok_objects asid vaddr frameId hObjInv h
  have hCT : tableRefsRecorded st1 := tableRefsRecorded_storeRoot
    (root' := root.withEpochs (·.insert vaddr (f.mapEpoch + 1))) hObjInv hInv hObj rfl rfl rfl h1
  exact ⟨tableRefsRecorded_store (tableRefsRecorded_writeSlotEntry_leaf hIT hCT hW) hIW hFW
      (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e) h2,
    storeObject_preserves_objects_invExt _ _ _ _ hIW h2⟩

/-- **The live frame map keeps every table recorded**: the map writes the
page's leaf entry and no table's entry above it, and the epoch tag and the
capability's record write no root's top level and no table's record. -/
theorem vspaceMapFromFrameCap_preserves_tableRefsRecorded (tid : SeLe4n.ThreadId)
    (ec : Concurrency.CoreId) (args : Architecture.SyscallArgDecode.VSpaceMapArgs)
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hInv : tableRefsRecorded st)
    (h : vspaceMapFromFrameCap tid ec args st = .ok ((), st')) : tableRefsRecorded st' := by
  obtain ⟨frameSlot, frameCap, frame, st1, -, -, -, -, hMap, epoch, st2, hT, hRec⟩ :=
    vspaceMapFromFrameCap_ok tid ec args st st' h
  obtain ⟨stB, hB, hO1⟩ :=
    vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_objects _ _ _ _ _ st st1 hMap
  have hC1 := tableRefsRecorded_of_objects hO1 (vspaceMapPage_preserves_tableRefsRecorded hObjInv hInv hB)
  obtain ⟨rootId, root, root', stS, -, -, hS, hWE, -⟩ := vspaceMapPage_ok_parts hObjInv hB
  have hI1 : st1.objects.invExt := hO1 ▸ writeSlotEntry_preserves_objects_invExt
    (storeObject_preserves_objects_invExt _ _ _ _
      ((recordPhysicalWrites_objects _ _).symm ▸ hObjInv) hS) hWE
  obtain ⟨hC2, hI2⟩ := tagFrameMapping_preserves_tableRefsRecorded hI1 hC1 hT
  obtain ⟨cn, cap, hCn, -, h3⟩ := cspaceRecordFrameMapping_ok_decompose _ _ st2 st' hRec
  exact tableRefsRecorded_store hC2 hI2 ((SystemState.getCNode?_eq_some_iff _ _ cn).1 hCn)
    (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e) h3

/-- **The live `.vspaceUnmap` arm keeps every table recorded.** -/
theorem vspaceUnmapPageWithShootdownAndIcacheBroadcast_preserves_tableRefsRecorded
    (ec : Concurrency.CoreId) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hT : tableRefsRecorded st)
    (h : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st
      = .ok ((), st')) : tableRefsRecorded st' := by
  obtain ⟨stU, hU, hO⟩ := vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_objects ec asid vaddr
    st st' h
  exact tableRefsRecorded_of_objects hO (vspaceUnmapPage_preserves_tableRefsRecorded hObjInv hT hU)

/-- **The live `.vspaceMap` arm, map or remap, keeps every table recorded.** -/
theorem vspaceMapOrRemapFromFrameCap_preserves_tableRefsRecorded {tid : SeLe4n.ThreadId}
    {ec : Concurrency.CoreId} {args : Architecture.SyscallArgDecode.VSpaceMapArgs}
    {st st' : SystemState} (hW : teardownWellFormed st) (hT : tableRefsRecorded st)
    (h : vspaceMapOrRemapFromFrameCap tid ec args st = .ok ((), st')) : tableRefsRecorded st' := by
  rcases vspaceMapOrRemapFromFrameCap_cases h with hM | ⟨st0, hU, hM⟩
  · exact vspaceMapFromFrameCap_preserves_tableRefsRecorded tid ec args hW.1 hT hM
  · exact vspaceMapFromFrameCap_preserves_tableRefsRecorded tid ec args
      (vspaceUnmap_preserves_teardownWellFormed hW hU).1
      (vspaceUnmapPageWithShootdownAndIcacheBroadcast_preserves_tableRefsRecorded ec _ _ hW.1 hT hU)
      hM

/-! ## Tables installed nowhere stay cleared through the finalising delete -/

/-- **The detach keeps every table installed nowhere cleared**: it stores roots
and writes parent entries invalid; the tables it orphans keep their records. -/
theorem detachPageTablesState_clearTablesInvalid :
    ∀ (os : List (SeLe4n.ObjId × PageTableInstall)) (st : SystemState), st.objects.invExt →
      clearTablesInvalid st → clearTablesInvalid (detachPageTablesState os st)
  | [], _, _, h => h
  | o :: rest, st, hInv, h => by
    unfold detachPageTablesState
    cases hG : st.getVSpaceRoot? o.2.root with
    | none => exact detachPageTablesState_clearTablesInvalid rest st hInv h
    | some root =>
      simp only
      have hInv0 : (Architecture.performDetachWrites st root o.2 o.1).objects.invExt := by
        rw [Architecture.performDetachWrites_objects]; exact hInv
      have hS := storeObject_eq_storeObjectState o.2.root
        (.vspaceRoot (root.withoutSubtree o.2)) (Architecture.performDetachWrites st root o.2 o.1)
      have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hInv0 hS
      have hWE := Architecture.writeSlotEntry_eq_state o.2.root o.2.level o.2.index 0 0
        (storeObjectState o.2.root (.vspaceRoot (root.withoutSubtree o.2))
          (Architecture.performDetachWrites st root o.2 o.1))
      exact detachPageTablesState_clearTablesInvalid rest _
        (Architecture.writeSlotEntry_preserves_objects_invExt hInv1 hWE)
        (clearTablesInvalid_writeSlotEntry_zero hInv1
          (clearTablesInvalid_storeRoot hInv0 hS
            (clearTablesInvalid_of_objects_eq (Architecture.performDetachWrites_objects _ _ _ _) h))
          hWE)

/-- **The finalisation keeps every table installed nowhere cleared.** -/
theorem finaliseDestroyedCapabilities_preserves_clearTablesInvalid (ec : Concurrency.CoreId)
    (named : List SeLe4n.ObjId) (pages : List MappedPage) {st st' : SystemState}
    (hW : teardownWellFormed st) (hC : clearTablesInvalid st)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) :
    clearTablesInvalid st' := by
  rw [finaliseDestroyedCapabilities_eq_ok_state] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  unfold finaliseDestroyedCapabilitiesState
  obtain ⟨hW1, -⟩ := detachPageTablesState_wellFormed (pageTablesOrphaned named st) st hW
  exact unmapLivePagesState_clearTablesInvalid ec _ _ hW1
    (detachPageTablesState_clearTablesInvalid _ st hW.1 hC)

/-- **The retire keeps every table installed nowhere cleared**: every table
after it was a table before it. -/
theorem retireFinalisedObject_preserves_clearTablesInvalid (ec : Concurrency.CoreId)
    (target recorder : UInt64) (st : SystemState) (hInv : st.objects.invExt)
    (hC : clearTablesInvalid st) :
    clearTablesInvalid (retireFinalisedObject ec target recorder st) := by
  rcases retireFinalisedObject_cases ec target recorder st with ⟨-, hR⟩ | ⟨-, hR⟩ <;> rw [hR]
  · exact clearTablesInvalid_of_objects_eq (retireIrqNode_objects _ _) hC
  have hFr := finaliseReleased_frame target st hInv
  generalize finaliseFinalObject target (releaseFinalRegistration target st) = sf at hFr ⊢
  refine clearTablesInvalid_of_tablesKept hC fun oid t ht => ?_
  exact hFr.write.keeps' (retireFinalObject_back ec target recorder sf hFr.invExt ht
    (fun _ e => KernelObject.noConfusion e)) (not_finaliseWritableAny_pageTable t)

/-- **The finalising delete keeps every table recorded and every table
installed nowhere cleared**: the premise the delete's record proofs take. -/
theorem deleteKeepsTableRefs (ec : Concurrency.CoreId) : DeleteKeepsTableRefs ec := by
  intro addr st st' hW hT hC h
  refine ⟨cspaceDeleteSlotFinalising_preserves_tableRefsRecorded ec addr hW hT h, ?_⟩
  obtain ⟨st1, st2, hD, hF, rfl⟩ := cspaceDeleteSlotFinalising_ok ec addr st st' h
  have hBack := (cspaceDeleteSlot_tables hW.1 hD).2
  have hW1 := cspaceDeleteSlot_preserves_teardownWellFormed hW hD
  obtain ⟨hI2, -, -⟩ := finaliseDestroyedCapabilities_ok_frame ec _ _ st1 st2 hW1.1 hF
  exact retireFinalisedObject_preserves_clearTablesInvalid ec _ _ st2 hI2
    (finaliseDestroyedCapabilities_preserves_clearTablesInvalid ec _ _ hW1
      (clearTablesInvalid_of_tablesKept hC hBack) hF)

end SeLe4n.Kernel
