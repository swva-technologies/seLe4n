-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.VSpaceWrites
import SeLe4n.Kernel.WritesStage.FinaliseKept

/-! # The physical writes a delete appends

A delete's writes are its teardown's: a page's leaf descriptor store, a table's
detach (its parent entry, its ASID's invalidation and its own page's zeroing,
`Architecture.detachWrites`), a released ASID's invalidation and an interrupt
line's mask (`PhysicalWrite.teardownShape`).  One unit of the delete loop
deletes one slot, so it tears down at most one table and one page and retires
one object: at most five writes (`deleteUnit`).  The loop runs at most
`deleteWorkUnitLimit` units a call, so a delete or a revocation appends at most
`500` (`deleteLoop`), below the ledger margin the loop keeps free.
-/

namespace SeLe4n.Kernel.LedgerKept

open SeLe4n.Model

@[simp] theorem storeTcbWith_physicalWrites (st : SystemState) (id f) :
    (st.storeTcbWith id f).physicalWrites = st.physicalWrites := by
  unfold SystemState.storeTcbWith; repeat' (first | ledger_close | split)

@[simp] theorem storeTcbWith_physicalWritesDrained (st : SystemState) (id f) :
    (st.storeTcbWith id f).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SystemState.storeTcbWith; repeat' (first | ledger_close | split)

@[simp] theorem slotFilledWords_physicalWrites (st : SystemState) (o s w0 w1 w2 w3 w4 w5 w6 hw) :
    (st.slotFilledWords o s w0 w1 w2 w3 w4 w5 w6 hw).physicalWrites = st.physicalWrites := by
  unfold SystemState.slotFilledWords; split <;> simp

@[simp] theorem slotFilledWords_physicalWritesDrained (st : SystemState) (o s w0 w1 w2 w3 w4 w5 w6 hw) :
    (st.slotFilledWords o s w0 w1 w2 w3 w4 w5 w6 hw).physicalWritesDrained =
      st.physicalWritesDrained := by
  unfold SystemState.slotFilledWords; split <;> simp

@[simp] theorem linkExchangeNodes_physicalWrites (st : SystemState) (ac as bc bs) :
    (st.linkExchangeNodes ac as bc bs).physicalWrites = st.physicalWrites := by
  unfold SystemState.linkExchangeNodes; simp [SystemState.linkSetAll]

@[simp] theorem linkExchangeNodes_physicalWritesDrained (st : SystemState) (ac as bc bs) :
    (st.linkExchangeNodes ac as bc bs).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SystemState.linkExchangeNodes; simp [SystemState.linkSetAll]

@[simp] theorem linkMoveNode_physicalWrites (st : SystemState) (a0 a1 a2 a3) :
    (st.linkMoveNode a0 a1 a2 a3).physicalWrites = st.physicalWrites := by
  unfold SystemState.linkMoveNode; simp [SystemState.linkSetAll]

@[simp] theorem linkMoveNode_physicalWritesDrained (st : SystemState) (a0 a1 a2 a3) :
    (st.linkMoveNode a0 a1 a2 a3).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SystemState.linkMoveNode; simp [SystemState.linkSetAll]

@[simp] theorem cdtMove_physicalWrites (st : SystemState) (a0 a1) :
    (st.cdtMove a0 a1).physicalWrites = st.physicalWrites := by
  rw [SystemState.cdtMove_fields]

@[simp] theorem cdtMove_physicalWritesDrained (st : SystemState) (a0 a1) :
    (st.cdtMove a0 a1).physicalWritesDrained = st.physicalWritesDrained := by
  rw [SystemState.cdtMove_fields]

end SeLe4n.Kernel.LedgerKept

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture

/-- **The writes a teardown makes**: leaf and table descriptor stores, ASID
invalidations, page zeroings and interrupt masks. -/
def Architecture.PhysicalWrite.teardownShape : PhysicalWrite → Prop
  | .storeDescriptor .. | .storeTableDescriptor .. | .invalidateAsid _ | .zeroPage _
  | .setInterruptMask .. => True
  | _ => False

namespace WritesStage

variable {P : PhysicalWrite → Prop}

/-- **A line's mask write appends exactly that write.** -/
theorem setInterruptLineMask (st : SystemState) (line : Nat) (masked : Bool)
    (hP : P (.setInterruptMask line masked)) :
    WritesStage P 1 st (Architecture.setInterruptLineMask st line masked) :=
  ⟨[.setInterruptMask line masked], setInterruptLineMask_pendingPhysicalWrites st line masked,
    by simp, by simpa using hP⟩

/-- **A line put at `IRQSignal` or `IRQInactive` appends its mask write.** -/
theorem setIrqLineSignal (st : SystemState) (line : Nat) (signal : Bool)
    (hP : P (.setInterruptMask line (!signal))) :
    WritesStage P 1 st (Architecture.setIrqLineSignal st line signal) :=
  setInterruptLineMask _ line (!signal) hP

/-- **A table detach appends its three writes at most.** -/
theorem performDetachWrites (st : SystemState) (root : VSpaceRoot) (inst : PageTableInstall)
    (table : SeLe4n.ObjId) (hP : ∀ w, w.teardownShape → P w) :
    WritesStage P 3 st (Architecture.performDetachWrites st root inst table) := by
  refine ⟨detachWrites st root inst table, ?_, ?_, ?_⟩
  · unfold Architecture.performDetachWrites
    have e1 : ∀ X : SystemState, (detachIcacheBroadcast X).pendingPhysicalWrites =
        X.pendingPhysicalWrites := fun X => LedgerKept.pending_of_fields
          (by unfold detachIcacheBroadcast; ledger_close) (by unfold detachIcacheBroadcast; ledger_close)
    have e2 : ∀ (X : SystemState) a, (tlbInvalidateAsidBroadcast X a).pendingPhysicalWrites =
        X.pendingPhysicalWrites := fun X a => LedgerKept.pending_of_fields
          (by unfold tlbInvalidateAsidBroadcast; ledger_close)
          (by unfold tlbInvalidateAsidBroadcast; ledger_close)
    split <;> simp only [e1, e2, Architecture.recordPhysicalWrites_pending]
  · unfold detachWrites
    cases slotStore? st inst.root inst.level inst.index 0 <;>
      cases tablePageZero? st table <;> split <;> simp
  · intro w hw
    apply hP
    unfold detachWrites slotStore? tablePageZero? at hw
    simp only [List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at hw
    rcases hw with (⟨_, -, rfl⟩ | hw) | ⟨_, -, rfl⟩
    · trivial
    · split at hw <;> simp at hw; subst hw; trivial
    · trivial

/-- A table's record cleared over its zeroed page appends that zeroing. -/
theorem storeObjectOverZeroPage {id : SeLe4n.ObjId} {obj : KernelObject} {base : SeLe4n.PAddr}
    {st st' : SystemState}
    (h : storeObject id obj (Architecture.recordPhysicalWrites st [.zeroPage base]) = .ok ((), st'))
    (hP : ∀ w, w.teardownShape → P w) : WritesStage P 1 st st' :=
  ⟨[.zeroPage base], by rw [storeObject_pendingPhysicalWrites_eq _ _ _ _ h,
    Architecture.recordPhysicalWrites_pending], by simp, by simpa using hP (.zeroPage base) trivial⟩

/-- **A table's unmap appends its detach's three writes at most**: the parent's
entry cleared, the ASID invalidated and the table's page zeroed; a stale record,
or one whose root is gone, appends the zeroing alone. -/
theorem pageTableUnmap {tableId : SeLe4n.ObjId} {st st' : SystemState}
    (h : Architecture.pageTableUnmap tableId st = .ok ((), st'))
    (hP : ∀ w, w.teardownShape → P w) : WritesStage P 3 st st' := by
  unfold Architecture.pageTableUnmap at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  · cases h; exact refl P 3 st
  · exact (storeObjectOverZeroPage h hP).mono (by omega)
  · rename_i inst _ _ root _ _ _ st1 hS1 _ st2 hS2
    rw [writeSlotEntry_eq_state] at h
    cases h
    refine (((of_pending_eq (k := 0) (storeObject_pendingPhysicalWrites_eq _ _ _ _ hS1)).trans
      (performDetachWrites st1 root inst tableId hP)).trans (of_pending_eq (k := 0) ?_)).mono
      (by omega)
    rw [writeSlotEntryState_pending]
    exact storeObject_pendingPhysicalWrites_eq _ _ _ _ hS2
  · exact (storeObjectOverZeroPage h hP).mono (by omega)

/-- **The table pass appends at most three writes a table.** -/
theorem detachPageTablesState (hP : ∀ w, w.teardownShape → P w) :
    ∀ (os : List (SeLe4n.ObjId × PageTableInstall)) (st : SystemState),
      WritesStage P (3 * os.length) st (Kernel.detachPageTablesState os st)
  | [], st => refl P _ st
  | o :: rest, st => by
    unfold Kernel.detachPageTablesState
    split
    · exact (detachPageTablesState hP rest st).mono (by simp; omega)
    · rename_i root _
      refine (((performDetachWrites st root o.2 o.1 hP).trans (of_pending_eq (k := 0) ?_)).trans
        (detachPageTablesState hP rest _)).mono (by simp; omega)
      rw [writeSlotEntryState_pending]
      exact LedgerKept.pending_of_fields (by unfold storeObjectState; split <;> ledger_close)
        (by unfold storeObjectState; split <;> ledger_close)

end WritesStage

/-- A fold whose step adds at most one element adds at most one per element. -/
theorem foldl_length_le_add {α β : Type} (f : List α → β → List α)
    (hf : ∀ acc b, (f acc b).length ≤ acc.length + 1) :
    ∀ (l : List β) (acc : List α), (l.foldl f acc).length ≤ acc.length + l.length
  | [], acc => by simp
  | b :: rest, acc => by
    simp only [List.foldl_cons, List.length_cons]
    have := foldl_length_le_add f hf rest (f acc b)
    have := hf acc b
    omega

/-- The orphans a step leaves are at most the tables it names. -/
theorem pageTablesOrphaned_length_le (named : List SeLe4n.ObjId) (st : SystemState) :
    (pageTablesOrphaned named st).length ≤ named.length := by
  unfold pageTablesOrphaned
  refine Nat.le_trans (foldl_length_le_add _ (fun acc id => ?_) named []) (by simp)
  repeat' split
  all_goals simp

namespace WritesStage

variable {P : PhysicalWrite → Prop}

/-- **A finalisation appends at most three writes a table it names and one a
page.** -/
theorem finaliseDestroyedCapabilitiesState (ec : Concurrency.CoreId) (named : List SeLe4n.ObjId)
    (pages : List MappedPage) (hP : ∀ w, w.teardownShape → P w) (st : SystemState) :
    WritesStage P (3 * named.length + pages.length) st
      (Kernel.finaliseDestroyedCapabilitiesState ec named pages st) := by
  unfold Kernel.finaliseDestroyedCapabilitiesState
  refine ((detachPageTablesState hP _ st).trans
    (unmapLivePagesState ec (fun a d => hP _ trivial) pages _)).mono ?_
  have := pageTablesOrphaned_length_le named st
  omega

/-- **A retired object appends at most its ASID's invalidation.** -/
theorem retireCarvedObject (hP : ∀ w, w.teardownShape → P w) (st : SystemState)
    (x : SeLe4n.ObjId) : WritesStage P 1 st (Kernel.retireCarvedObject st x) := by
  unfold Kernel.retireCarvedObject
  split
  · split
    · rename_i root _
      split
      · exact of_ledger_eq (by simp_all) (by simp_all)
      · rename_i hr
        refine ⟨[.invalidateAsid (releasedAsid st x root)], ?_, by simp,
          by simpa using hP (.invalidateAsid _) trivial⟩
        simp_all [SystemState.pendingPhysicalWrites]
    · exact of_ledger_eq (by simp_all) (by simp_all)
  · exact refl P 1 st

/-- The ASID's release round records nothing. -/
theorem asidReleaseRound_pending (ec : Concurrency.CoreId) (a : SeLe4n.ASID) (s : SystemState) :
    (asidReleaseRound ec a s).pendingPhysicalWrites = s.pendingPhysicalWrites := by
  unfold asidReleaseRound
  split
  · rfl
  · exact LedgerKept.pending_of_fields (by ledger_close) (by ledger_close)

/-- **A memory object's retire appends at most its ASID's invalidation.** -/
theorem retireMemoryObject (ec : Concurrency.CoreId) (hP : ∀ w, w.teardownShape → P w)
    (x : SeLe4n.ObjId) (st : SystemState) : WritesStage P 1 st (Kernel.retireMemoryObject ec x st) := by
  unfold Kernel.retireMemoryObject
  split
  · exact (retireCarvedObject hP st x).trans (of_pending_eq (k := 0) (asidReleaseRound_pending ..))
  · exact retireCarvedObject hP st x

/-- **A final object's retire appends at most one write.** -/
theorem retireFinalObject (ec : Concurrency.CoreId) (hP : ∀ w, w.teardownShape → P w)
    (target named : UInt64) (st : SystemState) :
    WritesStage P 1 st (Kernel.retireFinalObject ec target named st) := by
  unfold Kernel.retireFinalObject
  split
  · refine (of_pending_eq (k := 0) ?_).trans (retireMemoryObject ec hP _ _)
    exact LedgerKept.pending_of_fields
      (by simp [eraseRetiredObject, withObjectErased, SystemState.retireCarve]; split <;> ledger_close)
      (by simp [eraseRetiredObject, withObjectErased, SystemState.retireCarve]; split <;> ledger_close)
  · exact of_ledger_eq (by simp [strandFinalObject, leaveFinalObject])
      (by simp [strandFinalObject, leaveFinalObject])

/-- **A finalised object's retire appends at most one write**: an interrupt
node's line mask, or a memory object's ASID invalidation. -/
theorem retireFinalisedObject (ec : Concurrency.CoreId) (hP : ∀ w, w.teardownShape → P w)
    (target finalWord : UInt64) (st : SystemState) :
    WritesStage P 1 st (Kernel.retireFinalisedObject ec target finalWord st) := by
  unfold Kernel.retireFinalisedObject
  split
  · exact setIrqLineSignal st _ false (hP _ trivial)
  · exact (of_pending_eq (k := 0) (finaliseFinalObject_pendingPhysicalWrites target st)).trans
      (retireFinalObject ec hP target finalWord _)

end WritesStage

/-- **The plain delete records nothing**: the slot emptied, spliced out and its
object marked lost. -/
theorem cspaceDeletePerform_pending (addr : CSpaceAddr) (st : SystemState) :
    (cspaceDeletePerform addr st).pendingPhysicalWrites = st.pendingPhysicalWrites := by
  unfold cspaceDeletePerform spliceDeletedCdtNode
  rw [SystemState.cdtSplice_pendingPhysicalWrites]
  refine LedgerKept.pending_of_fields ?_ ?_
  all_goals
    simp only [SystemState.loseCarve]
    (try split) <;> (unfold slotCleared threadSlotCleared; split <;> simp)

/-- The plain delete on the slot's words records nothing. -/
theorem cspaceDeletePerformAt_pending (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot)
    (st : SystemState) :
    (cspaceDeletePerformAt cnode slot st).pendingPhysicalWrites = st.pendingPhysicalWrites :=
  cspaceDeletePerform_pending _ st

/-- A slot names at most one table for its teardown. -/
theorem slotPageTables_length_le (st : SystemState) (addr : CSpaceAddr) :
    (slotPageTables st addr).length ≤ 1 := by
  unfold slotPageTables; repeat' split
  all_goals simp

/-- A slot records at most one page for its teardown. -/
theorem slotMappedPages_length_le (st : SystemState) (addr : CSpaceAddr) :
    (slotMappedPages st addr).length ≤ 1 := by
  unfold slotMappedPages
  cases (st.slotCapAt addr).bind (capabilityMappedPage st) <;> simp

namespace WritesStage

variable {P : PhysicalWrite → Prop}

/-- A plain delete appends nothing. -/
theorem cspaceDeletePerformAt {k : Nat} (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot)
    (st : SystemState) : WritesStage P k st (Kernel.cspaceDeletePerformAt cnode slot st) :=
  of_pending_eq (cspaceDeletePerformAt_pending cnode slot st)

/-- **A delete's teardown appends at most five writes**: one table's detach,
one page's unmap and one retire. -/
theorem cspaceDeleteTeardownAt (ec : Concurrency.CoreId) (hP : ∀ w, w.teardownShape → P w)
    (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) :
    WritesStage P 5 st (Kernel.cspaceDeleteTeardownAt ec cnode slot st) := by
  unfold Kernel.cspaceDeleteTeardownAt
  dsimp only
  have h1 := slotPageTables_length_le st ⟨cnode, slot⟩
  have h2 := slotMappedPages_length_le st ⟨cnode, slot⟩
  refine (((of_pending_eq (k := 0) (cspaceDeletePerform_pending _ st)).trans
    (finaliseDestroyedCapabilitiesState ec _ _ hP _)).trans
    (retireFinalisedObject ec hP _ _ _)).mono (by omega)

/-- **A finalising delete appends at most five writes.** -/
theorem cspaceDeleteFinalisingPerformAt (ec : Concurrency.CoreId)
    (hP : ∀ w, w.teardownShape → P w) (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot)
    (st : SystemState) :
    WritesStage P 5 st (Kernel.cspaceDeleteFinalisingPerformAt ec cnode slot st) := by
  unfold Kernel.cspaceDeleteFinalisingPerformAt
  split
  · exact cspaceDeletePerformAt cnode slot st
  · exact cspaceDeleteTeardownAt ec hP cnode slot st

/-- **One finalising delete of a slot appends at most five writes.** -/
theorem zombieDeleteSlot (ec : Concurrency.CoreId) (hP : ∀ w, w.teardownShape → P w)
    (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) :
    WritesStage P 5 st (Kernel.zombieDeleteSlot ec cnode slot st) := by
  unfold Kernel.zombieDeleteSlot
  split
  · exact cspaceDeleteFinalisingPerformAt ec hP cnode slot st
  · exact refl P 5 st

/-- **A thread's finalisation unit appends at most five writes**: the
finalisation records nothing, then at most one finalising delete. -/
theorem zombieFinaliseSlot (ec : Concurrency.CoreId) (hP : ∀ w, w.teardownShape → P w)
    (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) :
    WritesStage P 5 st (Kernel.zombieFinaliseSlot ec cnode slot st) := by
  unfold Kernel.zombieFinaliseSlot
  dsimp only
  have h0 : WritesStage P 0 st (finaliseFinalObject (slotRetireTarget st cnode slot) st) :=
    of_pending_eq (finaliseFinalObject_pendingPhysicalWrites _ st)
  split
  · exact h0.mono (by omega)
  · exact h0.trans (zombieDeleteSlot ec hP cnode slot _)

/-- Two slots exchanging capabilities record nothing. -/
theorem exchangeSlots_pending (st : SystemState) (a b : SlotRef) :
    (st.exchangeSlots a b).pendingPhysicalWrites = st.pendingPhysicalWrites := by
  unfold SystemState.exchangeSlots
  split
  all_goals first
    | rfl
    | exact LedgerKept.pending_of_fields
        (by simp [SystemState.cdtExchange, SystemState.slotFilled])
        (by simp [SystemState.cdtExchange, SystemState.slotFilled])

/-- **One unit of the delete loop, gone down to any depth, appends at most five
writes.** -/
theorem deleteUnitAt (ec : Concurrency.CoreId) (hP : ∀ w, w.teardownShape → P w) :
    ∀ (depth : UInt64) (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (cls : ZombieClass)
      (st : SystemState), WritesStage P 5 st (Kernel.deleteUnitAt ec depth cnode slot cls st) := by
  intro depth cnode slot cls st
  induction depth, cnode, slot, cls using Kernel.deleteUnitAt.induct st with
  | case1 depth cnode slot => rw [Kernel.deleteUnitAt]; exact zombieDeleteSlot ec hP cnode slot st
  | case2 depth cnode slot => rw [Kernel.deleteUnitAt]; exact zombieFinaliseSlot ec hP cnode slot st
  | case3 depth cnode slot hc =>
    rw [Kernel.deleteUnitAt]; dsimp only at hc ⊢
    split
    · exact zombieDeleteSlot ec hP _ _ st
    · contradiction
  | case4 cnode slot hc =>
    rw [Kernel.deleteUnitAt]; dsimp only at hc ⊢
    split
    · contradiction
    · split
      · exact of_pending_eq (exchangeSlots_pending ..)
      · contradiction
  | case5 depth cnode slot x s c hc hd ih =>
    rw [Kernel.deleteUnitAt]
    split
    · contradiction
    · dsimp only; split <;> first | contradiction | exact ih

/-- **A unit of the delete loop appends at most five writes**: a plain delete
appends none, any other unit at most one finalising delete. -/
theorem deleteUnit (ec : Concurrency.CoreId) (hP : ∀ w, w.teardownShape → P w)
    (zc : SeLe4n.ObjId) (zs : SeLe4n.Slot) (st : SystemState) :
    WritesStage P 5 st (Kernel.deleteUnit ec zc zs st) := by
  unfold Kernel.deleteUnit
  split
  · exact cspaceDeletePerformAt zc zs st
  · exact deleteUnitAt ec hP _ _ _ _ st

/-- **The delete loop appends at most five writes a unit it has left to run**:
it runs at most `100 - units` units (`deleteUnits_lt_limit`), so a call from
`units = 0` appends at most 500. -/
theorem deleteLoop (ec : Concurrency.CoreId) (hP : ∀ w, w.teardownShape → P w)
    (src : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (revoking : Bool) (units : UInt64)
    (st : SystemState) :
    WritesStage P (5 * (100 - units.toNat)) st
      (Kernel.deleteLoop ec src srcSlot revoking units st) := by
  unfold Kernel.deleteLoop
  fun_induction Kernel.deleteLoopK id id id ec src srcSlot revoking units st with
  | case1 => exact refl P _ _
  | case2 => exact refl P _ _
  | case3 => exact refl P _ _
  | case4 => exact refl P _ _
  | case5 units st _ _ _ _ h3 ih =>
    have hlt : units.toNat < 100 := deleteUnits_lt_limit h3
    have hs : (units + 1).toNat = units.toNat + 1 := by
      rw [UInt64.toNat_add]; show (units.toNat + 1) % 2 ^ 64 = _; omega
    rw [hs] at ih
    exact ((deleteUnit ec hP _ _ st).trans ih).mono (by omega)

/-- **The zombie delete of a slot appends at most 500 writes**: a plain delete
none, one finalising delete five, the delete loop five a unit for its 100
units. -/
theorem zombieDeleteRun (ec : Concurrency.CoreId) (hP : ∀ w, w.teardownShape → P w)
    (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) :
    WritesStage P 500 st (Kernel.zombieDeleteRun ec cnode slot st) := by
  unfold Kernel.zombieDeleteRun
  split
  · exact cspaceDeletePerformAt cnode slot st
  · split
    · exact (zombieDeleteSlot ec hP cnode slot st).mono (by omega)
    · exact deleteLoop ec hP cnode slot false 0 st

end WritesStage

/-- **A successful core delete records nothing**: it is the plain delete. -/
theorem cspaceDeleteSlot_pending {addr : CSpaceAddr} {st st' : SystemState}
    (h : cspaceDeleteSlot addr st = .ok ((), st')) :
    st'.pendingPhysicalWrites = st.pendingPhysicalWrites := by
  unfold cspaceDeleteSlot at h
  split at h
  · cases h
  · rename_i st1 hc
    obtain ⟨o, hO, hH, -⟩ := cspaceDeleteSlotCore_ok hc
    rw [cspaceDeleteSlotCore_eq_slotCleared hO hH] at hc
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hc h
    subst hc h
    exact cspaceDeletePerform_pending addr st

namespace WritesStage

variable {P : PhysicalWrite → Prop}

/-- **The delete, its teardown and its retire append at most three writes a
named table, one a page and one more.** -/
theorem cspaceDeleteThenFinalise (ec : Concurrency.CoreId) (hP : ∀ w, w.teardownShape → P w)
    {named : List SeLe4n.ObjId} {pages : List MappedPage} {target finalWord : UInt64}
    {addr : CSpaceAddr} {st st' : SystemState}
    (h : Kernel.cspaceDeleteThenFinalise ec named pages target finalWord addr st = .ok ((), st')) :
    WritesStage P (3 * named.length + pages.length + 1) st st' := by
  unfold Kernel.cspaceDeleteThenFinalise at h
  split at h
  · cases h
  · rename_i st1 hD
    rw [finaliseDestroyedCapabilities_eq_ok_state] at h
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
    subst h
    exact ((of_pending_eq (k := 0) (cspaceDeleteSlot_pending hD)).trans
      ((finaliseDestroyedCapabilitiesState ec named pages hP st1).trans
        (retireFinalisedObject ec hP _ _ _))).mono (by omega)

/-- **A finalising delete appends at most five writes.** -/
theorem cspaceDeleteSlotFinalising (ec : Concurrency.CoreId) (hP : ∀ w, w.teardownShape → P w)
    {addr : CSpaceAddr} {st st' : SystemState}
    (h : Kernel.cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) :
    WritesStage P 5 st st' := by
  unfold Kernel.cspaceDeleteSlotFinalising at h
  have h1 := slotPageTables_length_le st addr
  have h2 := slotMappedPages_length_le st addr
  exact (cspaceDeleteThenFinalise ec hP h).mono (by omega)

/-- **`.cspaceDelete` appends at most 500 writes**: the zombie delete, or one
finalising delete. -/
theorem cspaceDeleteSlotZombie (ec : Concurrency.CoreId) (hP : ∀ w, w.teardownShape → P w)
    {addr : CSpaceAddr} {st st' : SystemState}
    (h : Kernel.cspaceDeleteSlotZombie ec addr st = .ok ((), st')) :
    WritesStage P 500 st st' := by
  unfold Kernel.cspaceDeleteSlotZombie at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
    subst h; exact zombieDeleteRun ec hP _ _ st
  · exact (cspaceDeleteSlotFinalising ec hP h).mono (by omega)

end WritesStage

end SeLe4n.Kernel

namespace SeLe4n.Kernel.LedgerKept

open SeLe4n.Model

set_option maxHeartbeats 1000000 in
theorem cspaceMove_physicalWrites {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Kernel.cspaceMove a0 a1 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.cspaceMove at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cspaceMove_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem cspaceMove_physicalWritesDrained {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Kernel.cspaceMove a0 a1 st = .ok (r0, st')) :
    st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.cspaceMove at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cspaceMove_physicalWritesDrained (by assumption)) ?_)

theorem cspaceMoveChecked_physicalWrites {st st' : SystemState} {a0 a1 a2 r0}
    (h : SeLe4n.Kernel.cspaceMoveChecked a0 a1 a2 st = .ok (r0, st')) :
    st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.cspaceMoveChecked at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cspaceMoveChecked_physicalWrites (by assumption)) ?_)

theorem cspaceMoveChecked_physicalWritesDrained {st st' : SystemState} {a0 a1 a2 r0}
    (h : SeLe4n.Kernel.cspaceMoveChecked a0 a1 a2 st = .ok (r0, st')) :
    st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.cspaceMoveChecked at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cspaceMoveChecked_physicalWritesDrained (by assumption)) ?_)

@[simp] theorem cspaceDeletePerform_physicalWrites (st : SystemState) (a0) :
    (SeLe4n.Kernel.cspaceDeletePerform a0 st).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.cspaceDeletePerform SeLe4n.Kernel.spliceDeletedCdtNode
  rw [SystemState.cdtSplice_fields]; dsimp only
  simp only [SystemState.loseCarve]
  (try split) <;> (unfold SeLe4n.Kernel.slotCleared SeLe4n.Kernel.threadSlotCleared; split <;> simp)

@[simp] theorem cspaceDeletePerform_physicalWritesDrained (st : SystemState) (a0) :
    (SeLe4n.Kernel.cspaceDeletePerform a0 st).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.cspaceDeletePerform SeLe4n.Kernel.spliceDeletedCdtNode
  rw [SystemState.cdtSplice_fields]; dsimp only
  simp only [SystemState.loseCarve]
  (try split) <;> (unfold SeLe4n.Kernel.slotCleared SeLe4n.Kernel.threadSlotCleared; split <;> simp)

@[simp] theorem cspaceDeletePerformAt_physicalWrites (st : SystemState) (a0 a1) :
    (SeLe4n.Kernel.cspaceDeletePerformAt a0 a1 st).physicalWrites = st.physicalWrites :=
  cspaceDeletePerform_physicalWrites st _

@[simp] theorem cspaceDeletePerformAt_physicalWritesDrained (st : SystemState) (a0 a1) :
    (SeLe4n.Kernel.cspaceDeletePerformAt a0 a1 st).physicalWritesDrained =
      st.physicalWritesDrained :=
  cspaceDeletePerform_physicalWritesDrained st _

end SeLe4n.Kernel.LedgerKept

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture

/-- **A thread's space slot copied records nothing**: the old capability
cleared and spliced out, the new one inserted with its derivation edge. -/
theorem threadSlotCopied_pending (st : SystemState) (tid : SeLe4n.ThreadId) (slot : SeLe4n.Slot)
    (srcCNode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (rights : AccessRightSet) (data : UInt64) :
    (threadSlotCopied st tid slot srcCNode srcSlot rights data).pendingPhysicalWrites =
      st.pendingPhysicalWrites := by
  have hD : ∀ s : SystemState, (spliceDeletedCdtNode ((threadSlotCleared tid.toObjId slot s).loseCarve
      (s.slotFinalObject tid.toObjId slot)) ⟨tid.toObjId, slot⟩).pendingPhysicalWrites =
        s.pendingPhysicalWrites := by
    intro s
    unfold spliceDeletedCdtNode
    rw [SystemState.cdtSplice_pendingPhysicalWrites]
    refine LedgerKept.pending_of_fields ?_ ?_
    all_goals simp only [SystemState.loseCarve]; (try split) <;> (unfold threadSlotCleared; simp)
  unfold threadSlotCopied
  dsimp only
  split
  · exact hD st
  · rw [SystemState.cdtAddChild_pendingPhysicalWrites, ← hD st]
    exact LedgerKept.pending_of_fields (by simp) (by simp)

namespace WritesStage

variable {P : PhysicalWrite → Prop}

/-- **A thread's space slot set appends at most one write**: the retire of the
object its old capability was the last to name. -/
theorem threadSlotSet (ec : Concurrency.CoreId) (hP : ∀ w, w.teardownShape → P w)
    (st : SystemState) (tid : SeLe4n.ThreadId) (slot : SeLe4n.Slot) (srcCNode : SeLe4n.ObjId)
    (srcSlot : SeLe4n.Slot) (rights : AccessRightSet) (data : UInt64) :
    WritesStage P 1 st (Kernel.threadSlotSet ec st tid slot srcCNode srcSlot rights data) := by
  unfold Kernel.threadSlotSet
  exact (of_pending_eq (k := 0) (threadSlotCopied_pending ..)).trans (retireFinalObject ec hP _ _ _)

/-- **A space change's three slot sets append at most three writes.** -/
theorem copyThreadSpacesPerform (ec : Concurrency.CoreId) (hP : ∀ w, w.teardownShape → P w)
    (st : SystemState) (tid : SeLe4n.ThreadId) (cnCNode : SeLe4n.ObjId) (cnSlot : SeLe4n.Slot)
    (vrCNode : SeLe4n.ObjId) (vrSlot : SeLe4n.Slot) (cnData : UInt64) (fhCNode : SeLe4n.ObjId)
    (fhSlot : SeLe4n.Slot) :
    WritesStage P 3 st
      (Kernel.copyThreadSpacesPerform ec st tid cnCNode cnSlot vrCNode vrSlot cnData fhCNode fhSlot) := by
  unfold Kernel.copyThreadSpacesPerform
  exact ((threadSlotSet ec hP _ _ _ _ _ _ _).trans
    ((threadSlotSet ec hP _ _ _ _ _ _ _).trans (threadSlotSet ec hP _ _ _ _ _ _ _)))

/-- **`.tcbSetSpace` without the zombie delete appends at most three writes.** -/
theorem copyThreadSpaces (ec : Concurrency.CoreId) (hP : ∀ w, w.teardownShape → P w)
    {st st' : SystemState} {vtid : SeLe4n.ValidThreadId} {cnSrc vrSrc : CSpaceAddr}
    {cnData : UInt64} {fhSrc : CSpaceAddr}
    (h : Kernel.copyThreadSpaces ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') :
    WritesStage P 3 st st' := by
  unfold Kernel.copyThreadSpaces at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (simp only [Except.ok.injEq] at h; subst h; exact copyThreadSpacesPerform ec hP ..)

/-- The sets after the old root's delete append at most three writes. -/
theorem copyThreadSpacesAfterDelete (ec : Concurrency.CoreId) (hP : ∀ w, w.teardownShape → P w)
    (vtid : SeLe4n.ValidThreadId) (cnCNode : SeLe4n.ObjId) (cnSlot : SeLe4n.Slot)
    (vrCNode : SeLe4n.ObjId) (vrSlot : SeLe4n.Slot) (cnData : UInt64) (fhCNode : SeLe4n.ObjId)
    (fhSlot : SeLe4n.Slot) (s : SystemState) :
    WritesStage P 3 s
      (Kernel.copyThreadSpacesAfterDelete ec vtid cnCNode cnSlot vrCNode vrSlot cnData fhCNode fhSlot s) := by
  unfold Kernel.copyThreadSpacesAfterDelete
  split
  · exact copyThreadSpacesPerform ec hP ..
  · exact refl P 3 s

/-- **A space change through the zombie delete appends at most 503 writes**:
the old CSpace root's zombie delete (`zombieDeleteRun`, ≤ 500), then the three
sets. -/
theorem copyThreadSpacesAfterZombie (ec : Concurrency.CoreId) (hP : ∀ w, w.teardownShape → P w)
    (st : SystemState) (vtid : SeLe4n.ValidThreadId) (cnCNode : SeLe4n.ObjId) (cnSlot : SeLe4n.Slot)
    (vrCNode : SeLe4n.ObjId) (vrSlot : SeLe4n.Slot) (cnData : UInt64) (fhCNode : SeLe4n.ObjId)
    (fhSlot : SeLe4n.Slot) :
    WritesStage P 503 st
      (Kernel.copyThreadSpacesAfterZombie ec st vtid cnCNode cnSlot vrCNode vrSlot cnData fhCNode
        fhSlot) := by
  unfold Kernel.copyThreadSpacesAfterZombie
  rw [zombieDeleteRunK_eq]
  have h := zombieDeleteRun ec hP vtid.val.toObjId TCB.cspaceRootSlot st (P := P)
  repeat' split
  · exact h.mono (by omega)
  · exact h.mono (by omega)
  · exact h.trans (copyThreadSpacesAfterDelete ec hP ..)

/-- An admitted space change's writes append at most 503. -/
theorem copyThreadSpacesZombiePerform (ec : Concurrency.CoreId) (hP : ∀ w, w.teardownShape → P w)
    (st : SystemState) (vtid : SeLe4n.ValidThreadId) (cnCNode : SeLe4n.ObjId) (cnSlot : SeLe4n.Slot)
    (vrCNode : SeLe4n.ObjId) (vrSlot : SeLe4n.Slot) (cnData : UInt64) (fhCNode : SeLe4n.ObjId)
    (fhSlot : SeLe4n.Slot) :
    WritesStage P 503 st
      (Kernel.copyThreadSpacesZombiePerform ec st vtid cnCNode cnSlot vrCNode vrSlot cnData fhCNode
        fhSlot) := by
  unfold Kernel.copyThreadSpacesZombiePerform
  split
  · exact (copyThreadSpacesPerform ec hP ..).mono (by omega)
  · exact copyThreadSpacesAfterZombie ec hP ..

/-- **`.tcbSetSpace` appends at most 503 writes.** -/
theorem copyThreadSpacesZombie (ec : Concurrency.CoreId) (hP : ∀ w, w.teardownShape → P w)
    {st st' : SystemState} {vtid : SeLe4n.ValidThreadId} {cnSrc vrSrc : CSpaceAddr}
    {cnData : UInt64} {fhSrc : CSpaceAddr}
    (h : Kernel.copyThreadSpacesZombie ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') :
    WritesStage P 503 st st' := by
  unfold Kernel.copyThreadSpacesZombie at h
  split at h
  · simp only [Except.ok.injEq] at h; subst h; exact copyThreadSpacesZombiePerform ec hP ..
  · exact (copyThreadSpaces ec hP h).mono (by omega)

/-- **An admitted revocation appends at most 500 writes**: the delete loop from
the revoke head, five a unit for its 100 units. -/
theorem cspaceRevokePerformAt (ec : Concurrency.CoreId) (hP : ∀ w, w.teardownShape → P w)
    (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) :
    WritesStage P 500 st (Kernel.cspaceRevokePerformAt ec cnode slot st) := by
  unfold Kernel.cspaceRevokePerformAt
  exact deleteLoop ec hP cnode slot true 0 st

/-- **`.cspaceRevoke` appends at most 500 writes.** -/
theorem cspaceRevokeCdtFinalising (ec : Concurrency.CoreId) (hP : ∀ w, w.teardownShape → P w)
    {addr : CSpaceAddr} {st st' : SystemState}
    (h : Kernel.cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) :
    WritesStage P 500 st st' := by
  unfold Kernel.cspaceRevokeCdtFinalising at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h; subst h;
       exact cspaceRevokePerformAt ec hP _ _ st)

end WritesStage

end SeLe4n.Kernel
