-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.KernelKept.Part8

/-! # The physical writes a retype appends

A retype resets its untyped, then carves its window.  The reset clears one chunk
a turn and records one `zeroRange` per chunk (`resetChunkWrite`), at most
`deleteWorkUnitLimit` turns a call, because it stops at the delete loop's
preemption check; each carve records the one page zeroing its scrub owes, or
nothing (`CarveRequest.scrubStores`).  So a retype of `count` objects appends at
most `100 + count` writes, and the window's range check bounds the count by
the fan-out limit (`WritesStage.untypedRetypeFromCap`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture

/-- **The write one reset chunk records**: the chunk below free index `fi`
cleared. -/
def resetChunkWrite (ut : UntypedObject) (fi : UInt64) : PhysicalWrite :=
  .zeroRange (SeLe4n.PAddr.ofWord (ut.regionBase.word + untypedResetOffset ut fi))
    (untypedResetLength ut fi)

/-- **A reset chunk appends exactly its clear.** -/
theorem untypedResetChunk_pending (src : CSpaceAddr) (ut : UntypedObject) (fi : UInt64)
    (st : SystemState) :
    (untypedResetChunk src ut fi st).pendingPhysicalWrites =
      st.pendingPhysicalWrites ++ [resetChunkWrite ut fi] := by
  unfold untypedResetChunk resetChunkWrite
  simp [SystemState.pendingPhysicalWrites, SystemState.recordPhysicalWrite]

/-- A turn the reset loop goes on to has run fewer chunks than the limit. -/
theorem units_lt_of_deletePreemptAfter_false {units : UInt64} {st : SystemState}
    (h : deletePreemptAfter units st = false) : units.toNat < 100 := by
  unfold deletePreemptAfter at h
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  have h1 := h.1
  rw [deleteWorkUnitLimit_eq, UInt64.not_le] at h1
  exact UInt64.lt_iff_toNat_lt.mp h1

/-- **The writes a carve's scrub records**: a RAM frame's, a root's or a table's
page zeroed; nothing for any other kind or for a device frame. -/
def CarveRequest.scrubStores (ut : UntypedObject) (idx : Nat) : CarveRequest → List PhysicalWrite
  | .frame => if (untypedNextFrame ut idx).isDevice then []
      else [.zeroPage (untypedNextFrame ut idx).base]
  | .vspaceRoot | .pageTable => [.zeroPage (untypedNextFrame ut (idx + tablePageOffset)).base]
  | _ => []

theorem CarveRequest.scrubStores_length_le (ut : UntypedObject) (idx : Nat) (req : CarveRequest) :
    (req.scrubStores ut idx).length ≤ 1 := by
  cases req <;> simp only [CarveRequest.scrubStores] <;> (try split) <;> simp

/-- **A scrub appends exactly its stores.** -/
theorem CarveRequest.scrub_pending (st : SystemState) (ut : UntypedObject) (idx : Nat)
    (req : CarveRequest) :
    (req.scrub st ut idx).pendingPhysicalWrites =
      st.pendingPhysicalWrites ++ req.scrubStores ut idx := by
  cases req <;> simp only [CarveRequest.scrub, CarveRequest.scrubStores, List.append_nil]
  all_goals first
    | (unfold carveZeroFrame; split <;> simp_all [SystemState.pendingPhysicalWrites])
    | simp [SystemState.pendingPhysicalWrites]

/-- The carve's bookkeeping after its scrub records nothing: the capability
stored, the derivation and the carve recorded. -/
theorem carveTail_pending (s : SystemState) (c : SeLe4n.ObjId) (f : CNode → CNode)
    (p d : SlotRef) (op : DerivationOp) (u : SeLe4n.ObjId) (ch : UntypedChild) :
    (((s.storeCNodeWith c f).cdtAddChild p d op).recordCarve u ch).pendingPhysicalWrites =
      s.pendingPhysicalWrites :=
  LedgerKept.pending_of_fields (by simp [SystemState.recordCarve])
    (by simp [SystemState.recordCarve])

/-- The carve's stage writes record nothing. -/
theorem untypedStageWrites_pending (a : CSpaceAddr) (idx : Nat) (childId : SeLe4n.ObjId)
    (o : KernelObject) (size : Nat) (s : SystemState) :
    (untypedStageWrites a idx childId o size s).pendingPhysicalWrites = s.pendingPhysicalWrites :=
  LedgerKept.pending_of_fields
    (by simp only [untypedStageWrites, setCapFreeIndex, storedState]; split <;> simp_all; ledger_close)
    (by simp only [untypedStageWrites, setCapFreeIndex, storedState]; split <;> simp_all; ledger_close)

namespace WritesStage

variable {P : PhysicalWrite → Prop}

/-- **The reset loop appends one clear a turn**, so at most the turns left
below `deleteWorkUnitLimit`. -/
theorem untypedResetLoop (src : CSpaceAddr) (ut : UntypedObject)
    (hP : ∀ fi, P (resetChunkWrite ut fi)) :
    ∀ (units fi : UInt64) (st : SystemState),
      WritesStage P (100 - units.toNat) st (Kernel.untypedResetLoop src ut units fi st) := by
  intro units fi st
  induction units, fi, st using Kernel.untypedResetLoop.induct src ut with
  | case1 units st =>
    rw [Kernel.untypedResetLoop]; simp only [↓reduceDIte]; exact refl P _ st
  | case2 units fi st h hS =>
    rw [Kernel.untypedResetLoop]; simp only [h, ↓reduceDIte, hS, ↓reduceIte]; exact refl P _ st
  | case3 units fi st h hS ih =>
    rw [Kernel.untypedResetLoop]
    simp only [h, ↓reduceDIte, hS, Bool.false_eq_true, ↓reduceIte]
    have hlt := units_lt_of_deletePreemptAfter_false (Bool.eq_false_iff.mpr hS)
    have hc : WritesStage P 1 st (untypedResetChunk src ut fi st) :=
      ⟨[resetChunkWrite ut fi], untypedResetChunk_pending src ut fi st, by simp,
        by simpa using hP fi⟩
    refine (hc.trans ih).mono ?_
    rw [UInt64.toNat_add]
    show 1 + (100 - (units.toNat + 1) % 2 ^ 64) ≤ 100 - units.toNat
    omega

/-- **A retype's reset appends at most `100` clears.** -/
theorem untypedRetypeReset (src : CSpaceAddr)
    (hP : ∀ ut fi, P (resetChunkWrite ut fi)) (st : SystemState) :
    WritesStage P 100 st (Kernel.untypedRetypeReset src st) := by
  unfold Kernel.untypedRetypeReset
  repeat' split
  all_goals first
    | exact refl P _ st
    | exact of_ledger_eq (by simp) (by simp)
    | exact untypedResetLoop src _ (hP _) 0 _ st
    | exact ((of_ledger_eq (k := 0) (by simp) (by simp)).trans
        (untypedResetLoop src _ (hP _) 0 _ _)).mono (by simp)

/-- **A carve appends its scrub's stores**, at most one. -/
theorem untypedRetypePerformAt (src dst : CSpaceAddr) (childId : SeLe4n.ObjId)
    (req : CarveRequest) (hP : ∀ ut idx, ∀ w ∈ req.scrubStores ut idx, P w) (st : SystemState) :
    WritesStage P 1 st (Kernel.untypedRetypePerformAt src dst childId req st) := by
  unfold Kernel.untypedRetypePerformAt
  split
  next utCap _ =>
    split
    next =>
      split
      next ut _ =>
        refine ⟨req.scrubStores ut (req.carveIndex ut (retypeFreeIndex st src utCap)), ?_,
          CarveRequest.scrubStores_length_le _ _ _, hP _ _⟩
        rw [carveTail_pending, CarveRequest.scrub_pending, untypedStageWrites_pending]
      next => exact refl P 1 st
    next => exact refl P 1 st
  next => exact refl P 1 st

/-- **A window's carves append one scrub's stores each**, so at most their
number. -/
theorem untypedRetypeWindowWrites (src dst : CSpaceAddr) (ids : Nat → SeLe4n.ObjId)
    (req : CarveRequest) (hP : ∀ ut idx, ∀ w ∈ req.scrubStores ut idx, P w) :
    ∀ (i k : Nat) (st : SystemState),
      WritesStage P k st (Kernel.untypedRetypeWindowWrites src dst ids req i k st)
  | _, 0, st => refl P 0 st
  | i, k + 1, st => by
    rw [Kernel.untypedRetypeWindowWrites]
    split
    · exact ((untypedRetypePerformAt src _ _ req hP st).trans
        (untypedRetypeWindowWrites src dst ids req hP (i + 1) k _)).mono (by omega)
    · exact refl P _ st

/-- **An admitted window appends at most `count` writes.** -/
theorem untypedRetypeWindowResult (src dst : CSpaceAddr) (req : CarveRequest) (count : Nat)
    (hP : ∀ ut idx, ∀ w ∈ req.scrubStores ut idx, P w) (st : SystemState) :
    WritesStage P count st (Kernel.untypedRetypeWindowResult src dst req count st) :=
  let h := untypedRetypeWindowWrites src dst (windowObjId st.idPools (windowUntypedId st src)) req
    hP 0 count st
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2⟩

/-- **A retype invocation appends at most `100 + count` writes**: its reset's
clears, then its window's scrubs. -/
theorem untypedRetypeInvoke {src dst : CSpaceAddr} {req : CarveRequest} {count : Nat}
    {st st' : SystemState} (h : Kernel.untypedRetypeInvoke src dst req count st = .ok ((), st'))
    (hR : ∀ ut fi, P (resetChunkWrite ut fi))
    (hP : ∀ ut idx, ∀ w ∈ req.scrubStores ut idx, P w) :
    WritesStage P (100 + count) st st' := by
  rcases (untypedRetypeInvoke_ok h).2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact (untypedRetypeReset src hR st).mono (by omega)
  · exact (untypedRetypeReset src hR st).trans (untypedRetypeWindowResult src dst req count hP _)

/-- **The slots a retype resolves bound its object count by the fan-out limit**:
the window's range check (`retypeWindowRefusalNat`) runs on the success path and
refuses a count past `Concurrency.retypeFanOutLimit`. -/
theorem resolveRetypeSlots_count_le {tid : SeLe4n.ThreadId} {srcAddr rootAddr index : SeLe4n.CPtr}
    {depth offset count : Nat} {st : SystemState} {p : CSpaceAddr × CSpaceAddr}
    (h : resolveRetypeSlots tid srcAddr rootAddr index depth offset count st = .ok p) :
    count ≤ Concurrency.retypeFanOutLimit := by
  unfold resolveRetypeSlots retypeWindowRefusalNat at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (rename_i hN; revert hN
       split <;> (try split) <;> (try split) <;> intro hN <;> first
         | (cases hN; done)
         | omega)

/-- **A retype from its capability appends at most `100` plus the fan-out limit
writes**: at most `100` reset chunks a call, and one zeroing for each object of
a count the window's range check bounds by `Concurrency.retypeFanOutLimit`. -/
theorem untypedRetypeFromCap {tid : SeLe4n.ThreadId} {ec : Concurrency.CoreId}
    {srcAddr : SeLe4n.CPtr} {root? : Option SeLe4n.CPtr} {args : SyscallArgDecode.UntypedRetypeArgs}
    {st st' : SystemState}
    (h : Kernel.untypedRetypeFromCap tid ec srcAddr root? (.ok args) st = .ok ((), st'))
    (hR : ∀ ut fi, P (resetChunkWrite ut fi))
    (hP : ∀ req : CarveRequest, ∀ ut idx, ∀ w ∈ req.scrubStores ut idx, P w) :
    WritesStage P (100 + Concurrency.retypeFanOutLimit) st st' := by
  unfold Kernel.untypedRetypeFromCap at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | cases h
    | skip
  rename_i hS
  exact (untypedRetypeInvoke h hR (hP _)).mono (by have := resolveRetypeSlots_count_le hS; omega)

/-- A stage whose every write satisfies `False` appends nothing. -/
theorem pending_eq_of_false {k : Nat} {st st' : SystemState}
    (h : WritesStage (fun _ => False) k st st') :
    st'.pendingPhysicalWrites = st.pendingPhysicalWrites := by
  obtain ⟨ws, e, -, p⟩ := h
  cases ws with
  | nil => rw [e, List.append_nil]
  | cons w _ => exact (p w (List.mem_cons_self ..)).elim

/-- WS-UC UC9: **a reset that clears no bytes records nothing**. -/
theorem untypedRetypeReset_of_not_clearing {src : CSpaceAddr} {st : SystemState}
    (h : untypedResetClearsRegion src st = false) :
    WritesStage (fun _ => False) 0 st (Kernel.untypedRetypeReset src st) := by
  unfold untypedResetClearsRegion at h
  unfold Kernel.untypedRetypeReset
  cases hL : SystemState.lookupSlotCap st src with
  | none => exact refl _ _ st
  | some cap =>
    simp only [hL] at h ⊢
    cases hT : cap.target with
    | object untypedId =>
      simp only [hT] at h ⊢
      cases hU : st.getUntyped? untypedId with
      | none => exact refl _ _ st
      | some ut =>
        simp only [hU, Bool.and_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq] at h ⊢
        by_cases hC : hasCdtChildren st src = true
        · simp only [hC, ↓reduceIte]; exact refl _ _ st
        simp only [hC, Bool.false_eq_true, ↓reduceIte]
        by_cases hZ : cap.freeIndexWord = 0
        · simp only [hZ, ↓reduceIte]; exact refl _ _ st
        simp only [hZ, ↓reduceIte]
        have hDv : ut.isDevice = true := by
          rcases h with (h | h) | h
          · exact absurd h hC
          · exact absurd h hZ
          · simpa using h
        simp only [hDv, ↓reduceIte]
        exact of_ledger_eq (by simp) (by simp)
    | _ => exact refl _ _ st

/-- WS-UC UC10: **a write a carve built in its range hands the commit**: the
zero of a table page, and only for a kind whose range declares that page
(`regionPageW`).  The HAL keeps every cell of the range off its declared page
and admits that page's zero once, after the build (`region::admit_page_zero`),
so the zero clears the table the carve made and no cell of any object.  A kind
whose range declares no page hands the commit nothing
(`CarveRequest.not_regionWrite`). -/
def _root_.SeLe4n.Kernel.CarveRequest.regionWrite (req : CarveRequest) (w : PhysicalWrite) : Prop :=
  regionPageW req.kindWord = tablePageOffsetWord ∧
    ∃ ut idx, w = .zeroPage (untypedNextFrame ut (idx + tablePageOffset)).base

/-- A kind whose range declares no page has no region write. -/
theorem CarveRequest.not_regionWrite {req : CarveRequest} (h : regionPageW req.kindWord = 0)
    (w : PhysicalWrite) : ¬ req.regionWrite w := fun ⟨hP, _⟩ => by
  rw [h] at hP; exact absurd hP (by decide)

/-- **A carve of a kind built in its range scrubs only its declared page.** -/
theorem CarveRequest.scrubStores_regionWrite {req : CarveRequest}
    (h : carvesIntoRange req.kindWord = true) (ut : UntypedObject) (idx : Nat) :
    ∀ w ∈ req.scrubStores ut idx, req.regionWrite w := by
  intro w hw
  cases req <;> simp_all [CarveRequest.kindWord, CarveRequest.scrubStores, carvesIntoRange,
    CarveRequest.regionWrite, regionPageW] <;> exact ⟨ut, idx, rfl⟩

/-- WS-UC UC9, UC10: **a retype that builds an object in its range hands the
commit only its declared pages' zeroes**: such a call either stops after its
reset and builds nothing (`untypedRetypeStops`), or owes no clearing reset
(`untypedRetypeResetK`) and carves a kind whose only scrub is the zero of its
range's table page (`CarveRequest.regionWrite`).  So no write the commit applies
touches a cell of an object the call built. -/
theorem untypedRetypeInvoke_region {src dst : CSpaceAddr} {req : CarveRequest} {count : Nat}
    {st st' : SystemState} (h : Kernel.untypedRetypeInvoke src dst req count st = .ok ((), st'))
    (hK : carvesIntoRange req.kindWord = true) :
    (untypedRetypeStops src req st = true ∧ st' = Kernel.untypedRetypeReset src st) ∨
      WritesStage req.regionWrite count st st' := by
  unfold Kernel.untypedRetypeInvoke at h
  cases hR : untypedRetypeWindowRefusal st src dst req count with
  | some e => rw [hR] at h; cases h
  | none =>
  rw [hR] at h
  dsimp only at h
  cases hS : untypedRetypeStops src req st with
  | true =>
    rw [hS] at h
    simp only [↓reduceIte, Except.ok.injEq, Prod.mk.injEq, true_and] at h
    exact .inl ⟨rfl, h.symm⟩
  | false =>
    rw [hS] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq, true_and] at h
    subst h
    right
    have hC : untypedResetClearsRegion src st = false := by
      unfold untypedRetypeStops at hS
      rw [hK] at hS
      simp only [Bool.true_and, Bool.or_eq_false_iff] at hS
      exact hS.1
    have h0 := ((untypedRetypeReset_of_not_clearing hC).weaken (Q := req.regionWrite)
      (fun _ hF => hF.elim)).trans
      (untypedRetypeWindowResult src dst req count
        (fun ut idx w hw => CarveRequest.scrubStores_regionWrite hK ut idx w hw) _)
    exact h0.mono (by omega)

end WritesStage

open Architecture in
/-- **A MakePool records no physical write**: its one carve is a pool, whose
scrub writes nothing (seL4's `memzero` of the pool is the fresh table). -/
theorem asidControlMakePoolPerform_pending (parent dst : CSpaceAddr) (k : Nat)
    (st : SystemState) :
    (asidControlMakePoolPerform parent dst k st).pendingPhysicalWrites =
      st.pendingPhysicalWrites := by
  unfold asidControlMakePoolPerform
  have e : ∀ X : SystemState, (withAsidPoolMade X k (asidControlPoolObjId st parent)).pendingPhysicalWrites =
      X.pendingPhysicalWrites := fun X => LedgerKept.pending_of_fields (by simp) (by simp)
  rw [e]
  exact WritesStage.pending_eq_of_false
    (WritesStage.untypedRetypeWindowResult parent dst (.asidPool k) 1
      (by intro ut idx w hw; simp [CarveRequest.scrubStores] at hw) st)

namespace WritesStage

variable {P : PhysicalWrite → Prop} {k : Nat}

open Architecture in
/-- A MakePool's writes append nothing. -/
theorem asidControlMakePoolPerform (parent dst : CSpaceAddr) (n : Nat) (st : SystemState) :
    WritesStage P k st (Architecture.asidControlMakePoolPerform parent dst n st) :=
  of_pending_eq (asidControlMakePoolPerform_pending parent dst n st)

open Architecture in
/-- **A MakePool appends nothing.** -/
theorem asidControlMakePool {parent : CSpaceAddr} {rootCap? : Option Capability}
    {index : SeLe4n.CPtr} {depth : Nat} {st st' : SystemState}
    (h : Architecture.asidControlMakePool parent rootCap? index depth st = .ok ((), st')) :
    WritesStage P k st st' := by
  obtain ⟨dst, n, -, rfl⟩ := asidControlMakePool_ok h
  exact asidControlMakePoolPerform parent dst n st

end WritesStage

end SeLe4n.Kernel
