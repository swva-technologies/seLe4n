-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Lifecycle.Operations.ScrubAndUntyped
import SeLe4n.Kernel.Capability.FrameFinalise

/-!
# An untyped's reset clears its region, a chunk at a time

WS-UC UC8, seL4's `resetUntypedCap`.  A retype through an untyped capability
with no derivation child resets the untyped first: its region below the
capability's free index is cleared from the top down, one chunk at a time, and
after each chunk the free index is lowered to the chunk's start.  The progress
lives in the capability's free index, as in seL4, so a call that stops at a
preemption point leaves a state from which the restarted retype carries on.

* A chunk is the smaller of a page and the region (`untypedResetChunkWord`).
  It is cleared by one ledger entry (`PhysicalWrite.zeroRange`), and the model
  performs the same write on its memory.
* The loop stops where the delete loop stops (`deletePreemptAfter`, D91, D92):
  once it has cleared 100 chunks in this call, or when the ledger lacks the
  margin for another.  It returns the state alone: whether it finished is the
  capability's free index, read afterwards (`0` when the region is clear).
* Each chunk lowers the free index (`untypedResetOffset_lt`), so the loop ends,
  and a stopped reset that ran a chunk leaves a lower free index, so restarts
  end (`untypedResetLoop_freeIndex_lt`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **The bytes one chunk of a reset clears**: a page, or the whole region when
it is smaller. -/
@[inline] def untypedResetChunkWord (ut : UntypedObject) : UInt64 :=
  if ut.regionSizeWord < 4096 then ut.regionSizeWord else 4096

/-- A chunk is at most a page. -/
theorem untypedResetChunkWord_le (ut : UntypedObject) :
    (untypedResetChunkWord ut).toNat ≤ 4096 := by
  unfold untypedResetChunkWord
  split
  · next h =>
    rw [UInt64.lt_iff_toNat_lt] at h
    have h4 : (4096 : UInt64).toNat = 4096 := rfl
    omega
  · simp

/-- **Where the chunk below free index `fi` starts**: `fi - 1` rounded down to
the chunk, so the chunk `[offset, offset + chunk)` covers the byte just below
`fi`. -/
@[inline] def untypedResetOffset (ut : UntypedObject) (fi : UInt64) : UInt64 :=
  (fi - 1) / untypedResetChunkWord ut * untypedResetChunkWord ut

/-- The offset's number: `fi - 1` rounded down to the chunk, with no wrap. -/
theorem untypedResetOffset_toNat (ut : UntypedObject) {fi : UInt64} (h : fi ≠ 0) :
    (untypedResetOffset ut fi).toNat =
      (fi.toNat - 1) / (untypedResetChunkWord ut).toNat * (untypedResetChunkWord ut).toNat := by
  have hfi : 0 < fi.toNat := by
    rcases Nat.eq_zero_or_pos fi.toNat with h0 | h0
    · exact absurd (UInt64.toNat_inj.mp (by simpa using h0)) h
    · exact h0
  have hsub : (fi - 1).toNat = fi.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp
  unfold untypedResetOffset
  rw [UInt64.toNat_mul, UInt64.toNat_div, hsub]
  apply Nat.mod_eq_of_lt
  have hle := Nat.div_mul_le_self (fi.toNat - 1) (untypedResetChunkWord ut).toNat
  have := fi.toNat_lt_size
  simp only [UInt64.size] at this
  omega

/-- **Each chunk lowers the free index.** -/
theorem untypedResetOffset_lt (ut : UntypedObject) {fi : UInt64} (h : fi ≠ 0) :
    (untypedResetOffset ut fi).toNat < fi.toNat := by
  rw [untypedResetOffset_toNat ut h]
  have hfi : fi.toNat ≠ 0 := fun h0 => h (UInt64.toNat_inj.mp (by simpa using h0))
  have := Nat.div_mul_le_self (fi.toNat - 1) (untypedResetChunkWord ut).toNat
  omega

/-- **The chunk covers the byte just below the free index**, when the chunk is
not empty: `fi ≤ offset + chunk`. -/
theorem untypedResetOffset_add_chunk (ut : UntypedObject) {fi : UInt64} (h : fi ≠ 0)
    (hc : 0 < (untypedResetChunkWord ut).toNat) :
    fi.toNat ≤ (untypedResetOffset ut fi).toNat + (untypedResetChunkWord ut).toNat := by
  rw [untypedResetOffset_toNat ut h]
  have hfi : fi.toNat ≠ 0 := fun h0 => h (UInt64.toNat_inj.mp (by simpa using h0))
  have := Nat.lt_div_mul_add (a := fi.toNat - 1) hc
  omega

/-- **One chunk of a reset**: the chunk below free index `fi` cleared (the
model's memory and one ledger entry) and the capability in `src` given the
chunk's start as its free index. -/
@[inline] def untypedResetChunk (src : CSpaceAddr) (ut : UntypedObject) (fi : UInt64)
    (st : SystemState) : SystemState :=
  let c := untypedResetChunkWord ut
  let off := untypedResetOffset ut fi
  let base := SeLe4n.PAddr.ofWord (ut.regionBase.word + off)
  setCapFreeIndexWord
    ({ st with machine := SeLe4n.zeroMemoryRange st.machine base c.toNat }.recordPhysicalWrite
      (.zeroRange base c)) src off

/-- **The reset loop**: from free index `fi`, having cleared `units` chunks in
this call, clear chunk after chunk until the free index is `0` or the call
reaches a preemption point (`deletePreemptAfter`).  Whether it finished is
read afterwards from the capability's free index. -/
def untypedResetLoop (src : CSpaceAddr) (ut : UntypedObject) (units fi : UInt64)
    (st : SystemState) : SystemState :=
  if h : fi = 0 then st
  else if deletePreemptAfter units st then st
  else
    untypedResetLoop src ut (units + 1) (untypedResetOffset ut fi)
      (untypedResetChunk src ut fi st)
  termination_by fi.toNat
  decreasing_by exact untypedResetOffset_lt ut h

/-- **The free index the reset loop leaves**: the loop's own recursion, reading
only the free index and the preemption check.  The proofs read the loop's
progress off it; the compiled arm reads the capability. -/
noncomputable def untypedResetLoopIndex (src : CSpaceAddr) (ut : UntypedObject) (units fi : UInt64)
    (st : SystemState) : UInt64 :=
  if h : fi = 0 then fi
  else if deletePreemptAfter units st then fi
  else
    untypedResetLoopIndex src ut (units + 1) (untypedResetOffset ut fi)
      (untypedResetChunk src ut fi st)
  termination_by fi.toNat
  decreasing_by exact untypedResetOffset_lt ut h

/-- The index the loop leaves is at most the one it starts from. -/
theorem untypedResetLoopIndex_le (src : CSpaceAddr) (ut : UntypedObject) (units fi : UInt64)
    (st : SystemState) : (untypedResetLoopIndex src ut units fi st).toNat ≤ fi.toNat := by
  induction units, fi, st using untypedResetLoop.induct src ut with
  | case1 => rw [untypedResetLoopIndex]; simp
  | case2 units fi st h hP => rw [untypedResetLoopIndex]; simp [h, hP]
  | case3 units fi st h hP ih =>
    rw [untypedResetLoopIndex]
    simp only [h, ↓reduceDIte, hP, Bool.false_eq_true, ↓reduceIte]
    exact Nat.le_trans ih (Nat.le_of_lt (untypedResetOffset_lt ut h))

/-- **A loop that leaves a free index other than `0` stopped at a preemption
point**: the state it leaves asks the check to stop. -/
theorem untypedResetLoop_stopped (src : CSpaceAddr) (ut : UntypedObject) (units fi : UInt64)
    (st : SystemState) (h : untypedResetLoopIndex src ut units fi st ≠ 0) :
    ∃ u, deletePreemptAfter u (untypedResetLoop src ut units fi st) = true := by
  induction units, fi, st using untypedResetLoop.induct src ut with
  | case1 => rw [untypedResetLoopIndex] at h; simp at h
  | case2 units fi st hz hP =>
    rw [untypedResetLoop]; simp only [hz, ↓reduceDIte, hP, ↓reduceIte]; exact ⟨units, hP⟩
  | case3 units fi st hz hP ih =>
    rw [untypedResetLoopIndex] at h
    simp only [hz, ↓reduceDIte, hP, Bool.false_eq_true, ↓reduceIte] at h
    rw [untypedResetLoop]
    simp only [hz, ↓reduceDIte, hP, Bool.false_eq_true, ↓reduceIte]
    exact ih h

/-- **Restarts end**: a call that may run a chunk (the check lets its first
chunk through) from a free index other than `0` leaves a lower one. -/
theorem untypedResetLoopIndex_lt (src : CSpaceAddr) (ut : UntypedObject) (units fi : UInt64)
    (st : SystemState) (hfi : fi ≠ 0) (hGo : deletePreemptAfter units st = false) :
    (untypedResetLoopIndex src ut units fi st).toNat < fi.toNat := by
  rw [untypedResetLoopIndex]
  simp only [hfi, ↓reduceDIte, hGo, Bool.false_eq_true, ↓reduceIte]
  exact Nat.lt_of_le_of_lt (untypedResetLoopIndex_le _ _ _ _ _) (untypedResetOffset_lt ut hfi)

/-- **A chunk's writes, read in order**: the memory cleared and the entry
recorded (`untypedResetClear`), then the free index lowered. -/
noncomputable def untypedResetClear (ut : UntypedObject) (fi : UInt64) (st : SystemState) :
    SystemState :=
  let base := SeLe4n.PAddr.ofWord (ut.regionBase.word + untypedResetOffset ut fi)
  { st with machine := SeLe4n.zeroMemoryRange st.machine base (untypedResetChunkWord ut).toNat
    }.recordPhysicalWrite (.zeroRange base (untypedResetChunkWord ut))

theorem untypedResetChunk_eq (src : CSpaceAddr) (ut : UntypedObject) (fi : UInt64)
    (st : SystemState) :
    untypedResetChunk src ut fi st =
      setCapFreeIndex (untypedResetClear ut fi st) src (untypedResetOffset ut fi).toNat := by
  unfold untypedResetChunk untypedResetClear
  rw [setCapFreeIndexWord_eq]

/-- Clearing a chunk writes no object. -/
@[simp] theorem untypedResetClear_objects (ut : UntypedObject) (fi : UInt64) (st : SystemState) :
    (untypedResetClear ut fi st).objects = st.objects := rfl

/-- **The capability the reset loop leaves in its slot**: the one it started
from, holding the free index the loop leaves (`untypedResetLoopIndex`). -/
theorem untypedResetLoop_capAt (src : CSpaceAddr) (ut : UntypedObject) (cap : Capability)
    (units fi : UInt64) (st : SystemState) (cn : CNode) (hInv : st.objects.invExt)
    (hO : st.objects[src.cnode]? = some (.cnode cn))
    (hL : cn.lookup src.slot = some (cap.withFreeIndexWord fi)) :
    ∃ cn', (untypedResetLoop src ut units fi st).objects[src.cnode]? = some (.cnode cn') ∧
      cn'.lookup src.slot =
        some (cap.withFreeIndexWord (untypedResetLoopIndex src ut units fi st)) ∧
      (untypedResetLoop src ut units fi st).objects.invExt := by
  induction units, fi, st using untypedResetLoop.induct src ut generalizing cn with
  | case1 units st =>
    rw [untypedResetLoop, untypedResetLoopIndex]; simp only [↓reduceDIte]
    exact ⟨cn, hO, hL, hInv⟩
  | case2 units fi st hz hP =>
    rw [untypedResetLoop, untypedResetLoopIndex]
    simp only [hz, ↓reduceDIte, hP, ↓reduceIte]
    exact ⟨cn, hO, hL, hInv⟩
  | case3 units fi st hz hP ih =>
    rw [untypedResetLoop, untypedResetLoopIndex]
    simp only [hz, ↓reduceDIte, hP, Bool.false_eq_true, ↓reduceIte]
    have hInv1 : (untypedResetClear ut fi st).objects.invExt := hInv
    have hInv' : (untypedResetChunk src ut fi st).objects.invExt := by
      rw [untypedResetChunk_eq]; exact setCapFreeIndex_preserves_objects_invExt hInv1
    have hO' : (untypedResetChunk src ut fi st).objects[src.cnode]? =
        some (.cnode (cn.setFreeIndex src.slot (untypedResetOffset ut fi).toNat)) := by
      rw [untypedResetChunk_eq]; exact setCapFreeIndex_objects_self hInv1 hO
    refine ih _ hInv' hO' ?_
    rw [CNode.setFreeIndex_of_lookup hL, CNode.lookup_insert_eq _ _ _ (CNode.slotsUnique_holds _)
      (CNode.slotAddressable_of_lookup _ _ _ hL)]
    simp [Capability.withFreeIndex, Capability.withFreeIndexWord]

/-- **The bytes of `ut`'s region from offset `k` up are zero** in memory `m`. -/
def untypedRegionZeroFrom (m : SeLe4n.GhostMemory) (ut : UntypedObject) (k : Nat) : Prop :=
  ∀ a : SeLe4n.PAddr, ut.regionBase.toNat + k ≤ a.toNat →
    a.toNat < ut.regionBase.toNat + ut.regionSize → m a = 0

/-- The memory a chunk leaves: the chunk's bytes zero, the rest as they were. -/
theorem untypedResetClear_memory (ut : UntypedObject) (fi : UInt64) (st : SystemState)
    (hNoWrap : ut.regionBase.toNat + ut.regionSize < 2 ^ 64) (hfi : fi.toNat ≤ ut.regionSize)
    (hz : fi ≠ 0) (a : SeLe4n.PAddr) :
    (untypedResetClear ut fi st).machine.memory a =
      if ut.regionBase.toNat + (untypedResetOffset ut fi).toNat ≤ a.toNat ∧
          a.toNat < ut.regionBase.toNat + (untypedResetOffset ut fi).toNat +
            (untypedResetChunkWord ut).toNat
      then 0 else st.machine.memory a := by
  have hOff := untypedResetOffset_lt ut hz
  have hBase : (ut.regionBase.word + untypedResetOffset ut fi).toNat =
      ut.regionBase.toNat + (untypedResetOffset ut fi).toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by
      show ut.regionBase.word.toNat + _ < 2 ^ 64
      have : ut.regionBase.word.toNat = ut.regionBase.toNat := rfl
      omega)
  unfold untypedResetClear
  simp only [SystemState.recordPhysicalWrite, SeLe4n.zeroMemoryRange]
  show (st.machine.memory.zeroRange _ _).read a = _
  rw [SeLe4n.GhostMemory.read_zeroRange]
  simp only [SeLe4n.PAddr.toNat, SeLe4n.PAddr.val_ofWord, hBase]
  rfl

/-- **One chunk keeps the region's zero tail and lowers it to the chunk.** -/
theorem untypedResetChunk_zeroFrom (src : CSpaceAddr) (ut : UntypedObject) (fi : UInt64)
    (st : SystemState) (hNoWrap : ut.regionBase.toNat + ut.regionSize < 2 ^ 64)
    (hfi : fi.toNat ≤ ut.regionSize) (hz : fi ≠ 0)
    (hc : 0 < (untypedResetChunkWord ut).toNat)
    (h : untypedRegionZeroFrom st.machine.memory ut fi.toNat) :
    untypedRegionZeroFrom (untypedResetChunk src ut fi st).machine.memory ut
      (untypedResetOffset ut fi).toNat := by
  intro a hLo hHi
  rw [untypedResetChunk_eq, setCapFreeIndex_machine,
    untypedResetClear_memory ut fi st hNoWrap hfi hz a]
  have hCov := untypedResetOffset_add_chunk ut hz hc
  split
  · rfl
  · next hOut => exact h a (by omega) hHi

/-- A region of at least one byte has a chunk of at least one byte. -/
theorem untypedResetChunkWord_pos (ut : UntypedObject) (h : 0 < ut.regionSize) :
    0 < (untypedResetChunkWord ut).toNat := by
  unfold untypedResetChunkWord
  split
  · exact h
  · decide

/-- **The reset loop leaves the region zero from the free index it stops at**,
given the region zero from the free index it starts at. -/
theorem untypedResetLoop_zeroFrom (src : CSpaceAddr) (ut : UntypedObject) (units fi : UInt64)
    (st : SystemState) (hNoWrap : ut.regionBase.toNat + ut.regionSize < 2 ^ 64)
    (hfi : fi.toNat ≤ ut.regionSize)
    (h : untypedRegionZeroFrom st.machine.memory ut fi.toNat) :
    untypedRegionZeroFrom (untypedResetLoop src ut units fi st).machine.memory ut
      (untypedResetLoopIndex src ut units fi st).toNat := by
  induction units, fi, st using untypedResetLoop.induct src ut with
  | case1 units st =>
    rw [untypedResetLoop, untypedResetLoopIndex]; simp only [↓reduceDIte]; exact h
  | case2 units fi st hz hP =>
    rw [untypedResetLoop, untypedResetLoopIndex]
    simp only [hz, ↓reduceDIte, hP, ↓reduceIte]; exact h
  | case3 units fi st hz hP ih =>
    rw [untypedResetLoop, untypedResetLoopIndex]
    simp only [hz, ↓reduceDIte, hP, Bool.false_eq_true, ↓reduceIte]
    have hfi0 : fi.toNat ≠ 0 := fun h0 => hz (UInt64.toNat_inj.mp (by simpa using h0))
    have hc := untypedResetChunkWord_pos ut (by omega)
    exact ih (Nat.le_trans (Nat.le_of_lt (untypedResetOffset_lt ut hz)) hfi)
      (untypedResetChunk_zeroFrom src ut fi st hNoWrap hfi hz hc h)

/-- **A chunk stays inside the region** when the chunk divides the region's
size: it starts at a multiple of the chunk below the free index. -/
theorem untypedResetOffset_add_chunk_le (ut : UntypedObject) {fi : UInt64} (hz : fi ≠ 0)
    (hfi : fi.toNat ≤ ut.regionSize) (hDiv : (untypedResetChunkWord ut).toNat ∣ ut.regionSize) :
    (untypedResetOffset ut fi).toNat + (untypedResetChunkWord ut).toNat ≤ ut.regionSize := by
  rw [untypedResetOffset_toNat ut hz]
  have hfi0 : fi.toNat ≠ 0 := fun h0 => hz (UInt64.toNat_inj.mp (by simpa using h0))
  have hc := untypedResetChunkWord_pos ut (by omega)
  obtain ⟨m, hm⟩ := hDiv
  generalize (untypedResetChunkWord ut).toNat = c at hc hm ⊢
  have hq : (fi.toNat - 1) / c < m := by
    rw [Nat.div_lt_iff_lt_mul hc]; rw [hm] at hfi; rw [Nat.mul_comm]; omega
  calc (fi.toNat - 1) / c * c + c = ((fi.toNat - 1) / c + 1) * c := by rw [Nat.succ_mul]
    _ ≤ m * c := Nat.mul_le_mul_right _ hq
    _ = ut.regionSize := by rw [hm, Nat.mul_comm]

/-- **The reset loop writes no byte outside the region.** -/
theorem untypedResetLoop_memory_outside (src : CSpaceAddr) (ut : UntypedObject) (units fi : UInt64)
    (st : SystemState) (hNoWrap : ut.regionBase.toNat + ut.regionSize < 2 ^ 64)
    (hfi : fi.toNat ≤ ut.regionSize) (hDiv : (untypedResetChunkWord ut).toNat ∣ ut.regionSize)
    (a : SeLe4n.PAddr)
    (hOut : ¬(ut.regionBase.toNat ≤ a.toNat ∧ a.toNat < ut.regionBase.toNat + ut.regionSize)) :
    (untypedResetLoop src ut units fi st).machine.memory a = st.machine.memory a := by
  induction units, fi, st using untypedResetLoop.induct src ut with
  | case1 units st => rw [untypedResetLoop]; simp only [↓reduceDIte]
  | case2 units fi st hz hP => rw [untypedResetLoop]; simp only [hz, ↓reduceDIte, hP, ↓reduceIte]
  | case3 units fi st hz hP ih =>
    rw [untypedResetLoop]
    simp only [hz, ↓reduceDIte, hP, Bool.false_eq_true, ↓reduceIte]
    rw [ih (Nat.le_trans (Nat.le_of_lt (untypedResetOffset_lt ut hz)) hfi), untypedResetChunk_eq,
      setCapFreeIndex_machine, untypedResetClear_memory ut fi st hNoWrap hfi hz a]
    have := untypedResetOffset_add_chunk_le ut hz hfi hDiv
    split
    · omega
    · rfl

end SeLe4n.Kernel
