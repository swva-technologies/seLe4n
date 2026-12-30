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

* A chunk is a physical page: one clear writes the bytes below the free index
  from the start of the physical page holding the byte just below it, or from
  the region's start, up to the free index (`untypedResetOffset`,
  `untypedResetLength`), so no clear crosses a page or reaches past the
  region's end, whatever the region's alignment and size
  (`untypedResetOffset_withinPage`).  It is one ledger entry
  (`PhysicalWrite.zeroRange`), and the model performs the same write on its
  memory.  A free index past the region's end is first lowered to the end.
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

/-- **The region's base within its physical page**: the bytes of that page that
lie below the region. -/
@[inline] def untypedResetBaseInPage (ut : UntypedObject) : UInt64 :=
  ut.regionBase.word % 4096

/-- **The page the clear below free index `fi` lies in**, as an offset from the
start of the region's first page: the byte just below `fi`, counted from that
page's start, rounded down to a page. -/
@[inline] def untypedResetPageOffset (ut : UntypedObject) (fi : UInt64) : UInt64 :=
  (fi - 1 + untypedResetBaseInPage ut) / 4096 * 4096

/-- **Where the clear below free index `fi` starts**, as an offset into the
region: the start of the physical page holding the byte just below `fi`, or the
region's start when that page begins below the region.  The chunk is the
physical page, not a page counted from the region's base, so a clear never
crosses a physical page whatever the region's alignment
(`untypedResetOffset_withinPage`): the HAL's zero-range entry refuses one that
does, and halts. -/
@[inline] def untypedResetOffset (ut : UntypedObject) (fi : UInt64) : UInt64 :=
  if untypedResetBaseInPage ut ≤ untypedResetPageOffset ut fi then
    untypedResetPageOffset ut fi - untypedResetBaseInPage ut
  else 0

theorem untypedResetBaseInPage_toNat (ut : UntypedObject) :
    (untypedResetBaseInPage ut).toNat = ut.regionBase.toNat % 4096 := by
  unfold untypedResetBaseInPage; rw [UInt64.toNat_mod]; rfl

/-- The page offset's number, before any wrap is excluded: the byte below `fi`,
counted from the region's first page, reduced to a word, rounded down to a page. -/
theorem untypedResetPageOffset_toNat (ut : UntypedObject) {fi : UInt64} (h : fi ≠ 0) :
    (untypedResetPageOffset ut fi).toNat =
      (fi.toNat - 1 + ut.regionBase.toNat % 4096) % 2 ^ 64 / 4096 * 4096 := by
  have hfi : 0 < fi.toNat := by
    rcases Nat.eq_zero_or_pos fi.toNat with h0 | h0
    · exact absurd (UInt64.toNat_inj.mp (by simpa using h0)) h
    · exact h0
  have hsub : (fi - 1).toNat = fi.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp
  unfold untypedResetPageOffset
  rw [UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_add, hsub, untypedResetBaseInPage_toNat]
  have h4 : (4096 : UInt64).toNat = 4096 := rfl
  rw [h4]
  apply Nat.mod_eq_of_lt
  have := Nat.div_mul_le_self ((fi.toNat - 1 + ut.regionBase.toNat % 4096) % 2 ^ 64) 4096
  have := Nat.mod_lt (fi.toNat - 1 + ut.regionBase.toNat % 4096) (by decide : 0 < 2 ^ 64)
  omega

/-- The offset's number: the page offset less the base's place in its page, when
the page starts inside the region, else `0`. -/
theorem untypedResetOffset_toNat (ut : UntypedObject) (fi : UInt64) :
    (untypedResetOffset ut fi).toNat =
      if ut.regionBase.toNat % 4096 ≤ (untypedResetPageOffset ut fi).toNat then
        (untypedResetPageOffset ut fi).toNat - ut.regionBase.toNat % 4096
      else 0 := by
  unfold untypedResetOffset
  by_cases hle : untypedResetBaseInPage ut ≤ untypedResetPageOffset ut fi
  · have hle' := UInt64.le_iff_toNat_le.mp hle
    rw [untypedResetBaseInPage_toNat] at hle'
    simp only [hle, hle', ↓reduceIte]
    rw [UInt64.toNat_sub_of_le _ _ hle, untypedResetBaseInPage_toNat]
  · have hle' : ¬ ut.regionBase.toNat % 4096 ≤ (untypedResetPageOffset ut fi).toNat := by
      rw [← untypedResetBaseInPage_toNat]; exact fun h' => hle (UInt64.le_iff_toNat_le.mpr h')
    simp only [hle, hle', ↓reduceIte]; rfl

/-- **Each chunk lowers the free index.** -/
theorem untypedResetOffset_lt (ut : UntypedObject) {fi : UInt64} (h : fi ≠ 0) :
    (untypedResetOffset ut fi).toNat < fi.toNat := by
  rw [untypedResetOffset_toNat ut fi, untypedResetPageOffset_toNat ut h]
  have hfi : fi.toNat ≠ 0 := fun h0 => h (UInt64.toNat_inj.mp (by simpa using h0))
  have hF := fi.toNat_lt_size
  have hR := Nat.mod_lt ut.regionBase.toNat (by decide : 0 < 4096)
  simp only [UInt64.size] at hF
  have hdm := Nat.div_mul_le_self ((fi.toNat - 1 + ut.regionBase.toNat % 4096) % 2 ^ 64) 4096
  split
  · rcases Nat.lt_or_ge (fi.toNat - 1 + ut.regionBase.toNat % 4096) (2 ^ 64) with hl | hl
    · rw [Nat.mod_eq_of_lt hl] at hdm ⊢; omega
    · have : (fi.toNat - 1 + ut.regionBase.toNat % 4096) % 2 ^ 64 =
          fi.toNat - 1 + ut.regionBase.toNat % 4096 - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)]
      omega
  · omega

/-- **The bytes one clear writes**: from the clear's start up to `fi`.  The
bytes from `fi` up are already zero (`untypedRegionsCleared`), so clearing
further would write nothing more on a reachable state, and would reach past the
end of a region that ends inside a page. -/
@[inline] def untypedResetLength (ut : UntypedObject) (fi : UInt64) : UInt64 :=
  fi - untypedResetOffset ut fi

/-- The length's number: the free index less the chunk's start. -/
theorem untypedResetLength_toNat (ut : UntypedObject) {fi : UInt64} (h : fi ≠ 0) :
    (untypedResetLength ut fi).toNat = fi.toNat - (untypedResetOffset ut fi).toNat := by
  unfold untypedResetLength
  exact UInt64.toNat_sub_of_le _ _
    (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (untypedResetOffset_lt ut h)))

/-- **A clear stays inside one physical page** (what the HAL's zero-range entry
is held to): for a region that ends inside the address space and a free index
inside it, the first and the last byte a clear writes lie in the same page, so
it writes at most a page. -/
theorem untypedResetOffset_withinPage (ut : UntypedObject) {fi : UInt64} (h : fi ≠ 0)
    (hfi : fi.toNat ≤ ut.regionSize) (hEnd : ut.regionBase.toNat + ut.regionSize ≤ 2 ^ 64) :
    (ut.regionBase.toNat + (untypedResetOffset ut fi).toNat) / 4096 =
      (ut.regionBase.toNat + fi.toNat - 1) / 4096 := by
  rw [untypedResetOffset_toNat ut fi, untypedResetPageOffset_toNat ut h]
  have hfi0 : fi.toNat ≠ 0 := fun h0 => h (UInt64.toNat_inj.mp (by simpa using h0))
  have hmb := Nat.mod_add_div ut.regionBase.toNat 4096
  have hR := Nat.mod_lt ut.regionBase.toNat (by decide : 0 < 4096)
  have hl : fi.toNat - 1 + ut.regionBase.toNat % 4096 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hl]
  have hq := Nat.mod_add_div (fi.toNat - 1 + ut.regionBase.toNat % 4096) 4096
  have hq' := Nat.mod_lt (fi.toNat - 1 + ut.regionBase.toNat % 4096) (by decide : 0 < 4096)
  split <;> omega

/-- **A clear writes at most a page.** -/
theorem untypedResetLength_le (ut : UntypedObject) {fi : UInt64} (h : fi ≠ 0)
    (hfi : fi.toNat ≤ ut.regionSize) (hEnd : ut.regionBase.toNat + ut.regionSize ≤ 2 ^ 64) :
    (untypedResetLength ut fi).toNat ≤ 4096 := by
  have hW := untypedResetOffset_withinPage ut h hfi hEnd
  have hO := untypedResetOffset_lt ut h
  rw [untypedResetLength_toNat ut h]
  omega

/-- **One chunk of a reset**: the chunk below free index `fi` cleared (the
model's memory and one ledger entry) and the capability in `src` given the
chunk's start as its free index. -/
@[inline] def untypedResetChunk (src : CSpaceAddr) (ut : UntypedObject) (fi : UInt64)
    (st : SystemState) : SystemState :=
  let n := untypedResetLength ut fi
  let off := untypedResetOffset ut fi
  let base := SeLe4n.PAddr.ofWord (ut.regionBase.word + off)
  setCapFreeIndexWord
    ({ st with machine := SeLe4n.zeroMemoryRange st.machine base n.toNat }.recordPhysicalWrite
      (.zeroRange base n)) src off

/-- **The reset loop**: from free index `fi`, having cleared `units` chunks in
this call, clear chunk after chunk until the free index is `0` or the call
reaches a preemption point (`deletePreemptAfter`).  Whether it finished is
read afterwards from the capability's free index. -/
noncomputable def untypedResetLoop (src : CSpaceAddr) (ut : UntypedObject) (units fi : UInt64)
    (st : SystemState) : SystemState :=
  if h : fi = 0 then st
  else if deletePreemptAfter units st then st
  else
    untypedResetLoop src ut (units + 1) (untypedResetOffset ut fi)
      (untypedResetChunk src ut fi st)
  termination_by fi.toNat
  decreasing_by exact untypedResetOffset_lt ut h

/-- One chunk as compiled: the slot as its two words, and out of line, so the
state it writes is its own and is updated in place. -/
def untypedResetChunkW (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (ut : UntypedObject)
    (fi : UInt64) (st : SystemState) : SystemState :=
  untypedResetChunk ⟨cnode, slot⟩ ut fi st

/-- The reset loop as compiled: the slot passed as its two words, so no
address is built for a call, and each chunk out of line
(`untypedResetChunkW`). -/
def untypedResetLoopW (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (ut : UntypedObject)
    (units fi : UInt64) (st : SystemState) : SystemState :=
  if h : fi = 0 then st
  else if deletePreemptAfter units st then st
  else
    untypedResetLoopW cnode slot ut (units + 1) (untypedResetOffset ut fi)
      (untypedResetChunkW cnode slot ut fi st)
  termination_by fi.toNat
  decreasing_by exact untypedResetOffset_lt ut h

theorem untypedResetLoopW_eq (src : CSpaceAddr) (ut : UntypedObject) (units fi : UInt64)
    (st : SystemState) :
    untypedResetLoopW src.cnode src.slot ut units fi st = untypedResetLoop src ut units fi st := by
  induction units, fi, st using untypedResetLoop.induct src ut with
  | case1 => rw [untypedResetLoopW, untypedResetLoop]; simp
  | case2 units fi st h hP => rw [untypedResetLoopW, untypedResetLoop]; simp [h, hP]
  | case3 units fi st h hP ih =>
    rw [untypedResetLoopW, untypedResetLoop]
    simp only [h, ↓reduceDIte, hP, Bool.false_eq_true, ↓reduceIte]
    exact ih

/-- The loop's call as compiled: the address's two words handed to
`untypedResetLoopW`. -/
@[inline] def untypedResetLoopCode (src : CSpaceAddr) (ut : UntypedObject) (units fi : UInt64)
    (st : SystemState) : SystemState :=
  untypedResetLoopW src.cnode src.slot ut units fi st

@[csimp] theorem untypedResetLoop_eq_code : @untypedResetLoop = @untypedResetLoopCode := by
  funext src ut units fi st
  exact (untypedResetLoopW_eq src ut units fi st).symm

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
  { st with machine := SeLe4n.zeroMemoryRange st.machine base (untypedResetLength ut fi).toNat
    }.recordPhysicalWrite (.zeroRange base (untypedResetLength ut fi))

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
      (∀ s, s ≠ src.slot → cn'.lookup s = cn.lookup s) ∧
      (untypedResetLoop src ut units fi st).objects.invExt := by
  induction units, fi, st using untypedResetLoop.induct src ut generalizing cn with
  | case1 units st =>
    rw [untypedResetLoop, untypedResetLoopIndex]; simp only [↓reduceDIte]
    exact ⟨cn, hO, hL, fun _ _ => rfl, hInv⟩
  | case2 units fi st hz hP =>
    rw [untypedResetLoop, untypedResetLoopIndex]
    simp only [hz, ↓reduceDIte, hP, ↓reduceIte]
    exact ⟨cn, hO, hL, fun _ _ => rfl, hInv⟩
  | case3 units fi st hz hP ih =>
    rw [untypedResetLoop, untypedResetLoopIndex]
    simp only [hz, ↓reduceDIte, hP, Bool.false_eq_true, ↓reduceIte]
    have hInv1 : (untypedResetClear ut fi st).objects.invExt := hInv
    have hInv' : (untypedResetChunk src ut fi st).objects.invExt := by
      rw [untypedResetChunk_eq]; exact setCapFreeIndex_preserves_objects_invExt hInv1
    have hO' : (untypedResetChunk src ut fi st).objects[src.cnode]? =
        some (.cnode (cn.setFreeIndex src.slot (untypedResetOffset ut fi).toNat)) := by
      rw [untypedResetChunk_eq]; exact setCapFreeIndex_objects_self hInv1 hO
    obtain ⟨cn', h1, h2, h3, h4⟩ := ih _ hInv' hO' (by
      rw [CNode.setFreeIndex_of_lookup hL, CNode.lookup_insert_eq _ _ _ (CNode.slotsUnique_holds _)
        (CNode.slotAddressable_of_lookup _ _ _ hL)]
      simp [Capability.withFreeIndex, Capability.withFreeIndexWord])
    refine ⟨cn', h1, h2, fun s hs => ?_, h4⟩
    rw [h3 s hs, CNode.lookup_setFreeIndex_ne _ _ (Ne.symm hs)]

/-- **The bytes of `ut`'s region from offset `k` up are zero** in memory `m`. -/
def untypedRegionZeroFrom (m : SeLe4n.GhostMemory) (ut : UntypedObject) (k : Nat) : Prop :=
  ∀ a : SeLe4n.PAddr, ut.regionBase.toNat + k ≤ a.toNat →
    a.toNat < ut.regionBase.toNat + ut.regionSize → m a = 0

/-- The memory a chunk leaves: the chunk's bytes zero, the rest as they were. -/
theorem untypedResetClear_memory (ut : UntypedObject) (fi : UInt64) (st : SystemState)
    (hNoWrap : ut.regionBase.toNat + ut.regionSize ≤ 2 ^ 64) (hfi : fi.toNat ≤ ut.regionSize)
    (hz : fi ≠ 0) (a : SeLe4n.PAddr) :
    (untypedResetClear ut fi st).machine.memory a =
      if ut.regionBase.toNat + (untypedResetOffset ut fi).toNat ≤ a.toNat ∧
          a.toNat < ut.regionBase.toNat + fi.toNat
      then 0 else st.machine.memory a := by
  have hOff := untypedResetOffset_lt ut hz
  have hLen := untypedResetLength_toNat ut hz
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
  simp only [SeLe4n.PAddr.toNat, SeLe4n.PAddr.val_ofWord, hBase, hLen]
  have e : ut.regionBase.val + (untypedResetOffset ut fi).toNat +
      (fi.toNat - (untypedResetOffset ut fi).toNat) = ut.regionBase.val + fi.toNat := by
    omega
  rw [e]
  rfl

/-- **One chunk keeps the region's zero tail and lowers it to the chunk.** -/
theorem untypedResetChunk_zeroFrom (src : CSpaceAddr) (ut : UntypedObject) (fi : UInt64)
    (st : SystemState) (hNoWrap : ut.regionBase.toNat + ut.regionSize ≤ 2 ^ 64)
    (hfi : fi.toNat ≤ ut.regionSize) (hz : fi ≠ 0)
    (h : untypedRegionZeroFrom st.machine.memory ut fi.toNat) :
    untypedRegionZeroFrom (untypedResetChunk src ut fi st).machine.memory ut
      (untypedResetOffset ut fi).toNat := by
  intro a hLo hHi
  rw [untypedResetChunk_eq, setCapFreeIndex_machine,
    untypedResetClear_memory ut fi st hNoWrap hfi hz a]
  split
  · rfl
  · next hOut => exact h a (by omega) hHi

/-- **The reset loop leaves the region zero from the free index it stops at**,
given the region zero from the free index it starts at. -/
theorem untypedResetLoop_zeroFrom (src : CSpaceAddr) (ut : UntypedObject) (units fi : UInt64)
    (st : SystemState) (hNoWrap : ut.regionBase.toNat + ut.regionSize ≤ 2 ^ 64)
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
    exact ih (Nat.le_trans (Nat.le_of_lt (untypedResetOffset_lt ut hz)) hfi)
      (untypedResetChunk_zeroFrom src ut fi st hNoWrap hfi hz h)

/-- **The reset loop writes no byte outside the region.** -/
theorem untypedResetLoop_memory_outside (src : CSpaceAddr) (ut : UntypedObject) (units fi : UInt64)
    (st : SystemState) (hNoWrap : ut.regionBase.toNat + ut.regionSize ≤ 2 ^ 64)
    (hfi : fi.toNat ≤ ut.regionSize) (a : SeLe4n.PAddr)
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
    split
    · omega
    · rfl

/-- **The reset loop writes no object but the capability's CNode.** -/
theorem untypedResetLoop_objects_ne (src : CSpaceAddr) (ut : UntypedObject) (units fi : UInt64)
    (st : SystemState) (hInv : st.objects.invExt) {oid : SeLe4n.ObjId} (hNe : oid ≠ src.cnode) :
    (untypedResetLoop src ut units fi st).objects[oid]? = st.objects[oid]? ∧
      (untypedResetLoop src ut units fi st).objects.invExt := by
  induction units, fi, st using untypedResetLoop.induct src ut with
  | case1 units st => rw [untypedResetLoop]; simp only [↓reduceDIte]; exact ⟨trivial, hInv⟩
  | case2 units fi st hz hP =>
    rw [untypedResetLoop]; simp only [hz, ↓reduceDIte, hP, ↓reduceIte]; exact ⟨trivial, hInv⟩
  | case3 units fi st hz hP ih =>
    rw [untypedResetLoop]
    simp only [hz, ↓reduceDIte, hP, Bool.false_eq_true, ↓reduceIte]
    have hInv1 : (untypedResetClear ut fi st).objects.invExt := hInv
    have hInv' : (untypedResetChunk src ut fi st).objects.invExt := by
      rw [untypedResetChunk_eq]; exact setCapFreeIndex_preserves_objects_invExt hInv1
    obtain ⟨h1, h2⟩ := ih hInv'
    refine ⟨?_, h2⟩
    rw [h1, untypedResetChunk_eq, setCapFreeIndex_objects_ne hInv1 hNe]; rfl

/-- **Every byte the reset loop leaves is zero or as it was**: it only clears. -/
theorem untypedResetLoop_memory_zero_or_kept (src : CSpaceAddr) (ut : UntypedObject)
    (units fi : UInt64) (st : SystemState) (a : SeLe4n.PAddr) :
    (untypedResetLoop src ut units fi st).machine.memory a = 0 ∨
      (untypedResetLoop src ut units fi st).machine.memory a = st.machine.memory a := by
  induction units, fi, st using untypedResetLoop.induct src ut with
  | case1 units st => rw [untypedResetLoop]; simp only [↓reduceDIte, or_true]
  | case2 units fi st hz hP =>
    rw [untypedResetLoop]; simp only [hz, ↓reduceDIte, hP, ↓reduceIte, or_true]
  | case3 units fi st hz hP ih =>
    rw [untypedResetLoop]
    simp only [hz, ↓reduceDIte, hP, Bool.false_eq_true, ↓reduceIte]
    have hC : (untypedResetChunk src ut fi st).machine.memory a = 0 ∨
        (untypedResetChunk src ut fi st).machine.memory a = st.machine.memory a := by
      rw [untypedResetChunk_eq, setCapFreeIndex_machine]
      unfold untypedResetClear
      simp only [SystemState.recordPhysicalWrite, SeLe4n.zeroMemoryRange]
      show (st.machine.memory.zeroRange _ _).read a = 0 ∨ (st.machine.memory.zeroRange _ _).read a = _
      rw [SeLe4n.GhostMemory.read_zeroRange]
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases ih with h | h
    · exact Or.inl h
    · rw [h]; exact hC

/-- A region's zero tail survives any change that only clears bytes. -/
theorem untypedRegionZeroFrom_of_clears {m m' : SeLe4n.GhostMemory} {ut : UntypedObject} {k : Nat}
    (hm : ∀ a, m' a = 0 ∨ m' a = m a) (h : untypedRegionZeroFrom m ut k) :
    untypedRegionZeroFrom m' ut k := by
  intro a h1 h2
  rcases hm a with h0 | hk
  · exact h0
  · rw [hk]; exact h a h1 h2

/-- **Every RAM untyped's region is zero from each capability's free index
up** (WS-UC UC8): the bytes a carve hands out next were cleared at the
untyped's reset or never written since.  Stated over the slots that hold
capabilities, as `untypedFreeIndexInvariant`; a device untyped's region is
never cleared, as in seL4. -/
def untypedRegionsCleared (st : SystemState) : Prop :=
  ∀ (r : SlotRef) (cap : Capability) (oid : SeLe4n.ObjId) (ut : UntypedObject),
    st.slotCapAt r = some cap → cap.target = .object oid →
    st.objects[oid]? = some (KernelObject.untyped ut) → ut.isDevice = false →
    untypedRegionZeroFrom st.machine.memory ut cap.freeIndex

/-- **The reset loop keeps every RAM untyped's region cleared from each
capability's free index**: it only clears bytes, and it lowers the free index
of the capability it resets only past bytes it cleared. -/
theorem untypedResetLoop_preserves_untypedRegionsCleared (src : CSpaceAddr)
    (ut : UntypedObject) (utId : SeLe4n.ObjId) (cap : Capability) (cn : CNode)
    (units : UInt64) (st : SystemState) (hInv : st.objects.invExt)
    (hO : st.objects[src.cnode]? = some (.cnode cn)) (hL : cn.lookup src.slot = some cap)
    (hT : cap.target = .object utId) (hU : st.objects[utId]? = some (.untyped ut))
    (hNoWrap : ut.regionBase.toNat + ut.regionSize ≤ 2 ^ 64)
    (hfi : cap.freeIndex ≤ ut.regionSize)
    (hC : untypedRegionsCleared st) :
    untypedRegionsCleared (untypedResetLoop src ut units cap.freeIndexWord st) := by
  have hCap : cap.withFreeIndexWord cap.freeIndexWord = cap := rfl
  obtain ⟨cn', hO', hL', hOther, hInv'⟩ :=
    untypedResetLoop_capAt src ut cap units cap.freeIndexWord st cn hInv hO (by rw [hCap]; exact hL)
  have hMem := untypedResetLoop_memory_zero_or_kept src ut units cap.freeIndexWord st
  intro r c oid u hR hTc hUo hD
  -- The untyped's own object is no CNode, so it is not the capability's CNode.
  have hNeO : oid ≠ src.cnode := by
    intro h; rw [h, hO'] at hUo; cases hUo
  have hUpre : st.objects[oid]? = some (.untyped u) := by
    rw [← (untypedResetLoop_objects_ne src ut units cap.freeIndexWord st hInv hNeO).1]; exact hUo
  by_cases hA : r.cnode = src.cnode
  · rw [SystemState.slotCapAt_of_object (hA ▸ hO')] at hR
    simp only [KernelObject.slotCap] at hR
    by_cases hS : r.slot = src.slot
    · rw [hS, hL'] at hR
      cases hR
      have hTo : oid = utId := by
        rw [Capability.withFreeIndexWord_target, hT] at hTc; cases hTc; rfl
      subst hTo
      rw [hU] at hUpre; cases hUpre
      rw [Capability.withFreeIndexWord_freeIndex]
      have hSlot : st.slotCapAt src = some cap := by
        rw [SystemState.slotCapAt_of_object hO]; exact hL
      exact untypedResetLoop_zeroFrom src ut units cap.freeIndexWord st hNoWrap hfi
        (hC src cap oid ut hSlot hT hU hD)
    · rw [hOther _ hS] at hR
      have hPre : st.slotCapAt r = some c := by
        rw [SystemState.slotCapAt_of_object (hA ▸ hO)]; exact hR
      exact untypedRegionZeroFrom_of_clears hMem (hC r c oid u hPre hTc hUpre hD)
  · have hPre : st.slotCapAt r = some c := by
      unfold SystemState.slotCapAt SystemState.getObject? at hR ⊢
      rwa [(untypedResetLoop_objects_ne src ut units cap.freeIndexWord st hInv hA).1] at hR
    exact untypedRegionZeroFrom_of_clears hMem (hC r c oid u hPre hTc hUpre hD)

/-- **Every untyped's region ends inside the address space**: its base plus its
size is at most `2^64`, so a clear of the region never wraps to low addresses.
The reset's memory facts rest on it for the untyped they clear. -/
def untypedRegionsFit (st : SystemState) : Prop :=
  ∀ (oid : SeLe4n.ObjId) (ut : UntypedObject), st.objects[oid]? = some (KernelObject.untyped ut) →
    ut.regionBase.toNat + ut.regionSize ≤ 2 ^ 64

/-- **A free-index write keeps the regions cleared when the region is zero from
the index it writes**: the write changes no byte and no other capability.  A
device untyped's capability qualifies whatever it writes, and so does an index
at or past the region's end, where nothing is left to be zero. -/
theorem setCapFreeIndexWord_preserves_untypedRegionsCleared {st : SystemState}
    {src : CSpaceAddr} {cn : CNode} {cap : Capability} {utId : SeLe4n.ObjId}
    {ut : UntypedObject} (w : UInt64) (hInv : st.objects.invExt)
    (hO : st.objects[src.cnode]? = some (.cnode cn)) (hL : cn.lookup src.slot = some cap)
    (hT : cap.target = .object utId) (hU : st.objects[utId]? = some (.untyped ut))
    (hZ : ut.isDevice = false → untypedRegionZeroFrom st.machine.memory ut w.toNat)
    (hC : untypedRegionsCleared st) :
    untypedRegionsCleared (setCapFreeIndexWord st src w) := by
  rw [setCapFreeIndexWord_eq]
  have hO' := setCapFreeIndex_objects_self (idx := w.toNat) hInv hO
  intro r c oid u hR hTc hUo hD
  rw [setCapFreeIndex_machine]
  have hNeO : oid ≠ src.cnode := by
    intro h; rw [h, hO'] at hUo; cases hUo
  have hUpre : st.objects[oid]? = some (.untyped u) := by
    rw [← setCapFreeIndex_objects_ne (idx := w.toNat) hInv hNeO]; exact hUo
  by_cases hA : r.cnode = src.cnode
  · rw [SystemState.slotCapAt_of_object (hA ▸ hO')] at hR
    simp only [KernelObject.slotCap] at hR
    by_cases hS : r.slot = src.slot
    · rw [hS, CNode.lookup_setFreeIndex_self, hL] at hR
      simp only [Option.map_some, Option.some.injEq] at hR
      subst hR
      rw [Capability.withFreeIndex_target, hT] at hTc
      cases hTc
      rw [hU] at hUpre; cases hUpre
      rw [Capability.withFreeIndex_toNat, Capability.withFreeIndexWord_freeIndex]
      exact hZ hD
    · rw [CNode.lookup_setFreeIndex_ne _ _ (Ne.symm hS)] at hR
      have hPre : st.slotCapAt r = some c := by
        rw [SystemState.slotCapAt_of_object (hA ▸ hO)]; exact hR
      exact hC r c oid u hPre hTc hUpre hD
  · have hPre : st.slotCapAt r = some c := by
      unfold SystemState.slotCapAt SystemState.getObject? at hR ⊢
      rwa [setCapFreeIndex_objects_ne hInv hA] at hR
    exact hC r c oid u hPre hTc hUpre hD

/-- **The reset a retype through `src` runs first** (WS-UC UC8, seL4's
`invokeUntyped_Retype` calling `resetUntypedCap`): when the capability in `src`
names an untyped and has no derivation child (`hasCdtChildren`, so the carve
starts from 0, `retypeFreeIndex`), the untyped's region below the capability's
free index is cleared, chunk by chunk, until the free index is `0` or the call
reaches a preemption point (`untypedResetLoop`).  A device untyped is not
cleared: its free index is set to `0` at once, as seL4 does.  A free index past
the region's end is first lowered to the end, so the reset never clears past
it.  A capability with
a child, or a free index already `0`, is left as it is.  The progress lives in
the capability's free index (`untypedResetPending`). -/
@[inline] def untypedRetypeReset (src : CSpaceAddr) (st : SystemState) : SystemState :=
  match SystemState.lookupSlotCap st src with
  | some cap =>
    match cap.target with
    | .object untypedId =>
      match st.getUntyped? untypedId with
      | some ut =>
        if hasCdtChildren st src then st
        else if cap.freeIndexWord = 0 then st
        else if ut.isDevice then setCapFreeIndexWord st src 0
        else if cap.freeIndexWord ≤ ut.regionSizeWord then
          untypedResetLoop src ut 0 cap.freeIndexWord st
        else untypedResetLoop src ut 0 ut.regionSizeWord (setCapFreeIndexWord st src ut.regionSizeWord)
      | none => st
    | _ => st
  | none => st

/-- **Whether a retype through `src` still owes its reset**: the capability has
no derivation child and a free index other than `0`.  Read after
`untypedRetypeReset`, it is the preemption point's answer: the reset stopped
before the region was clear, and the retype restarts. -/
@[inline] def untypedResetPending (src : CSpaceAddr) (st : SystemState) : Bool :=
  match SystemState.lookupSlotCap st src with
  | some cap => !hasCdtChildren st src && cap.freeIndexWord != 0
  | none => false

/-- WS-UC UC9: **whether a retype through `src` clears bytes before it
carves**: the capability names a non-device untyped, has no derivation child
and a free index other than `0`, so `untypedRetypeReset` writes zeroes into the
region.  Read from the state the call was handed. -/
@[inline] def untypedResetClearsRegion (src : CSpaceAddr) (st : SystemState) : Bool :=
  match SystemState.lookupSlotCap st src with
  | some cap =>
    match cap.target with
    | .object untypedId =>
      match st.getUntyped? untypedId with
      | some ut => !hasCdtChildren st src && cap.freeIndexWord != 0 && !ut.isDevice
      | none => false
    | _ => false
  | none => false

/-- **The retype's reset, run**: the reset, then `done` from the state it
leaves if the region is clear, or `stopped` from it if the reset stopped at a
preemption point.  The preemption exit is the stopped continuation, as the
delete loop's is (`deleteLoopK`).  WS-UC UC9: a carve built in its range
(`intoRange`) never follows a reset that cleared bytes in the same call, because
the reset's zeroes reach memory at the entry's commit, after the build; such a
call stops after its reset, cleared or not, and the restarted call, which owes
no reset (`untypedResetClearsRegion_of_not_pending`), carves. -/
@[inline] def untypedRetypeResetK {α : Type} (done stopped : SystemState → α) (src : CSpaceAddr)
    (intoRange : Bool) (st : SystemState) : α :=
  if intoRange && untypedResetClearsRegion src st then stopped (untypedRetypeReset src st)
  else
    let st1 := untypedRetypeReset src st
    if untypedResetPending src st1 then stopped st1 else done st1

/-- **A retype whose reset is done owes no reset**: with nothing pending, the
reset is the identity. -/
theorem untypedRetypeReset_of_not_pending {src : CSpaceAddr} {st : SystemState}
    (h : untypedResetPending src st = false) : untypedRetypeReset src st = st := by
  unfold untypedResetPending at h
  unfold untypedRetypeReset
  split
  · rename_i cap hL
    rw [hL] at h
    simp only [Bool.and_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq] at h
    split
    · split
      · rcases h with hC | hZ
        · simp [hC]
        · simp [hZ]
      · rfl
    · rfl
  · rfl

/-- **A retype whose reset is done clears no bytes**: so the restarted call of
a carve built in its range (`untypedRetypeResetK`) goes on to carve. -/
theorem untypedResetClearsRegion_of_not_pending {src : CSpaceAddr} {st : SystemState}
    (h : untypedResetPending src st = false) : untypedResetClearsRegion src st = false := by
  unfold untypedResetPending at h
  unfold untypedResetClearsRegion
  split
  · rename_i cap hL
    rw [hL] at h
    simp only [Bool.and_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq] at h
    split
    · split
      · rcases h with h | h <;> simp [h]
      · rfl
    · rfl
  · rfl

end SeLe4n.Kernel
