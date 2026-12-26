-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Concurrency.Locks.RwLock

/-!
# A reader-writer lock release happens before the admission that reads it

The memory model's ordering edge is `synchronizesWith`: a release store and
an acquire load of the same location, the load reading the stored value and
coming later in the trace.  This module gives an `RwLockExecution` the trace
its steps emit on the lock's word (`AtomicLocation.rwLockStateOf base`) and
proves the edge over it (WS-SX SX55.3, D80):

* a core that stops holding in a step has run its release, a release store;
* a core that starts holding in a step has passed its admitting load, an
  acquire load; in a step that does both (a release that promotes waiters)
  the stores come first;
* the word's value is its version: a release in step `k` writes `k + 1`, and
  a load reads the version of the latest release (`versionAt`).

`rwLock_release_happensBefore_next_admission`: if core `c` releases in step
`i` and core `c'` is admitted in step `j ≥ i` with no release in between,
`c`'s store synchronises with `c'`'s load, so `c`'s critical section happens
before `c'`'s.  The premise is what makes `c`'s release the one `c'` reads:
a writer's release and the batch of readers it admits, and the last reader's
release and the writer admitted after it, meet it; a reader that leaves while
other readers still hold does not, and the edge then starts at the last
reader's release.  Earlier readers' releases reach the writer through the
release sequence of the word's read-modify-writes, which `MemoryModel`'s
`happensBefore` does not represent.
-/

namespace SeLe4n.Kernel.Concurrency

open Classical in
/-- Core `c` stops holding the lock in step `k` of `e` (in either mode). -/
noncomputable def RwLockExecution.leavesAt (e : RwLockExecution) (k : Nat) (c : CoreId) : Bool :=
  decide ((e.stateAt k).coreHolds c .read ∧ ¬ (e.stateAt (k + 1)).coreHolds c .read)

open Classical in
/-- Core `c` starts holding the lock in step `k` of `e` (in either mode). -/
noncomputable def RwLockExecution.arrivesAt (e : RwLockExecution) (k : Nat) (c : CoreId) : Bool :=
  decide (¬ (e.stateAt k).coreHolds c .read ∧ (e.stateAt (k + 1)).coreHolds c .read)

/-- The lock word's version after the first `k` steps: `k' + 1` for the latest
step `k' < k` in which some core released, `0` if none did. -/
noncomputable def RwLockExecution.versionAt (e : RwLockExecution) : Nat → Nat
  | 0 => 0
  | k + 1 => if (List.finRange numCores).any (e.leavesAt k) then k + 1 else e.versionAt k

/-- The memory events step `k` of `e` emits on the lock word at `base`: a
release store by each core that stops holding, then an admitting acquire load
by each core that starts holding, in core order. -/
noncomputable def RwLockExecution.stepEvents (e : RwLockExecution) (base k : Nat) :
    List MemoryEvent :=
  ((List.finRange numCores).filter (e.leavesAt k)).map
      (fun c => ⟨c, .rwLockStateOf base, true, .release, k + 1, k⟩) ++
  ((List.finRange numCores).filter (e.arrivesAt k)).map
      (fun c => ⟨c, .rwLockStateOf base, false, .acquire, e.versionAt (k + 1), k⟩)

/-- The memory events of the first `n` steps of `e`, in order. -/
noncomputable def RwLockExecution.eventsUpTo (e : RwLockExecution) (base : Nat) :
    Nat → List MemoryEvent
  | 0 => []
  | n + 1 => e.eventsUpTo base n ++ e.stepEvents base n

/-- The memory trace of the first `n` steps of `e`. -/
noncomputable def RwLockExecution.trace (e : RwLockExecution) (base n : Nat) : MemoryTrace :=
  ⟨e.eventsUpTo base n⟩

/-- Every event of step `k`'s block carries the step's index. -/
theorem RwLockExecution.seqNum_of_mem_stepEvents {e : RwLockExecution} {base k : Nat}
    {x : MemoryEvent} (hx : x ∈ e.stepEvents base k) : x.seqNum = k := by
  simp only [RwLockExecution.stepEvents, List.mem_append, List.mem_map] at hx
  rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

/-- The first `n` steps' events carry indices below `n`. -/
theorem RwLockExecution.seqNum_lt_of_mem_eventsUpTo (e : RwLockExecution) (base : Nat) :
    ∀ {n : Nat} {x : MemoryEvent}, x ∈ e.eventsUpTo base n → x.seqNum < n
  | 0, _, hx => by simp [RwLockExecution.eventsUpTo] at hx
  | n + 1, x, hx => by
    simp only [RwLockExecution.eventsUpTo, List.mem_append] at hx
    rcases hx with hx | hx
    · exact Nat.lt_succ_of_lt (e.seqNum_lt_of_mem_eventsUpTo base hx)
    · rw [RwLockExecution.seqNum_of_mem_stepEvents hx]; exact Nat.lt_succ_self n

/-- A longer prefix of the events extends a shorter one. -/
theorem RwLockExecution.eventsUpTo_prefix (e : RwLockExecution) (base : Nat) {m n : Nat}
    (h : m ≤ n) : ∃ rest, e.eventsUpTo base n = e.eventsUpTo base m ++ rest := by
  induction n with
  | zero => exact ⟨[], by rw [Nat.le_zero.mp h]; simp⟩
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with h | h
    · obtain ⟨rest, hr⟩ := ih (Nat.le_of_lt_succ h)
      exact ⟨rest ++ _, by rw [RwLockExecution.eventsUpTo, hr, List.append_assoc]⟩
    · exact ⟨[], by rw [h]; simp⟩

/-- Of two events of a list split as `L ++ R`, one in `L` and one not, the
first comes first. -/
private theorem idxOf_lt_of_split {L R : List MemoryEvent} {x y : MemoryEvent}
    (hx : x ∈ L) (hy : y ∉ L) : (L ++ R).idxOf x < (L ++ R).idxOf y := by
  rw [List.idxOf_append, List.idxOf_append]
  simp only [hx, hy, ↓reduceIte]
  exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hx) (Nat.le_add_left _ _)

/-- With no release in steps `a ≤ k < b`, the version is the same at both ends. -/
theorem RwLockExecution.versionAt_const (e : RwLockExecution) {a : Nat} :
    ∀ {b : Nat}, a ≤ b → (∀ k c, a ≤ k → k < b → e.leavesAt k c = false) →
      e.versionAt b = e.versionAt a
  | 0, hab, _ => by rw [Nat.le_zero.mp hab]
  | b + 1, hab, hNone => by
    rcases Nat.lt_or_eq_of_le hab with hlt | heq
    · have ih := e.versionAt_const (Nat.le_of_lt_succ hlt)
        (fun k c hk hkb => hNone k c hk (Nat.lt_succ_of_lt hkb))
      have hAny : (List.finRange numCores).any (e.leavesAt b) = false := by
        rw [List.any_eq_false]
        intro c _
        simp [hNone b c (Nat.le_of_lt_succ hlt) (Nat.lt_succ_self b)]
      rw [RwLockExecution.versionAt, hAny, ← ih]
      rfl
    · rw [heq]

/-- **A reader-writer lock release happens before the admission that reads it
(D80).**  In an execution of the lock whose word is at `base`, let core `c`
hold in the state `s` before step `i` and not in the state `s'` after it, and core `c'` start holding in step `j ≥ i`, with no
core releasing in the steps between.  In the trace of any prefix containing
step `j`, `c`'s release store synchronises with `c'`'s admitting load, so `c`'s
critical section happens before `c'`'s.  Stated over the lock's executions and
the events their steps emit (`stepEvents`), not over two arbitrary events at a
location. -/
theorem rwLock_release_happensBefore_next_admission (e : RwLockExecution) (base : Nat)
    {i j n : Nat} {c c' : CoreId} {s s' : RwLockState}
    (hPre : e.stateAt i = s) (hPost : e.stateAt (i + 1) = s')
    (hLeaves : s.coreHolds c .read ∧ ¬ s'.coreHolds c .read)
    (hArrives : ¬ (e.stateAt j).coreHolds c' .read ∧ (e.stateAt (j + 1)).coreHolds c' .read)
    (hij : i ≤ j)
    (hNoRelease : ∀ k d, i < k → k ≤ j →
      ¬ ((e.stateAt k).coreHolds d .read ∧ ¬ (e.stateAt (k + 1)).coreHolds d .read))
    (hn : j < n) :
    ∃ eR eA : MemoryEvent,
      eR.core = c ∧ eR.loc = .rwLockStateOf base ∧ eR.seqNum = i ∧
      eA.core = c' ∧ eA.loc = .rwLockStateOf base ∧ eA.seqNum = j ∧
      synchronizesWith (e.trace base n) eR eA ∧ happensBefore (e.trace base n) eR eA := by
  subst hPre hPost
  let eR : MemoryEvent := ⟨c, .rwLockStateOf base, true, .release, i + 1, i⟩
  let eA : MemoryEvent := ⟨c', .rwLockStateOf base, false, .acquire, e.versionAt (j + 1), j⟩
  have hL : e.leavesAt i c = true := by simp [RwLockExecution.leavesAt, hLeaves]
  have hA : e.arrivesAt j c' = true := by simp [RwLockExecution.arrivesAt, hArrives]
  -- The version `c'` reads is the one `c` wrote.
  have hVer : e.versionAt (j + 1) = i + 1 := by
    have hAt : e.versionAt (i + 1) = i + 1 := by
      have hAny : (List.finRange numCores).any (e.leavesAt i) = true :=
        List.any_eq_true.mpr ⟨c, List.mem_finRange c, hL⟩
      simp only [RwLockExecution.versionAt, hAny, ↓reduceIte]
    rw [← hAt]
    exact e.versionAt_const (by omega) (fun k d hk hkj => by
      simp only [RwLockExecution.leavesAt, decide_eq_false_iff_not]
      exact hNoRelease k d (by omega) (by omega))
  have hRinI : eR ∈ ((List.finRange numCores).filter (e.leavesAt i)).map
      (fun c => (⟨c, .rwLockStateOf base, true, .release, i + 1, i⟩ : MemoryEvent)) :=
    List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨List.mem_finRange c, hL⟩, rfl⟩
  have hAinJ : eA ∈ ((List.finRange numCores).filter (e.arrivesAt j)).map
      (fun c => (⟨c, .rwLockStateOf base, false, .acquire, e.versionAt (j + 1), j⟩ :
        MemoryEvent)) :=
    List.mem_map.mpr ⟨c', List.mem_filter.mpr ⟨List.mem_finRange c', hA⟩, rfl⟩
  obtain ⟨rest, hRest⟩ := e.eventsUpTo_prefix base (show j + 1 ≤ n by omega)
  have hPos : (e.trace base n).eventPos eR < (e.trace base n).eventPos eA ∧
      eR ∈ (e.trace base n).events ∧ eA ∈ (e.trace base n).events := by
    simp only [RwLockExecution.trace, MemoryTrace.eventPos]
    rcases Nat.lt_or_eq_of_le hij with hlt | heq
    · obtain ⟨mid, hMid⟩ := e.eventsUpTo_prefix base (show i + 1 ≤ j + 1 by omega)
      have hR : eR ∈ e.eventsUpTo base (i + 1) := by
        rw [RwLockExecution.eventsUpTo, RwLockExecution.stepEvents]
        exact List.mem_append_right _ (List.mem_append_left _ hRinI)
      have hA' : eA ∉ e.eventsUpTo base (i + 1) := fun h =>
        absurd (e.seqNum_lt_of_mem_eventsUpTo base h) (by simp [eA]; omega)
      have hAJ : eA ∈ e.eventsUpTo base (j + 1) := by
        rw [RwLockExecution.eventsUpTo, RwLockExecution.stepEvents]
        exact List.mem_append_right _ (List.mem_append_right _ hAinJ)
      rw [hRest, hMid, List.append_assoc]
      refine ⟨idxOf_lt_of_split hR hA', List.mem_append_left _ hR, ?_⟩
      rw [← List.append_assoc, ← hMid]; exact List.mem_append_left _ hAJ
    · subst heq
      -- One step does both: its stores, then its loads.
      have hSplit : e.eventsUpTo base n =
          (e.eventsUpTo base i ++ ((List.finRange numCores).filter (e.leavesAt i)).map
            (fun c => (⟨c, .rwLockStateOf base, true, .release, i + 1, i⟩ : MemoryEvent))) ++
          (((List.finRange numCores).filter (e.arrivesAt i)).map
            (fun c => (⟨c, .rwLockStateOf base, false, .acquire, e.versionAt (i + 1), i⟩ :
              MemoryEvent)) ++ rest) := by
        rw [hRest, RwLockExecution.eventsUpTo, RwLockExecution.stepEvents]; simp
      have hA' : eA ∉ e.eventsUpTo base i ++ ((List.finRange numCores).filter (e.leavesAt i)).map
          (fun c => (⟨c, .rwLockStateOf base, true, .release, i + 1, i⟩ : MemoryEvent)) := by
        intro h
        rcases List.mem_append.mp h with h | h
        · exact absurd (e.seqNum_lt_of_mem_eventsUpTo base h) (by simp [eA])
        · obtain ⟨_, _, h⟩ := List.mem_map.mp h
          simp [eA] at h
      rw [hSplit]
      exact ⟨idxOf_lt_of_split (List.mem_append_right _ hRinI) hA',
        List.mem_append_left _ (List.mem_append_right _ hRinI),
        List.mem_append_right _ (List.mem_append_left _ hAinJ)⟩
  have hSync : synchronizesWith (e.trace base n) eR eA :=
    ⟨hPos.2.1, hPos.2.2, rfl, rfl, rfl, rfl, rfl, hVer.symm, hPos.1⟩
  exact ⟨eR, eA, rfl, rfl, rfl, rfl, rfl, rfl, hSync,
    synchronizesWith_implies_happensBefore _ hSync⟩

end SeLe4n.Kernel.Concurrency
