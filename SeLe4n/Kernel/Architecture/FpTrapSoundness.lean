/-
Copyright (c) 2026 seLe4n contributors. All rights reserved.
Released under GPL-3.0-or-later license as described in the file LICENSE.
-/
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.CurrentNotResidentElsewhere

/-!
# The FP/SIMD trap fires only on a core that owns nobody's registers

The FP/SIMD access entry (`fpAccessOnCore`) captures nothing.  It loads the
faulting thread's saved context only when the core owns nobody's FP/SIMD
registers, and an owner present makes it retry with the state unchanged
(`fpAccessOnCore_retry_of_owner`).  That is sound only if no thread's live
values can sit in the registers while the trap is armed, since a load would
overwrite them, and a thread in another domain would then run on the values the
first thread left there.  This file proves that the case does not arise.

**The exit invariant** (`FpExitSound`).  Every entry ends the same way: it
computes the restore kind from its committed state
(`restoreCommitKindOnCore`), releases a switched-out owner
(`fpReleaseOnCore`, which saves the live values into the owner's TCB), and only
then returns to EL0, arming the trap unless the kind is `2`, the kind for
resuming the core's own FP owner.  `fpExitSound_release` proves that whatever
the kind, the state after the release has a core with the trap armed owning
nobody's registers, and a core with the trap lifted owning nobody's or those of
the thread it resumes (`fpReleaseOnCore_lifted_owner`: the owner itself, when
nothing ran between the commit and the release).  The idle exit (`1`), the absent-thread exit (`3`), the preempted exit
and the refused exit all go through this one tail, so the theorem covers each
of them; boot owns nobody's registers on any core
(`Platform.Boot.bootFromPlatformCheckedStartedFor_fpExitSound`).

**At a core's own exit the trap is lifted exactly for the owner**
(`fpReleaseOnCore_owner_iff_lifted`): the kind is `2` if and only if the thread the
core resumes owns its registers after the release, so "owner nobody, trap
lifted" is never what an own exit leaves.  It arises only when another core's
final delete clears the owner of a thread this core still runs; no other core
can make another thread current here meanwhile, and the next exit, finding the
owner nobody, arms the trap
(`restoreCommitKindOnCore_ne_lifted_of_ownerFree`).

**Between the exit and the next trap** only other cores run the kernel.  None
of them makes a thread this core's owner: an entry step keeps every other
core's owner or clears it (`stepCovers.fpOwnerKept`), and the access entry and
the release write only the executing core's
(`fpOwnerKeptOffCore_fpAccessOnCore`, `fpOwnerKeptOffCore_fpReleaseOnCore`).
So the owner is still nobody when the trap fires
(`fpOwner_none_of_trapArmed`), and the load that follows overwrites no
thread's values (`fpAccessOnCore_load_ownerFree`).
-/

namespace SeLe4n.Kernel.Architecture
open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

/-- **What an exit leaves on core `c` for the restore kind `kind`**: with the
trap armed (`0`), the core owns nobody's FP/SIMD registers; with the trap
lifted (`2`), it owns nobody's or those of the thread it runs.  "Nobody's" with
the trap lifted is the state another core's final delete leaves when it clears
the owner of a thread this core is about to leave (`releaseThreadOnCores`):
the registers then hold values no thread will read back, and nothing loads
over them until the trap is armed again. -/
def FpExitSound (st : SystemState) (c : CoreId) (kind : UInt32) : Prop :=
  (kind = 0 → fpOwnerOf st c = none) ∧
  (kind = 2 → fpOwnerOf st c = none ∨
    ∃ t, st.scheduler.currentOnCore c = some t ∧ fpOwnerOf st c = some t)

/-- **The lifted kind is the owner resumed.**  `restoreCommitKindOnCore`
answers `2` only for a non-idle current thread with a TCB that owns the core's
registers. -/
theorem restoreCommitKindOnCore_lifted {st : SystemState} {c : CoreId}
    (h : restoreCommitKindOnCore st c = 2) :
    ∃ t, st.scheduler.currentOnCore c = some t ∧ fpOwnerOf st c = some t := by
  unfold restoreCommitKindOnCore at h
  split at h
  · rename_i tid hCur
    split at h
    · cases h
    · split at h
      · split at h
        · rename_i hLive
          refine ⟨tid, hCur, ?_⟩
          unfold fpLiveFor at hLive
          simpa using hLive
        · cases h
      · cases h
  · cases h

/-- **The armed kind with an owner present names a thread that does not own
the core.**  `restoreCommitKindOnCore` answers `0` only for a non-idle current
thread whose registers the core does not hold. -/
theorem restoreCommitKindOnCore_armed {st : SystemState} {c : CoreId}
    (h : restoreCommitKindOnCore st c = 0) :
    ∃ t, st.scheduler.currentOnCore c = some t ∧ fpOwnerOf st c ≠ some t := by
  unfold restoreCommitKindOnCore at h
  split at h
  · rename_i tid hCur
    split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · rename_i hLive
          refine ⟨tid, hCur, fun hO => hLive ?_⟩
          unfold fpLiveFor; simp [hO]
      · cases h
  · cases h

/-- A core that owns nobody's registers is sound for every kind. -/
theorem fpExitSound_of_ownerFree {st : SystemState} {c : CoreId}
    (h : fpOwnerOf st c = none) (kind : UInt32) : FpExitSound st c kind :=
  ⟨fun _ => h, fun _ => Or.inl h⟩

/-- **Every entry's exit is sound.**  The release runs on the committed state
`X`; the restore kind was computed from the state `post` the entry's step
returned.  Between the two, nothing makes a thread `c`'s current thread or its
FP/SIMD owner: the ledger clears write neither, and a step another core takes
meanwhile keeps or clears both (`stepCovers.currentKept`,
`stepCovers.fpOwnerKept`).  Whatever kind `post` gave, the released state
leaves the trap armed only on a core that owns nobody's registers, and lifted
only on a core that owns nobody's or its current thread's. -/
theorem fpExitSound_release (post X : SystemState) (c : CoreId) (live : FpContext)
    (hCur : ∀ t, X.scheduler.currentOnCore c = some t → post.scheduler.currentOnCore c = some t)
    (hOwn : ∀ t, fpOwnerOf X c = some t → fpOwnerOf post c = some t) :
    FpExitSound (fpReleaseOnCore X c live) c (restoreCommitKindOnCore post c) := by
  have hSched := fpReleaseOnCore_scheduler X c live
  -- An owner the release keeps is the core's current thread, and owned it before.
  have hKept : ∀ o, fpOwnerOf (fpReleaseOnCore X c live) c = some o →
      X.scheduler.currentOnCore c = some o ∧ fpOwnerOf X c = some o := fun o hO => by
    rcases fpReleaseOnCore_owner X c live with hNone | ⟨o', hO', hC⟩
    · rw [hNone] at hO; cases hO
    · rw [hO] at hO'
      cases hO'
      refine ⟨hC, ?_⟩
      unfold fpReleaseOnCore at hO
      split at hO
      · simp [fpOwnerOf, setFpOwner] at hO
      · exact hO
  refine ⟨fun hK => ?_, fun _ => ?_⟩
  · obtain ⟨t, hT, hNo⟩ := restoreCommitKindOnCore_armed hK
    cases hR : fpOwnerOf (fpReleaseOnCore X c live) c with
    | none => rfl
    | some o =>
      obtain ⟨hC, hOX⟩ := hKept o hR
      have hCp := hCur o hC
      rw [hT] at hCp
      cases hCp
      exact absurd (hOwn t hOX) hNo
  · cases hR : fpOwnerOf (fpReleaseOnCore X c live) c with
    | none => exact Or.inl rfl
    | some o => exact Or.inr ⟨o, hSched ▸ (hKept o hR).1, rfl⟩

/-- **...and on the very state the kind was computed from, the lifted trap
resumes the owner itself**: with nothing between the commit and the release,
the kind `2` names the core's current thread as its owner. -/
theorem fpReleaseOnCore_lifted_owner (post : SystemState) (c : CoreId) (live : FpContext)
    (hK : restoreCommitKindOnCore post c = 2) :
    ∃ t, (fpReleaseOnCore post c live).scheduler.currentOnCore c = some t ∧
      fpOwnerOf (fpReleaseOnCore post c live) c = some t := by
  obtain ⟨t, hT, hO⟩ := restoreCommitKindOnCore_lifted hK
  rw [fpReleaseOnCore_of_running post c live t hO hT]
  exact ⟨t, hT, hO⟩

/-- The per-core entries' tail: the release runs on the committed state, which
is `post` with the two hardware ledgers cleared. -/
theorem fpExitSound_commitTail (post : SystemState) (c : CoreId) (live : FpContext) :
    FpExitSound (fpReleaseOnCore (clearIcacheMaintenance (clearPhysicalWrites post)) c live) c
      (restoreCommitKindOnCore post c) :=
  fpExitSound_release post _ c live (fun _ h => h) (fun _ h => h)

/-! ### No other core makes a thread this core's owner -/

/-- **The access entry writes only the executing core's owner.** -/
theorem fpOwnerKeptOffCore_fpAccessOnCore (st : SystemState) (e : CoreId) :
    fpOwnerKeptOffCore e st (fpAccessOnCore st e).2 := by
  unfold fpAccessOnCore
  split
  · exact fpOwnerKeptOffCore_refl e st
  · split
    · exact fpOwnerKeptOffCore_refl e st
    · split
      · exact fpOwnerKeptOffCore_refl e st
      · split
        · exact fpOwnerKeptOffCore_refl e st
        · exact fpOwnerKeptOffCore_of_setFpOwnerOnCore rfl

/-- **The release clears only the executing core's owner.** -/
theorem fpOwnerKeptOffCore_fpReleaseOnCore (st : SystemState) (e : CoreId) (live : FpContext) :
    fpOwnerKeptOffCore e st (fpReleaseOnCore st e live) := by
  unfold fpReleaseOnCore
  split
  · exact fpOwnerKeptOffCore_of_setFpOwnerOnCore (t? := none) (by
      simp [setFpOwner, writeFpContextToTcb_machine])
  · exact fpOwnerKeptOffCore_refl e st

/-! ### The trap fires on a core that owns nobody's registers -/

/-- **The owner is nobody when the trap fires.**  An exit armed the trap on
core `c` (`FpExitSound S c 0`), and every step since, all of them on other
cores, kept or cleared `c`'s owner.  So when user code on `c` next touches its
FP/SIMD registers and traps, the core owns nobody's, and the load the access
entry performs overwrites no thread's live values. -/
theorem fpOwner_none_of_trapArmed {S T : SystemState} {c : CoreId}
    (hExit : FpExitSound S c 0)
    (hKept : ∀ t, fpOwnerOf T c = some t → fpOwnerOf S c = some t) :
    fpOwnerOf T c = none := by
  cases hT : fpOwnerOf T c with
  | none => rfl
  | some t =>
    have := hKept t hT
    rw [hExit.1 rfl] at this
    cases this

/-- ...through a run of other cores' steps, each kept or clearing `c`'s owner
(`fpOwnerKeptOffCore`): the frame composes. -/
theorem fpOwner_none_of_trapArmed_offCore {S T : SystemState} {c e : CoreId}
    (hExit : FpExitSound S c 0) (hne : c ≠ e) (hKept : fpOwnerKeptOffCore e S T) :
    fpOwnerOf T c = none :=
  fpOwner_none_of_trapArmed hExit (hKept c hne)

/-- **A load happens only on a core that owns nobody's registers.**  So the
context the access entry loads overwrites no thread's live values: an owner,
had there been one, would have made the entry retry with nothing changed
(`fpAccessOnCore_retry_of_owner`), and an owner leaves only through the
release, which saved its live values into its TCB first
(`fpReleaseOnCore_saves_owner`). -/
theorem fpAccessOnCore_load_ownerFree (st : SystemState) (c : CoreId) (ctx : FpContext)
    (h : (fpAccessOnCore st c).1 = .load ctx) : fpOwnerOf st c = none := by
  cases hO : fpOwnerOf st c with
  | none => rfl
  | some o => exact absurd h ((fpAccessOnCore_retry_of_owner st c o hO).2 ctx)

/-- **With the trap lifted, the registers stay nobody's or the current
thread's.**  Other cores keep or clear `c`'s owner, so a later state never names
a thread `c` was not running at the exit as its owner. -/
theorem fpOwner_current_of_trapLifted {S T : SystemState} {c : CoreId}
    (hExit : FpExitSound S c 2)
    (hKept : ∀ t, fpOwnerOf T c = some t → fpOwnerOf S c = some t) :
    fpOwnerOf T c = none ∨
      ∃ t, S.scheduler.currentOnCore c = some t ∧ fpOwnerOf T c = some t := by
  cases hT : fpOwnerOf T c with
  | none => exact Or.inl rfl
  | some u =>
    have hS := hKept u hT
    rcases hExit.2 rfl with hN | ⟨t, hC, hO⟩
    · rw [hN] at hS; cases hS
    · exact Or.inr ⟨t, hC, congrArg some (Option.some.inj (hS.symm.trans hO))⟩

/-! ### At a core's own exit, the trap is lifted for the owner and nobody else -/

/-- **The lifted kind, exactly.**  `restoreCommitKindOnCore` answers `2` if
and only if the core resumes a non-idle thread with a TCB that owns its
FP/SIMD registers. -/
theorem restoreCommitKindOnCore_eq_two_iff (st : SystemState) (c : CoreId) :
    restoreCommitKindOnCore st c = 2 ↔
      ∃ t, st.scheduler.currentOnCore c = some t ∧ SeLe4n.Kernel.isIdleThreadId t = false ∧
        (st.getTcb? t).isSome ∧ fpOwnerOf st c = some t := by
  constructor
  · intro h
    unfold restoreCommitKindOnCore at h
    split at h
    · rename_i tid hCur
      split at h
      · cases h
      · rename_i hIdle
        split at h
        · rename_i tcb hT
          split at h
          · rename_i hLive
            refine ⟨tid, hCur, by simpa using hIdle, by simp [hT], ?_⟩
            unfold fpLiveFor at hLive
            simpa using hLive
          · cases h
        · cases h
    · cases h
  · rintro ⟨t, hCur, hIdle, hT, hO⟩
    unfold restoreCommitKindOnCore
    rw [hCur]
    simp only [hIdle, Bool.false_eq_true, ite_false]
    cases hG : st.getTcb? t with
    | none => rw [hG] at hT; cases hT
    | some tcb =>
      simp only [fpLiveFor, hO]
      simp

/-- **An exit lifts the trap for the owner and nobody else.**  At a core's own
exit the release runs on the committed state `X`, which agrees with the state
`post` the restore kind was computed from on the core's current thread and
owner (inside the entry lock nothing else runs between the two).  The trap is
lifted (kind `2`) if and only if the thread the core resumes owns the
registers after the release; so "owner nobody, trap lifted" is never an own
exit's state. -/
theorem fpReleaseOnCore_owner_iff_lifted (post X : SystemState) (c : CoreId) (live : FpContext)
    (hCur : X.scheduler.currentOnCore c = post.scheduler.currentOnCore c)
    (hOwn : fpOwnerOf X c = fpOwnerOf post c) :
    restoreCommitKindOnCore post c = 2 ↔
      ∃ t, post.scheduler.currentOnCore c = some t ∧ SeLe4n.Kernel.isIdleThreadId t = false ∧
        (post.getTcb? t).isSome ∧ fpOwnerOf (fpReleaseOnCore X c live) c = some t := by
  rw [restoreCommitKindOnCore_eq_two_iff]
  constructor
  · rintro ⟨t, hC, hI, hT, hO⟩
    refine ⟨t, hC, hI, hT, ?_⟩
    rw [fpReleaseOnCore_of_running X c live t (hOwn.trans hO) (hCur.trans hC)]
    exact hOwn.trans hO
  · rintro ⟨t, hC, hI, hT, hO⟩
    refine ⟨t, hC, hI, hT, ?_⟩
    rcases fpReleaseOnCore_owner X c live with hN | ⟨o, hO', -⟩
    · rw [hN] at hO; cases hO
    · rw [hO] at hO'
      cases hO'
      unfold fpReleaseOnCore at hO
      split at hO
      · simp [fpOwnerOf, setFpOwner] at hO
      · exact hOwn ▸ hO

/-- ...so an own exit never lifts the trap on a core that owns nobody's
registers. -/
theorem fpReleaseOnCore_owner_ne_none_of_lifted (post X : SystemState) (c : CoreId) (live : FpContext)
    (hCur : X.scheduler.currentOnCore c = post.scheduler.currentOnCore c)
    (hOwn : fpOwnerOf X c = fpOwnerOf post c) (hK : restoreCommitKindOnCore post c = 2) :
    fpOwnerOf (fpReleaseOnCore X c live) c ≠ none := by
  obtain ⟨t, -, -, -, hO⟩ := (fpReleaseOnCore_owner_iff_lifted post X c live hCur hOwn).mp hK
  rw [hO]; simp

/-- **A core that owns nobody's registers arms the trap at its next exit.**
"Owner nobody, trap lifted" arises only when another core's final delete
clears the owner of a thread this core still runs (`releaseThreadOnCores`);
no other core can make another thread current here meanwhile
(`stepCovers.currentKept`), so the next thread to run on this core is resumed
by this core's own exit, and that exit, finding the owner still nobody,
arms the trap. -/
theorem restoreCommitKindOnCore_ne_lifted_of_ownerFree (post : SystemState) (c : CoreId)
    (h : fpOwnerOf post c = none) : restoreCommitKindOnCore post c ≠ 2 := fun hK => by
  obtain ⟨t, -, -, -, hO⟩ := (restoreCommitKindOnCore_eq_two_iff post c).mp hK
  rw [h] at hO; cases hO

/-- The syscall entry's shootdown catch-up, which runs between its commit and
its release, writes neither a current slot nor an owner. -/
theorem shootdownCatchUpPerCoreFrom_fpExitFrame (st : SystemState) (e c : CoreId) :
    (shootdownCatchUpPerCoreFrom st e).scheduler.currentOnCore c = st.scheduler.currentOnCore c ∧
      fpOwnerOf (shootdownCatchUpPerCoreFrom st e) c = fpOwnerOf st c := by
  rw [shootdownCatchUpPerCoreFrom_eq_once]
  exact ⟨rfl, rfl⟩

end SeLe4n.Kernel.Architecture

namespace SeLe4n.Platform.Boot
open SeLe4n.Model
open SeLe4n.Kernel
open SeLe4n.Kernel.Architecture

/-- **Boot owns nobody's FP/SIMD registers on any core**: no boot stage writes
an owner (`bootFromPlatformCheckedWithIdleThreadsFor_ok_fpOwnerCode`,
`startInitialThreads_machine`, `linkBootCapabilities_machine`). -/
theorem bootFromPlatformCheckedStartedFor_fpOwnerFree
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    fpOwnerOf ist.state c = none := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  unfold fpOwnerOf MachineState.fpOwnerOnCore
  rw [linkBootCapabilities_machine, markBootUntypedsFull_machine, installRootServer_machine,
    installIrqNodes_machine,
    startInitialThreads_machine _ _ _ hStart,
    bootFromPlatformCheckedWithIdleThreadsFor_ok_fpOwnerCode cores config base hBase,
    CurrentNotResidentElsewhere.default_fpOwnerCode]
  simp

/-- **The state boot installs is a sound exit on every core**, for any restore
kind: the HAL arms the trap at boot, and no core owns anybody's registers. -/
theorem bootFromPlatformCheckedStartedFor_fpExitSound
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist)
    (c : SeLe4n.Kernel.Concurrency.CoreId) (kind : UInt32) :
    FpExitSound ist.state c kind :=
  fpExitSound_of_ownerFree (bootFromPlatformCheckedStartedFor_fpOwnerFree cores config ist h c) kind

end SeLe4n.Platform.Boot
