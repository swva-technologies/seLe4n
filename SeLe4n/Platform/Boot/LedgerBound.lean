-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Platform.Boot.InitialThreads

/-! # The boot's physical writes, counted

The boot hands the HAL the writes its root-server stage recorded and nothing
else: every other stage stores objects, so the ledger stays empty until the
root server's four page zeroings and its at most four descriptor stores
(`rootServerWrites_length_le`), and keeps them through the stages after it.
The first entry then starts from the drained state the boot installs. -/
namespace SeLe4n.Platform.Boot
open SeLe4n.Model SeLe4n.Model.Builder SeLe4n.Kernel Architecture

/-- An object fold records no physical write. -/
theorem foldObjects_pending (objs : List ObjectEntry) (ist : IntermediateState) :
    (foldObjects objs ist).state.pendingPhysicalWrites = ist.state.pendingPhysicalWrites := by
  induction objs generalizing ist with
  | nil => rfl
  | cons e es ih => exact ih (createBootObject ist e)

/-- The unchecked boot owes no physical write. -/
theorem bootFromPlatform_pending (config : PlatformConfig) :
    (bootFromPlatform config).state.pendingPhysicalWrites = [] := by
  show (foldObjects config.initialObjects (bootInitial config)).state.pendingPhysicalWrites = []
  rw [foldObjects_pending]
  exact default_pendingPhysicalWrites

/-- Storing an idle thread records no physical write. -/
theorem storeIdleThread_pending (ist : IntermediateState) (c) :
    (storeIdleThread ist c).state.pendingPhysicalWrites = ist.state.pendingPhysicalWrites := by
  rw [storeIdleThread_state]
  unfold storeIdleThreadOnCore
  have hs := SystemState.storeObject_eq_withObjectStored
    ist.state (idleThreadId c).toObjId (KernelObject.tcb (readyIdleThread c))
  generalize ist.state.withObjectStored
    (idleThreadId c).toObjId (KernelObject.tcb (readyIdleThread c)) = st' at hs ⊢
  unfold storeObject at hs
  cases hs
  rfl

/-- ...nor does storing one per core. -/
theorem foldl_storeIdleThread_pending (L : List SeLe4n.Kernel.Concurrency.CoreId)
    (ist : IntermediateState) :
    (L.foldl storeIdleThread ist).state.pendingPhysicalWrites = ist.state.pendingPhysicalWrites := by
  induction L generalizing ist with
  | nil => rfl
  | cons c cs ih => exact (ih _).trans (storeIdleThread_pending ist c)

/-- The checked boot with its idle threads owes no physical write. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_pending
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist) :
    ist.state.pendingPhysicalWrites = [] := by
  unfold bootFromPlatformCheckedWithIdleThreadsFor at h
  cases hC : bootFromPlatformChecked config with
  | error e => rw [hC] at h; cases h
  | ok base =>
    rw [hC] at h
    simp only [Except.bind] at h
    split at h
    · split at h
      · cases h
        have hBase : base.state.pendingPhysicalWrites = [] := by
          obtain ⟨_, _, hShape⟩ := bootFromPlatformChecked_ok_shape config base hC
          rcases hShape with ⟨_, rfl⟩ | ⟨entry, _, rfl⟩
          · exact bootFromPlatform_pending config
          · exact bootFromPlatform_pending config
        exact (foldl_storeIdleThread_pending cores base).trans hBase
      · cases h
    · cases h

/-- Starting the initial threads records no physical write. -/
theorem startInitialThreads_pending (L : List InitialThread) (ist ist' : IntermediateState)
    (h : startInitialThreads L ist = .ok ist') :
    ist'.state.pendingPhysicalWrites = ist.state.pendingPhysicalWrites :=
  startInitialThreads_induct₂ (fun i => i.state.pendingPhysicalWrites = ist.state.pendingPhysicalWrites)
    (fun i tid scId _ hP => by
      rw [bindInitialContext_state, bindInitialContextOnCore_frame]; exact hP)
    (fun i tid _ hP => by
      rw [startInitialThreadUnbound_state, startInitialThreadOnCore_frame]; exact hP)
    L ist ist' h rfl

/-- **The root-server stage owes at most eight writes**: four page zeroings
and at most one descriptor store per level and for the buffer page. -/
theorem rootServerWrites_length_le (st : SystemState) (r : RootServerReservation) (vsId : SeLe4n.ObjId) :
    (rootServerWrites st r vsId).length ≤ 8 := by
  unfold rootServerWrites
  simp only [List.length_append]
  have this : ∀ {α : Type} (o : Option α), o.toList.length ≤ 1 := fun o => by cases o <;> simp
  have h1 := this (slotStoreW st vsId 1 (PageTableSlot.indexOfW 1 r.bufferVAddr)
    (tableDescriptorWord (r.pageAddr 1)))
  have h2 := this (slotStoreW st vsId 2 (PageTableSlot.indexOfW 2 r.bufferVAddr)
    (tableDescriptorWord (r.pageAddr 2)))
  have h3 := this (slotStoreW st vsId 3 (PageTableSlot.indexOfW 3 r.bufferVAddr)
    (tableDescriptorWord (r.pageAddr 3)))
  have h4 := this (descriptorStore? st vsId r.bufferVAddr
    (userPageDescriptorValue (r.pageAddr 0) rootServerBufferPerms))
  simp only [List.length_cons, List.length_nil] at *
  omega

/-- From an empty ledger the root-server stage leaves at most eight writes. -/
theorem installRootServer_pending (config : PlatformConfig) (ist : IntermediateState)
    (h : ist.state.pendingPhysicalWrites = []) :
    (installRootServer config ist).state.pendingPhysicalWrites.length ≤ 8 := by
  unfold installRootServer
  split
  · rw [h]; exact Nat.zero_le _
  · next r _ =>
    rcases installRootServerAt_cases r ist with e | ⟨t, cn, vs, -, -, -, -, e⟩
    · rw [e, h]; exact Nat.zero_le _
    · rw [e]
      show (recordPhysicalWrites _ _).pendingPhysicalWrites.length ≤ 8
      rw [recordPhysicalWrites_pending,
        createEntries_frame (·.pendingPhysicalWrites) (fun _ _ _ => rfl) _ _, h]
      exact rootServerWrites_length_le _ _ _
/-- Installing the interrupt nodes records no physical write. -/
theorem installIrqNodes_pending (n : Nat) (ist : IntermediateState) :
    (installIrqNodes n ist).state.pendingPhysicalWrites = ist.state.pendingPhysicalWrites :=
  foldObjects_pending _ ist

/-- **The boot owes the HAL at most eight physical writes**: the root-server
stage's, every other stage keeping the ledger. -/
theorem bootFromPlatformCheckedStartedFor_pending_length_le
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    ist.state.pendingPhysicalWrites.length ≤ 8 := by
  unfold bootFromPlatformCheckedStartedFor at h
  cases hB : bootFromPlatformCheckedWithIdleThreadsFor cores config with
  | error e => rw [hB] at h; cases h
  | ok base =>
    rw [hB] at h
    cases hS : startInitialThreads config.initialThreads base with
    | error e => simp [hS, Except.bind, Except.map] at h
    | ok started =>
      simp only [hS, Except.bind, Except.map, Except.ok.injEq] at h
      subst h
      show (linkBootCapabilities config _).state.pendingPhysicalWrites.length ≤ 8
      rw [linkBootCapabilities_fields]
      show (markBootUntypedsFull config _).state.pendingPhysicalWrites.length ≤ 8
      rw [markBootUntypedsFull_fields]
      refine installRootServer_pending config _ ?_
      rw [installIrqNodes_pending, startInitialThreads_pending _ _ _ hS]
      exact bootFromPlatformCheckedWithIdleThreadsFor_pending cores config base hB
/-- Starting one thread records no physical write. -/
theorem startInitialThread_pending (ist : IntermediateState) (it : InitialThread) :
    (startInitialThread ist it).state.pendingPhysicalWrites = ist.state.pendingPhysicalWrites := by
  show (startInitialThreadUnbound _ _).state.pendingPhysicalWrites = _
  rw [startInitialThreadUnbound_state, startInitialThreadOnCore_frame, bindInitialContext_state,
    bindInitialContextOnCore_frame]; rfl

/-- **The boot's later stages owe at most eight writes** over any started
state that owes none: the deployments build their boot state this way, from
their idle boot. -/
theorem bootStages_pending_length_le (config : PlatformConfig) (n : Nat) (base : IntermediateState)
    (L : List InitialThread) (hBase : base.state.pendingPhysicalWrites = []) :
    (linkBootCapabilities config (markBootUntypedsFull config (installRootServer config
      (installIrqNodes n (L.foldl startInitialThread base))))).state.pendingPhysicalWrites.length ≤ 8 := by
  show (linkBootCapabilities config _).state.pendingPhysicalWrites.length ≤ 8
  rw [linkBootCapabilities_fields]
  show (markBootUntypedsFull config _).state.pendingPhysicalWrites.length ≤ 8
  rw [markBootUntypedsFull_fields]
  refine installRootServer_pending config _ ?_
  rw [installIrqNodes_pending]
  induction L generalizing base with
  | nil => exact hBase
  | cons t ts ih => exact ih _ ((startInitialThread_pending base t).trans hBase)

/-- A boot's idle stage, the unchecked boot with its root installed, interrupts
enabled and the idle threads stored, owes no physical write. -/
theorem idleStage_pending (config : PlatformConfig) (id : SeLe4n.ObjId) (root : VSpaceRoot)
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) :
    (cores.foldl storeIdleThread (bootEnableInterruptsOp
      (installBootVSpaceRoot (bootFromPlatform config) id root))).state.pendingPhysicalWrites = [] :=
  (foldl_storeIdleThread_pending cores _).trans (bootFromPlatform_pending config)

end SeLe4n.Platform.Boot
