-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Platform.Boot.InitialThreads

/-!
# The boot state's notification labels

The live Wait and bind admit a thread to a notification only through the
two-way `notificationFlowGate`, so no syscall puts a thread of another label on
a notification's queue or in its bound field.  A boot configuration installs
its objects as given, so the boot wrapper refuses a state whose notifications
are not label-coherent (`notificationLabelsCoherent`) before it installs
anything; that refusal is the base case of the coherence the gates keep.

This module discharges the refusal for the shipped deployments.  A
*notification-inert* object (`notificationInertObject`) names no waiter and no
bound thread, and a thread waits on no ring and names no ring leader, so no
labeling can refuse it (a run queue's use of the shared pair is not the ring's,
`TCB.ringHeld`); every stage
of the deployment boot pipeline keeps every stored object inert when the
configuration's objects are (`bootPipeline_notificationInertObjects`), and an
inert state is coherent under every labeling
(`notificationLabelsCoherent_of_inertObjects`).
-/

namespace SeLe4n.Platform.Boot

open SeLe4n.Model
open SeLe4n.Kernel

/-- **An object no notification label check can refuse**, stored at `k`: a
notification with no bound thread and an empty queue, an endpoint with an empty
queue, a thread whose code fits a ring link, blocked on no notification and
carrying no notification-ring links, or any other kind of object. -/
noncomputable def notificationInertObject (k : SeLe4n.ObjId) : KernelObject → Bool
  | .notification n => n.boundTCBCode == 0 && n.waitHeadCode == 0
  | .endpoint e => e.waitHeadCode == 0
  | .tcb t =>
      WaitRing.fitsB k.word &&
      (t.ipcState.ringWait?.isNone && t.runLeadPrevCode == 0 && t.runLeadNextCode == 0)
  | _ => true

/-- An inert object is coherent under every labeling. -/
theorem notificationEntryLabelsCoherent_of_inert (ctx : LabelingContext) (oid : SeLe4n.ObjId)
    {o : KernelObject} (h : notificationInertObject oid o = true) :
    notificationEntryLabelsCoherent ctx oid o = true := by
  cases o with
  | notification n =>
    simp only [notificationInertObject, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hB, hH⟩ := h
    simp [notificationEntryLabelsCoherent, Notification.boundTCB, Notification.waitHead, hB, hH,
      WaitRing.fitsB]
  | endpoint e =>
    simp only [notificationInertObject, beq_iff_eq] at h
    simp [notificationEntryLabelsCoherent, WaitRing.fitsB, h]
  | tcb t =>
    simp only [notificationInertObject, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hF, ⟨hI, hLp⟩, hLn⟩ := h
    unfold notificationEntryLabelsCoherent
    rw [hF, Bool.true_and]
    split
    · next nid hIpc => simp only [hIpc, ThreadIpcState.ringWait?, Option.isNone_some] at hI; cases hI
    · simp [hI, hLp, hLn]
  | _ => rfl

/-- **Every stored object is notification-inert.** -/
@[reducible] def NotificationInertObjects (st : SystemState) : Prop :=
  ∀ (k : SeLe4n.ObjId) (o : KernelObject), st.objects[k]? = some o →
    notificationInertObject k o = true

/-- An inert state is coherent under every labeling. -/
theorem notificationLabelsCoherent_of_inertObjects {st : SystemState}
    (hExt : st.objects.invExt) (h : NotificationInertObjects st) (ctx : LabelingContext) :
    notificationLabelsCoherent st ctx = true :=
  ObjectStore.fold_and_true_of_forall_getElem? st.objects _ hExt fun k _ hk =>
    notificationEntryLabelsCoherent_of_inert ctx k (h k _ hk)

/-- Clearing run-queue fields keeps inertness. -/
theorem notificationInertObject_withoutRunLinks (k : SeLe4n.ObjId) (o : KernelObject) :
    notificationInertObject k o.withoutRunLinks = notificationInertObject k o := by
  cases o <;> rfl

/-- Clearing derivation links keeps inertness. -/
theorem notificationInertObject_withoutLinks (k : SeLe4n.ObjId) (o : KernelObject) :
    notificationInertObject k o.withoutLinks = notificationInertObject k o := by
  cases o <;> rfl

/-- Storing an inert object keeps every object inert. -/
theorem NotificationInertObjects.insert {st : SystemState} (hExt : st.objects.invExt)
    (h : NotificationInertObjects st) {k : SeLe4n.ObjId} {v : KernelObject}
    (hv : notificationInertObject k v = true) :
    NotificationInertObjects { st with objects := st.objects.insert k v } := by
  intro k' o hk'
  by_cases hEq : k = k'
  · subst hEq
    rw [ObjectStore.getElem?_insert_self _ _ _ hExt] at hk'
    cases hk'; exact hv
  · rw [ObjectStore.getElem?_insert_ne _ _ (Ne.symm hEq) hExt] at hk'
    exact h k' o hk'

/-- Inertness transfers across a step that writes only run-queue fields. -/
theorem NotificationInertObjects.of_agreeOffRunLinks {st st' : SystemState}
    (hA : SystemState.objectsAgreeOffRunLinks st' st) (h : NotificationInertObjects st) :
    NotificationInertObjects st' := by
  intro k o hk
  have e := hA k
  rw [hk] at e
  cases hS : st.objects[k]? with
  | none => rw [hS] at e; cases e
  | some o0 =>
    rw [hS] at e
    simp only [Option.map_some, Option.some.injEq] at e
    rw [← notificationInertObject_withoutRunLinks k, e, notificationInertObject_withoutRunLinks k]
    exact h k o0 hS

/-- Inertness transfers across a step that writes only derivation links. -/
theorem NotificationInertObjects.of_agreeOffDerivationLinks {st st' : SystemState}
    (hA : SystemState.objectsAgreeOffDerivationLinks st' st) (h : NotificationInertObjects st) :
    NotificationInertObjects st' := by
  intro k o hk
  have e := (hA k).map_withoutLinks
  rw [hk] at e
  cases hS : st.objects[k]? with
  | none => rw [hS] at e; cases e
  | some o0 =>
    rw [hS] at e
    simp only [Option.map_some, Option.some.injEq] at e
    rw [← notificationInertObject_withoutLinks k, e, notificationInertObject_withoutLinks k]
    exact h k o0 hS

/-! ## The deployment boot pipeline keeps every object inert -/

/-- The plain boot stores only configured objects. -/
theorem bootFromPlatform_notificationInertObjects (config : PlatformConfig)
    (hCfg : ∀ e ∈ config.initialObjects, notificationInertObject e.id e.obj = true) :
    NotificationInertObjects (bootFromPlatform config).state := by
  intro k o hk
  obtain ⟨e, he, rfl, rfl⟩ := bootFromPlatform_objects_of_config config k o hk
  exact hCfg e he

/-- The boot VSpace root is inert. -/
theorem installBootVSpaceRoot_notificationInertObjects (ist : IntermediateState)
    (id : SeLe4n.ObjId) (vsr : VSpaceRoot)
    (h : NotificationInertObjects ist.state) :
    NotificationInertObjects (installBootVSpaceRoot ist id vsr).state := by
  intro k o hk
  by_cases hEq : id = k
  · subst hEq
    rw [installBootVSpaceRoot_objects_lookup] at hk
    cases hk; rfl
  · rw [installBootVSpaceRoot_objects_ne _ _ _ _ hEq] at hk
    exact h k o hk

/-- Enabling interrupts writes no object. -/
theorem bootEnableInterruptsOp_notificationInertObjects (ist : IntermediateState)
    (h : NotificationInertObjects ist.state) :
    NotificationInertObjects (bootEnableInterruptsOp ist).state := by
  intro k o hk
  rw [bootEnableInterruptsOp_objects_eq] at hk
  exact h k o hk

/-- An idle thread's code fits a ring link: the base plus a core index. -/
theorem idleThreadId_fitsB (c : SeLe4n.Kernel.Concurrency.CoreId) :
    WaitRing.fitsB (idleThreadId c).toObjId.word = true := by
  unfold WaitRing.fitsB
  apply decide_eq_true
  rw [UInt64.lt_iff_toNat_lt]
  have hN := SeLe4n.Kernel.Concurrency.numCores_le_max
  unfold SeLe4n.Kernel.Concurrency.maxCoreCount at hN
  have hk : c.val < 4096 := Nat.lt_of_lt_of_le c.isLt hN
  show (idleThreadId c).val < _
  rw [idleThreadId_val]; unfold idleThreadIdBase
  generalize c.val = k at hk
  simp only [UInt64.reduceToNat]
  omega

/-- The fold over the idle threads, at one key: the pre-fold object, or a
core's idle thread stored at that core's key. -/
theorem foldl_storeIdleThread_objects_cases_at
    (L : List SeLe4n.Kernel.Concurrency.CoreId) (ist : IntermediateState)
    (oid : SeLe4n.ObjId) (obj : KernelObject)
    (h : (L.foldl storeIdleThread ist).state.objects[oid]? = some obj) :
    ist.state.objects[oid]? = some obj ∨
      ∃ c ∈ L, oid = (idleThreadId c).toObjId ∧ obj = KernelObject.tcb (readyIdleThread c) := by
  induction L generalizing ist with
  | nil => exact Or.inl h
  | cons x xs ih =>
    simp only [List.foldl_cons] at h
    rcases ih (storeIdleThread ist x) h with hStep | ⟨c, hc, hK, hEq⟩
    · by_cases hKey : (idleThreadId x).toObjId = oid
      · subst hKey
        rw [storeIdleThread_objects_self ist x] at hStep
        exact Or.inr ⟨x, List.mem_cons_self .., rfl,
          by injection hStep with hStep; exact hStep.symm⟩
      · rw [storeIdleThread_objects_ne ist x oid hKey] at hStep
        exact Or.inl hStep
    · exact Or.inr ⟨c, List.mem_cons.mpr (Or.inr hc), hK, hEq⟩

/-- The idle threads are inert. -/
theorem foldl_storeIdleThread_notificationInertObjects
    (L : List SeLe4n.Kernel.Concurrency.CoreId) (ist : IntermediateState)
    (h : NotificationInertObjects ist.state) :
    NotificationInertObjects (L.foldl storeIdleThread ist).state := by
  intro k o hk
  rcases foldl_storeIdleThread_objects_cases_at L ist k o hk with hPre | ⟨c, -, rfl, rfl⟩
  · exact h k o hPre
  · simp only [notificationInertObject, idleThreadId_fitsB, Bool.true_and]; rfl

/-- Starting a thread writes its scheduling state, its IPC state (`.ready`)
and its run-queue fields: an inert thread stays inert. -/
theorem startInitialThreadOnCore_notificationInertObjects (st : SystemState)
    (tid : SeLe4n.ThreadId) (hExt : st.objects.invExt) (h : NotificationInertObjects st) :
    NotificationInertObjects (startInitialThreadOnCore st tid) := by
  cases hT : st.getTcb? tid with
  | none => rw [startInitialThreadOnCore_eq_of_none hT]; exact h
  | some tcb =>
    have hTcb : notificationInertObject tid.toObjId (.tcb tcb) = true :=
      h _ _ ((SystemState.getTcb?_eq_some_iff st tid tcb).mp hT)
    have hReady : notificationInertObject tid.toObjId (.tcb { tcb with threadState := .Ready }) = true :=
      hTcb
    cases hF : startFresh st tid with
    | false =>
      rw [startInitialThreadOnCore_eq_of_declined hT hF hExt]
      exact h.insert hExt hReady
    | true =>
      have hStarted : notificationInertObject tid.toObjId (.tcb (startedThread tcb)) = true := by
        simp only [notificationInertObject, Bool.and_eq_true, beq_iff_eq] at hTcb ⊢
        exact ⟨hTcb.1, ⟨rfl, hTcb.2.1.2⟩, hTcb.2.2⟩
      refine NotificationInertObjects.of_agreeOffRunLinks
        (startInitialThreadOnCore_objectsAgree hT hF hExt) ?_
      exact (h.insert hExt hReady).insert (ObjectStore.invExt_insert _ _ _ hExt) hStarted

/-- WS-SX SX60.1: binding an initial thread's context keeps every object
inert: the thread keeps its IPC state and run links, and a context is inert. -/
theorem bindInitialContextOnCore_notificationInertObjects (st : SystemState)
    (tid : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId) (hExt : st.objects.invExt)
    (h : NotificationInertObjects st) :
    NotificationInertObjects (bindInitialContextOnCore st tid scId) := fun k o hk => by
  rcases bindInitialContextOnCore_objects_cases st tid scId hExt k o hk with
    e | ⟨t, -, e, rfl⟩ | ⟨sc, -, -, rfl⟩
  · exact h _ _ e
  · exact h k (.tcb t) e
  · rfl

/-- Starting the initial threads keeps every object inert. -/
theorem foldl_startInitialThread_notificationInertObjects (L : List InitialThread)
    (ist : IntermediateState) (h : NotificationInertObjects ist.state) :
    NotificationInertObjects (L.foldl startInitialThread ist).state := by
  induction L generalizing ist with
  | nil => exact h
  | cons it ts ih =>
    exact ih _ (startInitialThreadOnCore_notificationInertObjects _ it.thread
      (bindInitialContext ist it.thread it.context).hAllTables.objects.1
      (bindInitialContextOnCore_notificationInertObjects ist.state it.thread it.context
        ist.hAllTables.objects.1 h))

/-- The interrupt nodes are inert. -/
theorem installIrqNodes_notificationInertObjects (n : Nat) (hn : n ≤ InterruptLineSet.capacity)
    (ist : IntermediateState)
    (h : NotificationInertObjects ist.state) :
    NotificationInertObjects (installIrqNodes n ist).state := by
  intro k o hk
  rw [installIrqNodes_objects hn] at hk
  split at hk
  · cases hk; rfl
  · exact h k o hk

attribute [local irreducible] CapArray.put in
/-- The root server's objects are inert, and its thread keeps its IPC state and
its notification-queue links. -/
theorem installRootServer_notificationInertObjects (config : PlatformConfig)
    (ist : IntermediateState) (h : NotificationInertObjects ist.state) :
    NotificationInertObjects (installRootServer config ist).state := by
  intro k o hk
  rcases installRootServer_objects_cases config ist k with e | ⟨r, -, hCases⟩
  · rw [e] at hk; exact h k o hk
  · rcases hCases with ⟨-, hF | ⟨vsId, l, hF⟩⟩ | ⟨vs, -, hF⟩ | ⟨cn, asid, -, hF⟩ |
        ⟨t, -, hPre, hF⟩
    · rw [hF] at hk; cases hk; rfl
    · rw [hF] at hk; cases hk; rfl
    · rw [hF] at hk; cases hk; rfl
    · rw [hF] at hk; cases hk; rfl
    · rw [hF] at hk
      obtain rfl := Option.some.inj hk
      exact (h k _ hPre : notificationInertObject k (.tcb t) = true)

/-- Linking the boot capabilities writes only derivation links. -/
theorem linkBootCapabilities_notificationInertObjects (config : PlatformConfig)
    (ist : IntermediateState) (h : NotificationInertObjects ist.state) :
    NotificationInertObjects (linkBootCapabilities config ist).state :=
  NotificationInertObjects.of_agreeOffDerivationLinks (linkBootCapabilities_agree config ist) h

/-- WS-UC UC8: the boot pass rewrites CNode slots alone, and a CNode is inert. -/
theorem markBootUntypedsFull_notificationInertObjects (config : PlatformConfig)
    (ist : IntermediateState) (h : NotificationInertObjects ist.state) :
    NotificationInertObjects (markBootUntypedsFull config ist).state := by
  intro k o hk
  rcases (markBootUntypedsFull_frame config ist).objects_cases k with e | ⟨cn', cn, e1, -, -⟩
  · rw [e] at hk; exact h k o hk
  · rw [e1] at hk; cases hk; rfl

/-- **The deployment boot pipeline keeps every object inert** when the
configuration's objects are: the plain boot, the boot VSpace root, interrupt
enable, the idle threads, the initial threads' start, the interrupt nodes, the
root server and the capability links, in the order the deployments run them. -/
theorem bootPipeline_notificationInertObjects (config : PlatformConfig)
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (threads : List InitialThread)
    (n : Nat) (id : SeLe4n.ObjId) (vsr : VSpaceRoot)
    (hCfg : ∀ e ∈ config.initialObjects, notificationInertObject e.id e.obj = true)
    (hn : n ≤ InterruptLineSet.capacity) :
    NotificationInertObjects
      (linkBootCapabilities config
        (markBootUntypedsFull config (installRootServer config
          (installIrqNodes n
            (threads.foldl startInitialThread
              (cores.foldl storeIdleThread
                (bootEnableInterruptsOp
                  (installBootVSpaceRoot (bootFromPlatform config) id vsr)))))))).state :=
  linkBootCapabilities_notificationInertObjects _ _ <|
  markBootUntypedsFull_notificationInertObjects _ _ <|
  installRootServer_notificationInertObjects _ _ <|
  installIrqNodes_notificationInertObjects _ hn _ <|
  foldl_startInitialThread_notificationInertObjects _ _ <|
  foldl_storeIdleThread_notificationInertObjects _ _ <|
  bootEnableInterruptsOp_notificationInertObjects _ <|
  installBootVSpaceRoot_notificationInertObjects _ _ _ <|
  bootFromPlatform_notificationInertObjects config hCfg

end SeLe4n.Platform.Boot
