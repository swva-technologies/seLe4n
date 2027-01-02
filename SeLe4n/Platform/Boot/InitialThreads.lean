-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Platform.Boot
import SeLe4n.Platform.Boot.CapabilityLinks
import SeLe4n.Platform.Boot.IrqNodes
import SeLe4n.Platform.Boot.RootServer
import SeLe4n.Platform.Boot.UntypedsFull
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement
import SeLe4n.Kernel.SchedContext.InitialContext

/-!
# WS-BP BP7.11 — the boot starts its designated threads

The checked, idle-storing boot (`bootFromPlatformCheckedWithIdleThreadsFor`)
installs every configured thread `.Inactive` and queues nothing (each declared
core's idle thread is stored, never queued), so until this stage no deployment
thread ever ran:
nothing held a capability to either initial thread's TCB outside that thread's
own CSpace, and nothing resumed it.  This module is the stage after the idle
store that **starts** the threads a configuration names
(`PlatformConfig.initialThreads`) — each through the kernel model's own start
(`Kernel.startInitialThreadOnCore`), so it is `.Ready` and queued on its home
core, and each core's first scheduling point dispatches it; idle runs only
when its core's queue is empty.  A platform binding names the threads its hardware boot starts
(`Platform.FFI.bindPlatformConfig`): the labeling's two separation witnesses,
one per domain, so the witnesses the labeling guard is decided on are threads
that run.

Three things it establishes, each over the stage rather than one config:

* **it refuses rather than skips** — a named thread the boot cannot start
  (absent, not `.Inactive`, already queued, a zero time slice) refuses the boot, and a thread named twice is refused at its second
  occurrence;
* **the bundle** — the started state is of boot shape
  (`bootStartShape`), so the proof-layer bundle holds of
  it by the same argument as the idle boot's, and of the drained state every
  boot entry installs (`bootToRuntime_invariantBridge_installed`);
* **the classification** — the full thread-state classification survives every
  start (`Kernel.startInitialThreadOnCore_preserves_threadStateConsistent`), and
  every named thread is queued and stored `.Ready`
  (`startInitialThreads_ok_started`).

With no named thread the stage is the identity
(`bootFromPlatformCheckedStartedFor_of_nil`), so every theorem about the idle
boot is a theorem about the started boot of a configuration that names none.
-/

namespace SeLe4n.Platform.Boot

open SeLe4n.Model
open SeLe4n.Kernel
open SeLe4n.Kernel.Concurrency (bootCoreId)

-- ============================================================================
-- §1  The stage
-- ============================================================================

/-- **WS-BP BP7.11**: start `tid` on a boot `IntermediateState` — the kernel
model's start on the state, and its four structural witnesses carried by that
operation's own preservation theorems (the shape `storeIdleThread` takes). -/
def startInitialThreadUnbound (ist : IntermediateState) (tid : SeLe4n.ThreadId) :
    IntermediateState where
  state := startInitialThreadOnCore ist.state tid
  hAllTables := startInitialThreadOnCore_preserves_allTablesInvExtK ist.state tid ist.hAllTables
  hPerObjectSlots := startInitialThreadOnCore_preserves_perObjectSlotsInvariant ist.state tid
    ist.hAllTables.objects.1 ist.hPerObjectSlots
  hLifecycleConsistent := startInitialThreadOnCore_preserves_bookkeepingAgreesUnbounded
    ist.state tid ist.hAllTables.objects.1 ist.hLifecycleConsistent

/-- **WS-SX SX60.1**: configure initial thread `tid`'s context `scId` and bind
the two on a boot `IntermediateState` (`Kernel.bindInitialContextOnCore`,
seL4-MCS's `configure_sched_context`), with its witnesses. -/
def bindInitialContext (ist : IntermediateState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) : IntermediateState where
  state := bindInitialContextOnCore ist.state tid scId
  hAllTables := bindInitialContextOnCore_preserves_allTablesInvExtK ist.state tid scId ist.hAllTables
  hPerObjectSlots := perObjectSlotsInvariant_holds _
  hLifecycleConsistent := bindInitialContextOnCore_preserves_bookkeepingAgreesUnbounded
    ist.state tid scId ist.hAllTables.objects.1 ist.hLifecycleConsistent

/-- **WS-SX SX60.1**: start initial thread `it` on a boot `IntermediateState`:
its context configured and bound to it (`Kernel.bindInitialContextOnCore`),
then the kernel model's start (`Kernel.startInitialThreadOnCore`), as seL4-MCS's
`create_initial_thread` configures `rootserver.sc` before the thread runs. -/
def startInitialThread (ist : IntermediateState) (it : InitialThread) : IntermediateState :=
  startInitialThreadUnbound (bindInitialContext ist it.thread it.context) it.thread

/-- **WS-BP BP7.11** (the derivation, pinned): the boot's start *is* the kernel
model's, on the intermediate state's `state`. -/
theorem startInitialThread_state (ist : IntermediateState) (it : InitialThread) :
    (startInitialThread ist it).state =
      startInitialThreadOnCore (bindInitialContextOnCore ist.state it.thread it.context)
        it.thread := rfl

/-- The unbound start's state is the kernel model's start. -/
theorem startInitialThreadUnbound_state (ist : IntermediateState) (tid : SeLe4n.ThreadId) :
    (startInitialThreadUnbound ist tid).state = startInitialThreadOnCore ist.state tid := rfl

/-- The bind's state is the kernel model's bind. -/
theorem bindInitialContext_state (ist : IntermediateState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) :
    (bindInitialContext ist tid scId).state = bindInitialContextOnCore ist.state tid scId := rfl

-- ----------------------------------------------------------------------------
-- The bind's frame (WS-SX SX60.1)
-- ----------------------------------------------------------------------------

/-- **WS-SX SX60.1**: the bind adds no object. -/
theorem bindInitialContextOnCore_objects_none (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt) (k : SeLe4n.ObjId)
    (hk : st.objects[k]? = none) : (bindInitialContextOnCore st tid scId).objects[k]? = none := by
  cases hO : (bindInitialContextOnCore st tid scId).objects[k]? with
  | none => rfl
  | some o =>
    exfalso
    rcases bindInitialContextOnCore_objects_cases st tid scId hInv k o hO with
      e | ⟨_, _, e, _⟩ | ⟨_, _, e, _⟩ <;> rw [hk] at e <;> cases e

/-- **WS-SX SX60.1**: any reading of an object that cannot tell a thread from
its bound copy, nor one context from another, reads the same after the bind. -/
theorem bindInitialContextOnCore_objects_bind_eq {α : Type} (st : SystemState)
    (tid : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt)
    (F : KernelObject → Option α)
    (hT : ∀ t, F (.tcb (boundToInitialContext scId t)) = F (.tcb t))
    (hS : ∀ a b, F (.schedContext a) = F (.schedContext b)) (k : SeLe4n.ObjId) :
    ((bindInitialContextOnCore st tid scId).objects[k]?).bind F = (st.objects[k]?).bind F := by
  cases hO : (bindInitialContextOnCore st tid scId).objects[k]? with
  | none =>
    cases hP : st.objects[k]? with
    | none => rfl
    | some o =>
      exact absurd hO (bindInitialContextOnCore_objects_ne_none st tid scId hInv k
        (by rw [hP]; simp))
  | some o =>
    rcases bindInitialContextOnCore_objects_cases st tid scId hInv k o hO with
      e | ⟨t, _, e, rfl⟩ | ⟨sc, _, e, rfl⟩
    · rw [e]
    · rw [e]; exact hT t
    · rw [e]; exact hS _ _

/-- **WS-SX SX60.1**: the bind writes no capability slot. -/
theorem bindInitialContextOnCore_slotCapAt (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt) :
    (bindInitialContextOnCore st tid scId).slotCapAt = st.slotCapAt := by
  funext r
  rw [SystemState.slotCapAt_eq_bind, SystemState.slotCapAt_eq_bind]
  exact bindInitialContextOnCore_objects_bind_eq st tid scId hInv _
    (fun _ => rfl) (fun _ _ => rfl) r.cnode

/-- **WS-SX SX60.1**: the bind writes no untyped. -/
theorem bindInitialContextOnCore_getUntyped? (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt) :
    (bindInitialContextOnCore st tid scId).getUntyped? = st.getUntyped? := by
  funext k
  rw [SystemState.getUntyped?_eq_bind, SystemState.getUntyped?_eq_bind]
  exact bindInitialContextOnCore_objects_bind_eq st tid scId hInv _
    (fun _ => rfl) (fun _ _ => rfl) k

/-- **WS-SX SX60.1**: the bind keeps every non-object field. -/
theorem bindInitialContextOnCore_cdt (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) : (bindInitialContextOnCore st tid scId).cdt = st.cdt :=
  (congrArg SystemState.cdt (bindInitialContextOnCore_frame st tid scId)).trans rfl

theorem bindInitialContextOnCore_machine (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) :
    (bindInitialContextOnCore st tid scId).machine = st.machine :=
  (congrArg SystemState.machine (bindInitialContextOnCore_frame st tid scId)).trans rfl

theorem bindInitialContextOnCore_scheduler (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) :
    (bindInitialContextOnCore st tid scId).scheduler = st.scheduler :=
  (congrArg SystemState.scheduler (bindInitialContextOnCore_frame st tid scId)).trans rfl

theorem bindInitialContextOnCore_asidPools (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) :
    (bindInitialContextOnCore st tid scId).asidPools = st.asidPools :=
  (congrArg SystemState.asidPools (bindInitialContextOnCore_frame st tid scId)).trans rfl

/-- **WS-SX SX60.1**: the bind removes no object. -/
theorem bindInitialContextOnCore_objectPresent (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt) (k : SeLe4n.ObjId)
    (h : st.objectPresent k) : (bindInitialContextOnCore st tid scId).objectPresent k :=
  ⟨bindInitialContextOnCore_objects_ne_none st tid scId hInv k h.1,
    SystemState.irqNodeIssued_of_lines (SystemState.irqSignalLines_of_cdt
      (bindInitialContextOnCore_cdt st tid scId)) k h.2⟩

/-- **WS-SX SX60.1**: the bind's change to each thread: `tid`'s record gains its
binding, every other is unchanged. -/
noncomputable def boundAt (tid : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId) (t : SeLe4n.ThreadId)
    (x : TCB) : TCB :=
  if t = tid then boundToInitialContext scId x else x

/-- **WS-SX SX60.1**: the threads after the bind. -/
theorem bindInitialContextOnCore_getTcb? (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt) (t : SeLe4n.ThreadId) :
    (bindInitialContextOnCore st tid scId).getTcb? t = (st.getTcb? t).map (boundAt tid scId t) := by
  have hInv1 := SystemState.updateSchedContext_preserves_objects_invExt st scId
    (initialContextOf st.scheduler.configDefaultTimeSlice st.machine.timer tid) hInv
  show ((st.updateSchedContext scId _).updateTcb tid _).getTcb? t = _
  by_cases hEq : t = tid
  · subst hEq
    rw [SystemState.updateTcb_getTcb?_self _ _ _ hInv1, SystemState.updateSchedContext_getTcb? _ _ _ hInv]
    cases st.getTcb? t <;> simp [boundAt, boundToInitialContext]
  · rw [SystemState.updateTcb_getTcb?_ne _ _ _ hInv1 t
      (fun h => hEq (SeLe4n.ThreadId.toObjId_injective _ _ h).symm),
      SystemState.updateSchedContext_getTcb? _ _ _ hInv]
    cases st.getTcb? t <;> simp [boundAt, hEq]

theorem bindInitialContextOnCore_runLinkOn (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (t : SeLe4n.ThreadId) :
    (bindInitialContextOnCore st tid scId).runLinkOn c t = st.runLinkOn c t := by
  unfold SystemState.runLinkOn
  rw [bindInitialContextOnCore_getTcb? st tid scId hInv]
  cases st.getTcb? t <;> simp only [Option.map] <;> (try rfl)
  unfold boundAt; split <;> rfl

theorem bindInitialContextOnCore_queuedOn (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (t : SeLe4n.ThreadId) :
    (bindInitialContextOnCore st tid scId).queuedOn c t = st.queuedOn c t := by
  rw [SystemState.queuedOn_eq_runLinkOn, SystemState.queuedOn_eq_runLinkOn,
    bindInitialContextOnCore_runLinkOn st tid scId hInv]

theorem bindInitialContextOnCore_runnableOnSomeCore (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt) (t : SeLe4n.ThreadId) :
    runnableOnSomeCore (bindInitialContextOnCore st tid scId) t = runnableOnSomeCore st t := by
  unfold runnableOnSomeCore; simp only [bindInitialContextOnCore_queuedOn st tid scId hInv]

theorem bindInitialContextOnCore_getTcb?_isSome (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt) (t : SeLe4n.ThreadId)
    (h : (st.getTcb? t).isSome = true) :
    ((bindInitialContextOnCore st tid scId).getTcb? t).isSome = true := by
  rw [bindInitialContextOnCore_getTcb? st tid scId hInv]; cases hT : st.getTcb? t
  · rw [hT] at h; cases h
  · rfl

theorem bindInitialContextOnCore_preserves_threadStarted (st : SystemState)
    (tid : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt)
    {t : SeLe4n.ThreadId} (h : threadStarted st t) :
    threadStarted (bindInitialContextOnCore st tid scId) t := by
  obtain ⟨hR, x, hx, hs⟩ := h
  refine ⟨(bindInitialContextOnCore_runnableOnSomeCore st tid scId hInv t).trans hR,
    boundAt tid scId t x, by rw [bindInitialContextOnCore_getTcb? st tid scId hInv, hx]; rfl, ?_⟩
  unfold boundAt; split <;> exact hs

theorem bindInitialContextOnCore_preserves_threadStateConsistent (st : SystemState)
    (tid : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt)
    (h : threadStateConsistent st) :
    threadStateConsistent (bindInitialContextOnCore st tid scId) := by
  intro oid tcb' hO
  have hT' : (bindInitialContextOnCore st tid scId).getTcb? ⟨oid.word⟩ = some tcb' :=
    (SystemState.getTcb?_eq_some_iff _ _ _).mpr hO
  rw [bindInitialContextOnCore_getTcb? st tid scId hInv] at hT'
  cases hT : st.getTcb? ⟨oid.word⟩ with
  | none => rw [hT] at hT'; cases hT'
  | some x =>
    rw [hT] at hT'
    cases hT'
    have hE : inferThreadState (bindInitialContextOnCore st tid scId) ⟨oid.word⟩
        (boundAt tid scId ⟨oid.word⟩ x) = inferThreadState st ⟨oid.word⟩ x := by
      have hI : (boundAt tid scId ⟨oid.word⟩ x).ipcState = x.ipcState := by
        unfold boundAt; split <;> rfl
      unfold inferThreadState threadQueuedOnSomeCore threadRunningOnSomeCore
      rw [bindInitialContextOnCore_runnableOnSomeCore st tid scId hInv, hI]
      simp only [runningOnSomeCore, bindInitialContextOnCore_scheduler] <;> rfl
    have hS : (boundAt tid scId ⟨oid.word⟩ x).threadState = x.threadState := by
      unfold boundAt; split <;> rfl
    rw [hE, hS]
    exact h oid x ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT)

/-- **WS-SX SX60.1**: an object that is neither a thread nor a context is
where it was (`Kernel.bindInitialContextOnCore_objects_of_other`). -/
theorem bindInitialContextOnCore_getCNode? (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt) (k : SeLe4n.ObjId) (cn : CNode)
    (h : (bindInitialContextOnCore st tid scId).getCNode? k = some cn) :
    st.getCNode? k = some cn := by
  have hO := (SystemState.getCNode?_eq_some_iff _ _ _).mp h
  rcases bindInitialContextOnCore_objects_cases st tid scId hInv k _ hO with
    e | ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩
  · exact (SystemState.getCNode?_eq_some_iff _ _ _).mpr e
  · cases e
  · cases e

theorem bindInitialContextOnCore_capTargetKindBacked (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt) (h : capTargetKindBacked st) :
    capTargetKindBacked (bindInitialContextOnCore st tid scId) := by
  intro oid o slot c hO hc
  have hS : (bindInitialContextOnCore st tid scId).slotCapAt ⟨oid, slot⟩ = some c := by
    rw [SystemState.slotCapAt_of_object hO]; exact hc
  rw [bindInitialContextOnCore_slotCapAt st tid scId hInv] at hS
  refine capTargetKindBackedAt_mono (fun rid hR => ?_) _ (h.slotCapAt hS)
  unfold SystemState.getReply? at hR ⊢
  cases e : st.objects[rid.toObjId]? with
  | none => rw [e] at hR; exact absurd rfl hR
  | some o0 =>
    cases o0 with
    | reply r =>
      rw [bindInitialContextOnCore_objects_of_other st tid scId hInv _ _
        (fun _ h => by cases h) (fun _ h => by cases h) e]; simp
    | _ => rw [e] at hR; exact absurd rfl hR

theorem bindInitialContextOnCore_cnodeCapGeometry (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt) (h : cnodeCapGeometry st) :
    cnodeCapGeometry (bindInitialContextOnCore st tid scId) := by
  intro oid o slot c hO hc
  have hS : (bindInitialContextOnCore st tid scId).slotCapAt ⟨oid, slot⟩ = some c := by
    rw [SystemState.slotCapAt_of_object hO]; exact hc
  rw [bindInitialContextOnCore_slotCapAt st tid scId hInv] at hS
  exact cnodeCapGeometryAt_mono (fun k cn' hC =>
    ⟨cn', bindInitialContextOnCore_getCNode? st tid scId hInv k cn' hC, rfl⟩) _ (h.slotCapAt hS)

theorem bindInitialContextOnCore_runQueueRefined (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt) (h : st.runQueueRefined) :
    (bindInitialContextOnCore st tid scId).runQueueRefined :=
  SystemState.runQueueRefined_of_frame (bindInitialContextOnCore_runLinkOn st tid scId hInv)
    (by rw [bindInitialContextOnCore_scheduler]) (by rw [bindInitialContextOnCore_scheduler]) h

theorem bindInitialContextOnCore_stateMono (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt) :
    SystemState.StateMono st (bindInitialContextOnCore st tid scId) :=
  SystemState.StateMono.of_map (f := boundAt tid scId)
    (bindInitialContextOnCore_getTcb? st tid scId hInv)
    (fun t x => by unfold boundAt; split <;> exact ⟨id, id, rfl⟩)

theorem bindInitialContextOnCore_currentDequeuedUnique (st : SystemState)
    (tid : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt)
    (h : st.currentDequeuedUnique) : (bindInitialContextOnCore st tid scId).currentDequeuedUnique :=
  SystemState.currentDequeuedUniqueExcept_of_eq (by rw [bindInitialContextOnCore_scheduler])
    (bindInitialContextOnCore_runLinkOn st tid scId hInv)
    (bindInitialContextOnCore_stateMono st tid scId hInv) h

/-- **WS-BP BP7.11**: the boot error for a named thread the boot cannot start. -/
def unstartableInitialThreadBootError : String :=
  "boot: a designated initial thread is not a stored, inactive, unqueued thread " ++
  "with a positive time slice on a stored, unbound scheduling context (WS-BP BP7.11, " ++
  "WS-SX SX60.1)"

/-- **WS-SX SX60.1**: the bind moves nothing a start asks of a thread: its
state, its time slice, its queues and the current slots. -/
theorem initialThreadStartable_bind (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt) (t : SeLe4n.ThreadId) :
    initialThreadStartable (bindInitialContextOnCore st tid scId) t = initialThreadStartable st t := by
  unfold initialThreadStartable runningOnSomeCore
  rw [bindInitialContextOnCore_runnableOnSomeCore st tid scId hInv,
    bindInitialContextOnCore_scheduler, bindInitialContextOnCore_getTcb? st tid scId hInv]
  cases st.getTcb? t with
  | none => rfl
  | some x => simp only [Option.map, boundAt]; split <;> rfl

/-- **WS-SX SX60.1**: may the boot start `it`?  Its context may be bound to it
(`initialContextBindable`), and the thread may be started
(`initialThreadStartable`).  Both questions are asked of the state before the
bind, which moves nothing the start asks (`initialThreadStartable_bind`), so the
check builds no bound copy of the state. -/
def initialThreadAdmitted (st : SystemState) (it : InitialThread) : Bool :=
  initialContextBindable st it.thread it.context && initialThreadStartable st it.thread

/-- **WS-SX SX60.1**: an admitted thread, once bound, may be started. -/
theorem initialThreadAdmitted_startable_bound {st : SystemState} {it : InitialThread}
    (hInv : st.objects.invExt) (h : initialThreadAdmitted st it = true) :
    initialThreadStartable (bindInitialContextOnCore st it.thread it.context) it.thread = true := by
  rw [initialThreadStartable_bind _ _ _ hInv]
  exact ((Bool.and_eq_true _ _).mp h).2

/-- **WS-BP BP7.11**: start each named thread in order, refusing the boot at the
first that `initialThreadAdmitted` does not admit. -/
def startInitialThreads : List InitialThread → IntermediateState →
    Except String IntermediateState
  | [], ist => .ok ist
  | it :: rest, ist =>
      if initialThreadAdmitted ist.state it then
        startInitialThreads rest (startInitialThread ist it)
      else
        .error unstartableInitialThreadBootError

/-- **WS-BP BP7.11**: the boot's started stage over a declared core list — the
idle-storing boot, then the configuration's named threads started, then
(WS-ZA ZA5.4) the configuration's capabilities linked into the derivation tree
(`linkBootCapabilities`), with (WS-ZA ZA6.32) the board's interrupt nodes
installed before the linking (`installIrqNodes`, seL4's `init_irqs` creating
`intStateIRQNode`), at ids no configured object holds (`irqNodeIdsReserved`, a
`wellFormed` conjunct; `bootFromPlatformCheckedStartedFor_irqNodesFresh`), and
(WS-SX SX5.3) the root task's IPC buffer built after them (`installRootServer`,
seL4's `create_ipcbuf_frame_cap` and `create_it_pt_cap`), and (WS-UC UC8) its
untyped capabilities set full before the linking (`markBootUntypedsFull`, seL4's
`MAX_FREE_INDEX`), so the first retype through each resets it. -/
def bootFromPlatformCheckedStartedFor
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig) :
    Except String IntermediateState :=
  (bootFromPlatformCheckedWithIdleThreadsFor cores config).bind fun base =>
    (startInitialThreads config.initialThreads base).map fun started =>
      linkBootCapabilities config (markBootUntypedsFull config
        (installRootServer config (installIrqNodes (irqNodeLineCount config) started)))

-- ============================================================================
-- §2  The stage's shape
-- ============================================================================

/-- **WS-BP BP7.11**: a property every start keeps is a property of the stage. -/
theorem startInitialThreads_induct (P : IntermediateState → Prop)
    (hStep : ∀ ist it, initialThreadAdmitted ist.state it = true → P ist →
      P (startInitialThread ist it)) :
    ∀ (L : List InitialThread) (ist ist' : IntermediateState),
      startInitialThreads L ist = .ok ist' → P ist → P ist' := by
  intro L
  induction L with
  | nil => intro ist ist' h hP; cases h; exact hP
  | cons it rest ih =>
    intro ist ist' h hP
    unfold startInitialThreads at h
    split at h
    · exact ih _ _ h (hStep ist it (by assumption) hP)
    · cases h

/-- **WS-SX SX60.1**: a property the bind and the unbound start each keep is a
property of the stage. -/
theorem startInitialThreads_induct₂ (P : IntermediateState → Prop)
    (hBind : ∀ ist tid scId, initialContextBindable ist.state tid scId = true → P ist →
      P (bindInitialContext ist tid scId))
    (hStart : ∀ ist tid, initialThreadStartable ist.state tid = true → P ist →
      P (startInitialThreadUnbound ist tid)) :
    ∀ (L : List InitialThread) (ist ist' : IntermediateState),
      startInitialThreads L ist = .ok ist' → P ist → P ist' :=
  startInitialThreads_induct P fun ist it hA hP => by
    exact hStart _ it.thread (initialThreadAdmitted_startable_bound ist.hAllTables.objects.1 hA)
      (hBind ist it.thread it.context ((Bool.and_eq_true _ _).mp hA).1 hP)

/-- **WS-BP BP7.11**: with no named thread the stage is the idle boot with the
interrupt nodes installed and its capabilities linked. -/
theorem bootFromPlatformCheckedStartedFor_of_nil
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (h : config.initialThreads = []) :
    bootFromPlatformCheckedStartedFor cores config =
      (bootFromPlatformCheckedWithIdleThreadsFor cores config).map fun base =>
        linkBootCapabilities config (markBootUntypedsFull config
          (installRootServer config (installIrqNodes (irqNodeLineCount config) base))) := by
  unfold bootFromPlatformCheckedStartedFor
  rw [h]
  cases bootFromPlatformCheckedWithIdleThreadsFor cores config <;> rfl

/-- **WS-BP BP7.11**: the stage rejects everything the checked boot rejects. -/
theorem bootFromPlatformCheckedStartedFor_rejects_invalid
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig) (e : String)
    (h : bootFromPlatformChecked config = .error e) :
    bootFromPlatformCheckedStartedFor cores config = .error e := by
  unfold bootFromPlatformCheckedStartedFor
  rw [bootFromPlatformCheckedWithIdleThreadsFor_rejects_invalid cores config e h]
  rfl

/-- **WS-BP BP7.11**: after a successful idle boot, the stage is the starts, the
node install and the linking — stated over variables, so a concrete
configuration rewrites with it instead of unfolding the bind against its own
boot state. -/
theorem bootFromPlatformCheckedStartedFor_of_idle
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (base : IntermediateState)
    (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok base) :
    bootFromPlatformCheckedStartedFor cores config =
      (startInitialThreads config.initialThreads base).map fun started =>
        linkBootCapabilities config (markBootUntypedsFull config
          (installRootServer config (installIrqNodes (irqNodeLineCount config) started))) := by
  unfold bootFromPlatformCheckedStartedFor
  rw [h]
  rfl

/-- **WS-BP BP7.11**: a successful stage is a successful idle boot followed by a
successful start of every named thread, the interrupt nodes then installed and
its capabilities linked. -/
theorem bootFromPlatformCheckedStartedFor_ok
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    ∃ base started, bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok base ∧
      startInitialThreads config.initialThreads base = .ok started ∧
      ist = linkBootCapabilities config (markBootUntypedsFull config
        (installRootServer config (installIrqNodes (irqNodeLineCount config) started))) := by
  unfold bootFromPlatformCheckedStartedFor at h
  cases hB : bootFromPlatformCheckedWithIdleThreadsFor cores config with
  | error e => rw [hB] at h; cases h
  | ok base =>
    rw [hB] at h
    change Except.map _ (startInitialThreads config.initialThreads base) = _ at h
    cases hS : startInitialThreads config.initialThreads base with
    | error e => rw [hS] at h; cases h
    | ok started =>
      rw [hS] at h
      cases h
      exact ⟨base, started, rfl, hS, rfl⟩

/-- **The starts store no object where the idle boot stored none**: each
writes only at a key that held a thread. -/
theorem startInitialThreads_objects_none (L : List InitialThread)
    (ist ist' : IntermediateState) (h : startInitialThreads L ist = .ok ist')
    (k : SeLe4n.ObjId) (hk : ist.state.objects[k]? = none) : ist'.state.objects[k]? = none :=
  startInitialThreads_induct₂ (fun i => i.state.objects[k]? = none)
    (fun i tid scId _ hP => bindInitialContextOnCore_objects_none i.state tid scId
      i.hAllTables.objects.1 k hP)
    (fun i tid _ hP => by
      cases hO : (startInitialThreadOnCore i.state tid).objects[k]? with
      | none => exact hO
      | some obj =>
        exfalso
        rcases startInitialThreadOnCore_objects_cases i.state tid i.hAllTables.objects.1 k obj hO
          with e | ⟨t, -, e, -⟩
        · rw [hP] at e; cases e
        · rw [hP] at e; cases e)
    L ist ist' h hk

/-- **WS-ZA ZA6.32: the started state leaves every interrupt node's id free**:
the configuration places no object there (`irqNodeIdsReserved`, a `wellFormed`
conjunct), no idle thread's slot is one, and the starts store only at a thread. -/
theorem bootFromPlatformCheckedStartedFor_irqNodesFresh
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (base started : IntermediateState)
    (hBase : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok base)
    (hStart : startInitialThreads config.initialThreads base = .ok started) :
    irqNodesFresh (irqNodeLineCount config) started.state = true := by
  unfold irqNodesFresh
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨by unfold irqNodeLineCount; omega, ?_⟩
  intro l hl
  have hl' : l < InterruptLineSet.capacity := by
    have := List.mem_range.mp hl; unfold irqNodeLineCount at this; omega
  show (started.state.objects[irqNodeId l]?).isNone = true
  rw [startInitialThreads_objects_none _ _ _ hStart _
    (bootFromPlatformCheckedWithIdleThreadsFor_irqNode_none cores config base hBase hl')]
  rfl

-- ============================================================================
-- §3  The bundle
-- ============================================================================

/-- WS-ZA ZA5.4 part 27: overwriting a TCB with one of the same
bound-notification code keeps every slot's binding codes. -/
theorem sameNotificationBindings_insert_tcb (st : SystemState) (hInv : st.objects.invExt)
    {k : SeLe4n.ObjId} {t t' : TCB} (hOld : st.objects[k]? = some (.tcb t))
    (hc : t'.boundNotificationCode = t.boundNotificationCode) :
    sameNotificationBindings st { st with objects := st.objects.insert k (.tcb t') } := by
  intro j
  by_cases h : k = j
  · subst h
    show notificationBindingCodes (st.objects.insert k _)[k]? = _
    rw [ObjectStore.getElem?_insert_self _ _ _ hInv, hOld]
    simp only [notificationBindingCodes, KernelObject.bindingCodes, hc]
  · show notificationBindingCodes (st.objects.insert k _)[j]? = _
    rw [ObjectStore.getElem?_insert_ne _ _ (Ne.symm h) hInv]

/-- WS-ZA ZA5.4 part 27: the start keeps every slot's notification-binding
codes — it writes the thread's state, its IPC state and its run links. -/
theorem startInitialThreadOnCore_sameNotificationBindings (st : SystemState)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    sameNotificationBindings st (startInitialThreadOnCore st tid) := by
  have hU : sameNotificationBindings st
      (st.updateTcb tid fun t => { t with threadState := .Ready }) := by
    cases hT : st.getTcb? tid with
    | none => rw [SystemState.updateTcb_eq_self_of_none hT]; exact .refl _
    | some t =>
      rw [SystemState.updateTcb_eq_of_some hT]
      exact sameNotificationBindings_insert_tcb st hInv (t' := { t with threadState := .Ready })
        ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) rfl
  have hInv1 := SystemState.updateTcb_preserves_objects_invExt st tid
    (fun t => { t with threadState := .Ready }) hInv
  unfold startInitialThreadOnCore enqueueRunnableOnCore
  generalize st.updateTcb tid (fun t => { t with threadState := .Ready }) = s1 at hU hInv1
  split
  · rename_i tcb h _
    split
    · exact hU
    · refine hU.trans ((sameNotificationBindings_insert_tcb s1 hInv1
        (t' := tcb.setIpcState .ready) ((SystemState.getTcb?_eq_some_iff _ _ _).mp h) rfl).trans
        (.of_objectsAgreeOffRunLinks (SystemState.runEnqueueAdmitted_objectsAgreeOffRunLinks _ _ _ _)))
  · exact hU

/-- **WS-SX SX5.3: a start keeps every object's mapping facts**: it rewrites one
thread off its run links, keeping its space slots, and moves no root and no
frame. -/
theorem startInitialThreadOnCore_mappingFactsKept (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) : st.mappingFactsKept (startInitialThreadOnCore st tid) := by
  intro k
  cases hA : (startInitialThreadOnCore st tid).objects[k]? with
  | none =>
    left
    cases hB : st.objects[k]? with
    | none => rfl
    | some o => exact absurd hA (startInitialThreadOnCore_objects_ne_none st tid hInv k (by rw [hB]; simp))
  | some obj =>
    rcases startInitialThreadOnCore_objects_cases st tid hInv k obj hA with hB | ⟨t, t', hT, rfl, hw⟩
    · exact .inl hB.symm
    · refine .inr ⟨_, _, hT, rfl, rfl, by simp [KernelObject.objectType], ?_, rfl⟩
      have hc : t'.spaceCells = t.spaceCells ∧ t'.spaceLinks = t.spaceLinks := by
        rcases hw with hw | hw | hw <;>
        exact ⟨TCB.proj_eq_of_withoutRunLinks_eq TCB.spaceCells hw,
          TCB.proj_eq_of_withoutRunLinks_eq TCB.spaceLinks hw⟩
      simp only [KernelObject.tcbSlots, hc.1, hc.2]

/-- **WS-SX SX60.1: an unbound start keeps the binding reciprocity**: it moves
one thread's state, IPC state and run links, never its binding. -/
theorem startInitialThreadOnCore_schedContextBindingConsistent (st : SystemState)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) (h : schedContextBindingConsistent st) :
    schedContextBindingConsistent (startInitialThreadOnCore st tid) :=
  schedContextBindingConsistent_of_bindingKept
    (startInitialThreadOnCore_objects_ne_none st tid hInv)
    (fun k o hO => by
      rcases startInitialThreadOnCore_objects_cases st tid hInv k o hO with hB | ⟨t, t', hT, rfl, he⟩
      · exact .inl hB
      · refine .inr (.inl ⟨t, t', hT, rfl, ?_⟩)
        rcases he with he | he | he <;>
        exact TCB.proj_eq_of_withoutRunLinks_eq TCB.schedContextBinding he) h

/-- **WS-BP BP7.11**: **a start keeps the boot shape.**  The written TCB was
boot-shaped and the start moves only its flag and its IPC state to `.ready`;
nothing else in the object store moves, so the ASID table, the untypeds and
the quiescent fields are as they were; the scheduler gains one run-queue
member; and the boot core's queue stays boot-sound
(`Kernel.startInitialThreadOnCore_preserves_runQueueBootSound`). -/
theorem startInitialThread_preserves_bootStartShape (ist : IntermediateState)
    (tid : SeLe4n.ThreadId) (hStart : initialThreadStartable ist.state tid = true)
    (h : bootStartShape ist) : bootStartShape (startInitialThreadUnbound ist tid) := by
  have hInv := ist.hAllTables.objects.1
  obtain ⟨hShape, hFields, hAsid, hUntyped, ⟨rq, re, rp, hSch⟩, hRun, hQueue, hBindings,
    hMaps, hSCB⟩ := h
  have hFrame := startInitialThreadOnCore_frame ist.state tid
  refine ⟨?_, ?_, ?_, ?_, ?_, startInitialThreadOnCore_runQueueRefined ist.state tid hInv hRun, ?_,
    .of_codes (startInitialThreadOnCore_sameNotificationBindings ist.state tid hInv) hBindings,
    SystemState.liveMappingsRecorded.of_mappingFactsKept
      (startInitialThreadOnCore_mappingFactsKept ist.state tid hInv)
      (.of_pools_eq (startInitialThreadOnCore_asidPools ist.state tid)
        (SystemState.asidPoolView_congr (startInitialThreadOnCore_asidPools ist.state tid)
          (startInitialThreadOnCore_asidPoolAt? ist.state tid hInv))) hMaps,
    startInitialThreadOnCore_schedContextBindingConsistent ist.state tid hInv hSCB⟩
  · have hStep := startInitialThreadOnCore_objectsRunStep ist.state tid hInv hRun
      (fun x hx => ((hShape _ _ hx).1.2.2.2.1 x rfl).2.1)
    intro oid obj hObj
    rcases startInitialThreadOnCore_objects_cases ist.state tid hInv oid obj hObj with
      hB | ⟨t, t', hT, rfl, he⟩
    · exact hShape oid obj hB
    · obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, -, -⟩, -, hC⟩ := hShape oid _ hT
      refine ⟨⟨fun _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e),
        fun x hx => ?_, fun _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e),
        fun _ e => (by cases e), fun _ e => (by cases e)⟩,
        fun _ e => (by cases e), fun x hx => ?_⟩ <;> cases hx
      rotate_left
      · rcases he with he | he | he <;>
        exact (TCB.proj_eq_of_withoutRunLinks_eq TCB.spaceLinksClear he).trans (hC t rfl)
      obtain ⟨t1, t2, t7, t8, t9, tP, t12⟩ := h4 t rfl
      -- the pair: a run step keeps it with the run core, or leaves an
      -- unqueued thread holding none
      have hPair : SeLe4n.Kernel.Concurrency.numCores ≤ t'.runCoreCode →
          t'.waitPrev = none ∧ t'.waitNext = none := fun hq => by
        rcases hStep oid t' t hObj hT with ⟨hP, hN, hC⟩ | ⟨-, h0⟩
        · obtain ⟨e1, e2⟩ := tP (hC ▸ hq)
          exact ⟨by simpa only [TCB.waitPrev, TCB.waitPrevCode, hP] using e1,
            by simpa only [TCB.waitNext, TCB.waitNextCode, hN] using e2⟩
        · obtain ⟨e1, e2⟩ := h0 hq
          exact ⟨by simp [TCB.waitPrev, TCB.waitPrevCode, e1],
            by simp [TCB.waitNext, TCB.waitNextCode, e2]⟩
      -- The start writes the thread's state, its IPC state (to `.ready`) and
      -- its run-queue links; every shape field reads past all three.
      rcases he with he | he | he <;>
      exact ⟨(TCB.proj_eq_of_withoutRunLinks_eq TCB.pendingMessage he).trans t1,
        (TCB.proj_eq_of_withoutRunLinks_eq TCB.ipcState he).trans (by first | exact t2 | rfl),
        fun s o hb => t7 s o ((TCB.proj_eq_of_withoutRunLinks_eq TCB.schedContextBinding he).symm.trans hb),
        (TCB.proj_eq_of_withoutRunLinks_eq TCB.replyObject he).trans t8,
        (TCB.proj_eq_of_withoutRunLinks_eq TCB.pendingReceiveReply he).trans t9,
        hPair,
        bootSpaceSlotCapsSafe_of_cells_eq (TCB.proj_eq_of_withoutRunLinks_eq TCB.spaceCells he)
          t12.1, (TCB.proj_eq_of_withoutRunLinks_eq TCB.yieldToCode he).trans t12.2.1,
          (TCB.proj_eq_of_withoutRunLinks_eq TCB.pendingFault he).trans t12.2.2⟩
  · show bootQuiescentFields (startInitialThreadOnCore ist.state tid)
    rw [hFrame]; exact hFields
  · show Architecture.asidBindingsConsistent (startInitialThreadOnCore ist.state tid)
    refine asidShape_of_rootsKept (startInitialThreadOnCore_asidLookup ist.state tid hInv)
      (fun oid root hRoot => startInitialThreadOnCore_objects_of_nonTcb _ _ hInv _ _
        (fun t hc => by cases hc) hRoot) (fun oid root hRoot => ?_) hAsid
    rcases startInitialThreadOnCore_objects_cases ist.state tid hInv oid _ hRoot with
      hB | ⟨_, _, _, hc, _⟩
    · exact hB
    · cases hc
  · show Kernel.untypedRegionsDisjoint (startInitialThreadOnCore ist.state tid)
    refine untypedRegionsDisjoint_of_untyped_subset hUntyped (by rw [hFrame]) ?_
    intro oid ut hObj
    rcases startInitialThreadOnCore_objects_cases ist.state tid hInv oid _ hObj with
      hB | ⟨_, _, _, hc, _⟩
    · exact hB
    · cases hc
  · obtain ⟨rq', re', rp', hrq'⟩ :=
      startInitialThreadOnCore_scheduler_runQueueOnly ist.state tid
    refine ⟨rq', re', rp', ?_⟩
    show (startInitialThreadOnCore ist.state tid).scheduler = _
    rw [hrq', hSch]
  · exact startInitialThreadOnCore_preserves_runQueueBootSound hStart hInv hRun bootCoreId hQueue

/-- **WS-SX SX60.1**: a thread the bind writes holds `scId`, bound. -/
theorem boundToInitialContext_binding (scId : SeLe4n.SchedContextId) (t : TCB)
    (h : scId.word ≠ 0) : (boundToInitialContext scId t).schedContextBinding = .bound scId := by
  show SchedContextBinding.ofCodes scId.word 0 = _
  unfold SchedContextBinding.ofCodes
  simp [h]

/-- **WS-SX SX60.1**: the contexts after the bind: `scId` configured for `tid`,
every other unchanged. -/
theorem bindInitialContextOnCore_getSchedContext? (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt) (s : SeLe4n.SchedContextId) :
    (bindInitialContextOnCore st tid scId).getSchedContext? s =
      if s = scId then (st.getSchedContext? s).map
        (initialContextOf st.scheduler.configDefaultTimeSlice st.machine.timer tid)
      else st.getSchedContext? s := by
  have hInv1 := SystemState.updateSchedContext_preserves_objects_invExt st scId
    (initialContextOf st.scheduler.configDefaultTimeSlice st.machine.timer tid) hInv
  show ((st.updateSchedContext scId _).updateTcb tid _).getSchedContext? s = _
  rw [SystemState.updateTcb_getSchedContext? _ _ _ hInv1]
  split
  · subst s; exact SystemState.updateSchedContext_getSchedContext?_self _ _ _ hInv
  · exact SystemState.updateSchedContext_getSchedContext?_ne _ _ _ hInv _
      (fun h => ‹¬ s = scId› (SeLe4n.SchedContextId.toObjId_injective _ _ h).symm)

/-- **WS-SX SX60.1**: a reading of an object that cannot tell a thread from its
bound copy, nor one context from another, reads the same after the bind. -/
theorem bindInitialContextOnCore_reader {α : Type} (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt) (F : Option KernelObject → α)
    (hT : ∀ t, F (some (.tcb (boundToInitialContext scId t))) = F (some (.tcb t)))
    (hS : ∀ a b, F (some (.schedContext a)) = F (some (.schedContext b))) (k : SeLe4n.ObjId) :
    F ((bindInitialContextOnCore st tid scId).objects[k]?) = F (st.objects[k]?) := by
  cases hO : (bindInitialContextOnCore st tid scId).objects[k]? with
  | none =>
    cases hP : st.objects[k]? with
    | none => rfl
    | some o =>
      exact absurd hO (bindInitialContextOnCore_objects_ne_none st tid scId hInv k
        (by rw [hP]; simp))
  | some o =>
    rcases bindInitialContextOnCore_objects_cases st tid scId hInv k o hO with
      e | ⟨t, _, e, rfl⟩ | ⟨sc, _, e, rfl⟩
    · rw [e]
    · rw [e]; exact hT t
    · rw [e]; exact hS _ _

theorem bindInitialContextOnCore_asidPoolAt? (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt) (oid : SeLe4n.ObjId) :
    (bindInitialContextOnCore st tid scId).asidPoolAt? oid = st.asidPoolAt? oid := by
  unfold SystemState.asidPoolAt?
  exact bindInitialContextOnCore_reader st tid scId hInv
    (fun o => match o with | some (.asidPool p) => some p | _ => none) (fun _ => rfl) (fun _ _ => rfl) oid

theorem bindInitialContextOnCore_asidLookup (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt) :
    (bindInitialContextOnCore st tid scId).asidLookup = st.asidLookup :=
  SystemState.asidLookup_congr (SystemState.asidPoolView_congr
    (bindInitialContextOnCore_asidPools st tid scId)
    (bindInitialContextOnCore_asidPoolAt? st tid scId hInv))

/-- **WS-SX SX60.1**: the bind keeps every object's mapping facts. -/
theorem bindInitialContextOnCore_mappingFactsKept (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt) :
    st.mappingFactsKept (bindInitialContextOnCore st tid scId) := fun oid => by
  cases hO : (bindInitialContextOnCore st tid scId).objects[oid]? with
  | none =>
    left
    cases hP : st.objects[oid]? with
    | none => rfl
    | some o =>
      exact absurd hO (bindInitialContextOnCore_objects_ne_none st tid scId hInv oid
        (by rw [hP]; simp))
  | some o =>
    rcases bindInitialContextOnCore_objects_cases st tid scId hInv oid o hO with
      e | ⟨t, _, e, rfl⟩ | ⟨sc, _, e, rfl⟩
    · exact .inl e.symm
    · exact .inr ⟨_, _, e, rfl, rfl, by simp [KernelObject.objectType], rfl, rfl⟩
    · exact .inr ⟨_, _, e, rfl, rfl, by simp [KernelObject.objectType], rfl, rfl⟩

/-- **WS-SX SX60.1: the bind writes both ends of one binding pair**: the thread
and the context, each bound to nothing before, now name each other. -/
theorem bindInitialContextOnCore_schedContextBindingConsistent (st : SystemState)
    (tid : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt)
    {sc₀ : SchedContext} {t₀ : TCB}
    (hSc : st.getSchedContext? scId = some sc₀) (hScU : sc₀.boundThread = none)
    (hT : st.getTcb? tid = some t₀) (hTU : t₀.schedContextBinding = .unbound)
    (hScNz : scId.word ≠ 0) (hTNz : tid.word ≠ 0) (hSlice : 0 < st.scheduler.configDefaultTimeSlice.toNat)
    (h : schedContextBindingConsistent st) :
    schedContextBindingConsistent (bindInitialContextOnCore st tid scId) := by
  have hNew := (initialContextOf_shape st.scheduler.configDefaultTimeSlice st.machine.timer tid sc₀
    hSlice hTNz).2.2.1
  have hScNew : (bindInitialContextOnCore st tid scId).getSchedContext? scId =
      some (initialContextOf st.scheduler.configDefaultTimeSlice st.machine.timer tid sc₀) := by
    rw [bindInitialContextOnCore_getSchedContext? st tid scId hInv, hSc]; simp
  constructor
  · intro t tcb' hO s hB
    have hG := bindInitialContextOnCore_getTcb? st tid scId hInv t
    rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr hO] at hG
    cases hPre : st.getTcb? t with
    | none => rw [hPre] at hG; cases hG
    | some tcb =>
      rw [hPre] at hG
      simp only [Option.map, Option.some.injEq] at hG
      by_cases hE : t = tid
      · subst hE
        rw [hT] at hPre; cases hPre
        simp only [boundAt, ↓reduceIte] at hG
        rw [hG, boundToInitialContext_binding _ _ hScNz] at hB
        cases hB
        exact ⟨_, (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hScNew, hNew⟩
      · simp only [boundAt, hE, ↓reduceIte] at hG
        subst hG
        obtain ⟨sc, hS, hBT⟩ := h.1 _ _ ((SystemState.getTcb?_eq_some_iff _ _ _).mp hPre) s hB
        have hNe : s ≠ scId := fun e => by
          subst e
          rw [(SystemState.getSchedContext?_eq_some_iff _ _ _).mpr hS] at hSc
          cases hSc; rw [hScU] at hBT; cases hBT
        refine ⟨sc, (SystemState.getSchedContext?_eq_some_iff _ _ _).mp ?_, hBT⟩
        rw [bindInitialContextOnCore_getSchedContext? st tid scId hInv, ite_eq_right hNe]
        exact (SystemState.getSchedContext?_eq_some_iff _ _ _).mpr hS
  · intro s sc' hO t hBT
    have hG := bindInitialContextOnCore_getSchedContext? st tid scId hInv s
    rw [(SystemState.getSchedContext?_eq_some_iff _ _ _).mpr hO] at hG
    by_cases hE : s = scId
    · subst hE
      simp only [↓reduceIte, hSc] at hG
      simp only [Option.map, Option.some.injEq] at hG
      rw [hG, hNew] at hBT; cases hBT
      refine ⟨boundToInitialContext s t₀, (SystemState.getTcb?_eq_some_iff _ _ _).mp ?_,
        .inl (boundToInitialContext_binding _ _ hScNz)⟩
      rw [bindInitialContextOnCore_getTcb? st _ s hInv, hT]
      simp [boundAt]
    · rw [ite_eq_right hE] at hG
      obtain ⟨tcb, hTc, hB⟩ := h.2 s sc' ((SystemState.getSchedContext?_eq_some_iff _ _ _).mp hG.symm) t hBT
      have hNe : t ≠ tid := fun e => by
        subst e
        rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr hTc] at hT
        cases hT
        rcases hB with hB | ⟨o, hB⟩ <;> rw [hTU] at hB <;> cases hB
      refine ⟨tcb, (SystemState.getTcb?_eq_some_iff _ _ _).mp ?_, hB⟩
      rw [bindInitialContextOnCore_getTcb? st tid scId hInv,
        (SystemState.getTcb?_eq_some_iff _ _ _).mpr hTc]
      simp [boundAt, hNe]

/-- **WS-SX SX60.1**: **a bind keeps the boot shape.**  The thread keeps every
field the shape reads but its binding, now bound rather than lent; the context
is configured with its whole budget (`initialContextOf_shape`); nothing else in
the object store moves, and the two ends of the new binding name each other. -/
theorem bindInitialContext_preserves_bootStartShape (ist : IntermediateState)
    (tid : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId)
    (hBind : initialContextBindable ist.state tid scId = true)
    (h : bootStartShape ist) : bootStartShape (bindInitialContext ist tid scId) := by
  have hInv := ist.hAllTables.objects.1
  obtain ⟨hShape, hFields, hAsid, hUntyped, ⟨rq, re, rp, hSch⟩, hRun, ⟨hNodup, hQ⟩, hBindings,
    hMaps, hSCB⟩ := h
  unfold initialContextBindable at hBind
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hBind
  obtain ⟨⟨⟨⟨hScNz, hTNz⟩, hSlice⟩, hScM⟩, hTM⟩ := hBind
  have hScNz' : scId.word ≠ 0 := fun e => hScNz (by simp [SeLe4n.SchedContextId.val, e])
  obtain ⟨sc₀, hSc₀, hScU⟩ : ∃ sc, ist.state.getSchedContext? scId = some sc ∧
      sc.boundThread = none := by
    revert hScM; cases ist.state.getSchedContext? scId with
    | none => intro hh; cases hh
    | some sc =>
      intro hh
      refine ⟨sc, rfl, ?_⟩
      have h0 : sc.boundThreadCode = 0 := by simpa using hh
      simp [SchedContext.boundThread, SeLe4n.ThreadId.ofLinkCode, h0]
  obtain ⟨t₀, hT₀, hTU⟩ : ∃ t, ist.state.getTcb? tid = some t ∧
      t.schedContextBinding = .unbound := by
    revert hTM; cases ist.state.getTcb? tid with
    | none => intro hh; cases hh
    | some t =>
      intro hh
      exact ⟨t, rfl, (SchedContextBinding.ofCodes_eq_unbound_iff _ _).mpr (by simpa using hh)⟩
  have hFrame := bindInitialContextOnCore_frame ist.state tid scId
  have hSchB := bindInitialContextOnCore_scheduler ist.state tid scId
  have hSlot := bindInitialContextOnCore_asidPools ist.state tid scId
  refine ⟨fun oid obj hObj => ?_, ?_, ?_, ?_, ⟨rq, re, rp, hSchB.trans hSch⟩,
    bindInitialContextOnCore_runQueueRefined ist.state tid scId hInv hRun,
    ⟨by rw [bindInitialContext_state, hSchB]; exact hNodup, fun t hm => ?_⟩,
    notificationBindingReciprocal.of_codes (fun k => bindInitialContextOnCore_reader ist.state tid
      scId hInv notificationBindingCodes (fun _ => rfl) (fun _ _ => rfl) k) hBindings,
    SystemState.liveMappingsRecorded.of_mappingFactsKept
      (bindInitialContextOnCore_mappingFactsKept ist.state tid scId hInv)
      (.of_pools_eq hSlot (SystemState.asidPoolView_congr hSlot
        (bindInitialContextOnCore_asidPoolAt? ist.state tid scId hInv))) hMaps,
    bindInitialContextOnCore_schedContextBindingConsistent ist.state tid scId hInv hSc₀ hScU hT₀
      hTU hScNz' hTNz hSlice hSCB⟩
  · rcases bindInitialContextOnCore_objects_cases ist.state tid scId hInv oid obj hObj with
      e | ⟨t, -, e, rfl⟩ | ⟨sc, -, e, rfl⟩
    · exact hShape oid obj e
    · obtain ⟨⟨-, -, -, h4, -, -, -, -, -⟩, hL⟩ := hShape oid _ e
      obtain ⟨t1, t2, -, t8, t9, tP, t12⟩ := h4 t rfl
      refine ⟨⟨fun _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e),
        fun x hx => ?_, fun _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e),
        fun _ e => (by cases e), fun _ e => (by cases e)⟩,
        fun _ e => (by cases e), fun x hx => ?_⟩ <;> cases hx
      · refine ⟨t1, t2, fun s o hb => ?_, t8, t9, tP, t12⟩
        rw [boundToInitialContext_binding _ _ hScNz'] at hb; cases hb
      · exact hL.2 t rfl
    · obtain ⟨⟨-, -, -, -, -, h6, -, -, -⟩, -⟩ := hShape oid _ e
      obtain ⟨-, -, r1, r2, r3, r4, r5⟩ := h6 sc rfl
      obtain ⟨w, b, -, e1, e2, e3, e4, e5⟩ := initialContextOf_shape
        ist.state.scheduler.configDefaultTimeSlice ist.state.machine.timer tid sc hSlice hTNz
      exact ⟨⟨fun _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e),
        fun _ e => (by cases e), fun _ e => (by cases e),
        fun x hx => by cases hx; exact ⟨w, .inr b, e1.trans r1, e2, e3.trans r3, e4.trans r4,
          e5.trans r5⟩,
        fun _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e)⟩,
        fun _ e => (by cases e), fun _ e => (by cases e)⟩
  · show bootQuiescentFields (bindInitialContextOnCore ist.state tid scId)
    rw [hFrame]; exact hFields
  · show Architecture.asidBindingsConsistent (bindInitialContextOnCore ist.state tid scId)
    refine asidShape_of_rootsKept (bindInitialContextOnCore_asidLookup ist.state tid scId hInv)
      (fun oid root hRoot => bindInitialContextOnCore_objects_of_other _ _ _ hInv _ _
        (fun _ e => by cases e) (fun _ e => by cases e) hRoot) (fun oid root hRoot => ?_) hAsid
    rcases bindInitialContextOnCore_objects_cases ist.state tid scId hInv oid _ hRoot with
      e | ⟨_, -, -, e⟩ | ⟨_, -, -, e⟩
    · exact e
    · cases e
    · cases e
  · show Kernel.untypedRegionsDisjoint (bindInitialContextOnCore ist.state tid scId)
    refine untypedRegionsDisjoint_of_untyped_subset hUntyped
      (by rw [bindInitialContextOnCore_cdt]) fun oid ut hObj => ?_
    rcases bindInitialContextOnCore_objects_cases ist.state tid scId hInv oid _ hObj with
      e | ⟨_, -, -, e⟩ | ⟨_, -, -, e⟩
    · exact e
    · cases e
    · cases e
  · change t ∈ (bindInitialContextOnCore ist.state tid scId).scheduler.runQueueOnCore _ at hm
    rw [hSchB] at hm
    obtain ⟨tcb, ht, hpos, hpr⟩ := hQ t hm
    have hG := bindInitialContextOnCore_getTcb? ist.state tid scId hInv t
    rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr ht] at hG
    refine ⟨boundAt tid scId t tcb, (SystemState.getTcb?_eq_some_iff _ _ _).mp hG, ?_, ?_⟩
    · unfold boundAt; split <;> exact hpos
    · rw [bindInitialContext_state, hSchB]; unfold boundAt; split <;> exact hpr

/-- **WS-ZA ZA5.4**: a start writes no capability slot: the thread it writes
keeps its space slots, so a slot holding a capability after it held the same
one before. -/
theorem startInitialThreadOnCore_slotCapAt_of_ne_none (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) (r : SlotRef)
    (h : (startInitialThreadOnCore st tid).slotCapAt r ≠ none) :
    (startInitialThreadOnCore st tid).slotCapAt r = st.slotCapAt r := by
  rw [SystemState.slotCapAt_eq_bind] at h ⊢
  rw [SystemState.slotCapAt_eq_bind]
  cases hO : (startInitialThreadOnCore st tid).objects[r.cnode]? with
  | none => rw [hO] at h; exact absurd rfl h
  | some o =>
    rcases startInitialThreadOnCore_objects_cases st tid hInv r.cnode o hO with
      hB | ⟨t, t', hT, rfl, hw⟩
    · rw [hB]
    · rw [hT]
      have hc : t'.spaceCells = t.spaceCells := by
        rcases hw with hw | hw | hw
        · exact TCB.proj_eq_of_withoutRunLinks_eq TCB.spaceCells hw
        · exact TCB.proj_eq_of_withoutRunLinks_eq TCB.spaceCells hw
        · exact TCB.proj_eq_of_withoutRunLinks_eq TCB.spaceCells hw
      simp only [Option.bind_some, KernelObject.slotCap, TCB.spaceSlotCap, hc]

theorem startInitialThreadOnCore_slotCapAt_ne_none (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) (r : SlotRef)
    (h : (startInitialThreadOnCore st tid).slotCapAt r ≠ none) : st.slotCapAt r ≠ none := by
  rw [← startInitialThreadOnCore_slotCapAt_of_ne_none st tid hInv r h]; exact h

/-- A start keeps the capability tree: it writes a thread and a run queue. -/
theorem startInitialThreadOnCore_cdt (st : SystemState) (tid : SeLe4n.ThreadId) :
    (startInitialThreadOnCore st tid).cdt = st.cdt := by
  unfold startInitialThreadOnCore
  rw [enqueueRunnableOnCore_cdt, SystemState.updateTcb_cdt]

/-- **WS-ZA ZA5.4 part 18**: a start removes no object. -/
theorem startInitialThreadOnCore_objectPresent (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) (k : SeLe4n.ObjId) (h : st.objectPresent k) :
    (startInitialThreadOnCore st tid).objectPresent k :=
  ⟨startInitialThreadOnCore_objects_ne_none st tid hInv k h.1,
    SystemState.irqNodeIssued_of_lines (SystemState.irqSignalLines_of_cdt
      (startInitialThreadOnCore_cdt st tid)) k h.2⟩

/-- **WS-ZA ZA5.4 part 18**: the starts keep every capability naming a live
object: they write no capability slot and remove no object. -/
theorem startInitialThreads_capabilitiesLive (L : List InitialThread)
    (ist ist' : IntermediateState) (h : startInitialThreads L ist = .ok ist')
    (hL : ∀ r o, SystemState.namesAt ist.state.slotCapAt r o → ist.state.objectPresent o) :
    ∀ r o, SystemState.namesAt ist'.state.slotCapAt r o → ist'.state.objectPresent o :=
  startInitialThreads_induct₂
    (fun i => ∀ r o, SystemState.namesAt i.state.slotCapAt r o → i.state.objectPresent o)
    (fun i tid scId _ hP r o hN => by
      have hInv := i.hAllTables.objects.1
      rw [bindInitialContext_state, bindInitialContextOnCore_slotCapAt _ _ _ hInv] at hN
      rw [bindInitialContext_state]
      exact bindInitialContextOnCore_objectPresent i.state tid scId hInv o (hP r o hN))
    (fun i tid _ hP r o hN => by
      have hInv := i.hAllTables.objects.1
      rw [startInitialThreadUnbound_state] at hN ⊢
      rw [SystemState.namesAt_of_eq (startInitialThreadOnCore_slotCapAt_of_ne_none i.state tid
        hInv r (SystemState.namesAt_occupied hN))] at hN
      exact startInitialThreadOnCore_objectPresent i.state tid hInv o (hP r o hN))
    L ist ist' h hL

/-- A start keeps every capability's target kind backed: it writes a thread over
a thread, removes no object and adds no capability. -/
theorem startInitialThreadOnCore_capTargetKindBacked (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) (h : capTargetKindBacked st) :
    capTargetKindBacked (startInitialThreadOnCore st tid) := by
  -- an object that is not a thread is where it was
  have hKeep : ∀ (k : SeLe4n.ObjId) (o : SeLe4n.Model.KernelObject), st.objects[k]? = some o → (∀ t, o ≠ .tcb t) →
      (startInitialThreadOnCore st tid).objects[k]? = some o := by
    intro k o hO hNT
    obtain ⟨o', hO'⟩ := Option.ne_none_iff_exists'.mp
      (startInitialThreadOnCore_objects_ne_none st tid hInv k (by rw [hO]; simp))
    rcases startInitialThreadOnCore_objects_cases st tid hInv k o' hO' with hB | ⟨t, _, hT, _⟩
    · rw [hO', ← hB, hO]
    · rw [hO] at hT; cases hT; exact absurd rfl (hNT t)
  intro oid o slot c hO hc
  have hS : (startInitialThreadOnCore st tid).slotCapAt ⟨oid, slot⟩ = some c := by
    rw [SystemState.slotCapAt_of_object hO]; exact hc
  rw [startInitialThreadOnCore_slotCapAt_of_ne_none st tid hInv ⟨oid, slot⟩
    (by rw [hS]; exact Option.some_ne_none _)] at hS
  refine capTargetKindBackedAt_mono (fun rid hR => ?_) _ (h.slotCapAt hS)
  unfold SystemState.getReply? at hR ⊢
  cases e : st.objects[rid.toObjId]? with
  | none => rw [e] at hR; exact absurd rfl hR
  | some o0 =>
    cases o0 with
    | reply r => rw [hKeep _ _ e (fun _ h => by cases h)]; simp
    | _ => rw [e] at hR; exact absurd rfl hR

/-- The starts keep every capability's target kind backed. -/
theorem startInitialThreads_capTargetKindBacked (L : List InitialThread)
    (ist ist' : IntermediateState) (h : startInitialThreads L ist = .ok ist')
    (hK : capTargetKindBacked ist.state) : capTargetKindBacked ist'.state :=
  startInitialThreads_induct₂ (fun i => capTargetKindBacked i.state)
    (fun i tid scId _ hP => bindInitialContextOnCore_capTargetKindBacked i.state tid scId
      i.hAllTables.objects.1 hP)
    (fun i tid _ hP => by
      show capTargetKindBacked (startInitialThreadUnbound i tid).state
      rw [startInitialThreadUnbound_state]
      exact startInitialThreadOnCore_capTargetKindBacked i.state tid i.hAllTables.objects.1 hP)
    L ist ist' h hK

/-- A start keeps every capability's CNode geometry (`cnodeCapGeometry`): its
capabilities are the ones it held, and it writes a thread over a thread, so
every CNode is where it was. -/
theorem startInitialThreadOnCore_cnodeCapGeometry (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) (h : cnodeCapGeometry st) :
    cnodeCapGeometry (startInitialThreadOnCore st tid) := by
  intro oid o slot c hO hc
  have hS : (startInitialThreadOnCore st tid).slotCapAt ⟨oid, slot⟩ = some c := by
    rw [SystemState.slotCapAt_of_object hO]; exact hc
  rw [startInitialThreadOnCore_slotCapAt_of_ne_none st tid hInv ⟨oid, slot⟩
    (by rw [hS]; exact Option.some_ne_none _)] at hS
  refine cnodeCapGeometryAt_mono (fun k cn' hC => ⟨cn', ?_, rfl⟩) _ (h.slotCapAt hS)
  have hO' := (SystemState.getCNode?_eq_some_iff _ _ _).mp hC
  rcases startInitialThreadOnCore_objects_cases st tid hInv k _ hO' with hB | ⟨_, _, _, hT, _⟩
  · exact (SystemState.getCNode?_eq_some_iff _ _ _).mpr hB
  · cases hT

/-- The starts keep every capability's CNode geometry. -/
theorem startInitialThreads_cnodeCapGeometry (L : List InitialThread)
    (ist ist' : IntermediateState) (h : startInitialThreads L ist = .ok ist')
    (hK : cnodeCapGeometry ist.state) : cnodeCapGeometry ist'.state :=
  startInitialThreads_induct₂ (fun i => cnodeCapGeometry i.state)
    (fun i tid scId _ hP => bindInitialContextOnCore_cnodeCapGeometry i.state tid scId
      i.hAllTables.objects.1 hP)
    (fun i tid _ hP => by
      show cnodeCapGeometry (startInitialThreadUnbound i tid).state
      rw [startInitialThreadUnbound_state]
      exact startInitialThreadOnCore_cnodeCapGeometry i.state tid i.hAllTables.objects.1 hP)
    L ist ist' h hK

/-- **WS-ZA ZA5.4 part 19**: a start keeps every untyped record: it writes a
thread over a thread and removes no object. -/
theorem startInitialThreadOnCore_getUntyped? (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) :
    (startInitialThreadOnCore st tid).getUntyped? = st.getUntyped? := by
  funext k
  rw [SystemState.getUntyped?_eq_bind, SystemState.getUntyped?_eq_bind]
  cases hO : (startInitialThreadOnCore st tid).objects[k]? with
  | none =>
    cases hP : st.objects[k]? with
    | none => rfl
    | some o =>
      exact absurd hO (startInitialThreadOnCore_objects_ne_none st tid hInv k
        (show st.objects[k]? ≠ none by rw [hP]; simp))
  | some o =>
    rcases startInitialThreadOnCore_objects_cases st tid hInv k o hO with hB | ⟨_, _, hT, rfl, _⟩
    · rw [hB]
    · rw [hT]; rfl

/-- **WS-ZA ZA5.4 part 19**: the starts keep each untyped named from one slot at
most: they write no capability slot and no untyped. -/
theorem startInitialThreads_untypedCapUnique (L : List InitialThread)
    (ist ist' : IntermediateState) (h : startInitialThreads L ist = .ok ist')
    (hL : ∀ u r r', SystemState.untypedCapAt ist.state.slotCapAt ist.state.getUntyped? r u →
        SystemState.untypedCapAt ist.state.slotCapAt ist.state.getUntyped? r' u → r = r') :
    ∀ u r r', SystemState.untypedCapAt ist'.state.slotCapAt ist'.state.getUntyped? r u →
        SystemState.untypedCapAt ist'.state.slotCapAt ist'.state.getUntyped? r' u → r = r' :=
  startInitialThreads_induct₂
    (fun i => ∀ u r r', SystemState.untypedCapAt i.state.slotCapAt i.state.getUntyped? r u →
        SystemState.untypedCapAt i.state.slotCapAt i.state.getUntyped? r' u → r = r')
    (fun i tid scId _ hP => by
      have hInv := i.hAllTables.objects.1
      show ∀ u r r', SystemState.untypedCapAt (bindInitialContextOnCore i.state tid scId).slotCapAt
          (bindInitialContextOnCore i.state tid scId).getUntyped? r u →
          SystemState.untypedCapAt (bindInitialContextOnCore i.state tid scId).slotCapAt
          (bindInitialContextOnCore i.state tid scId).getUntyped? r' u → r = r'
      rw [bindInitialContextOnCore_slotCapAt _ _ _ hInv, bindInitialContextOnCore_getUntyped? _ _ _ hInv]
      exact hP)
    (fun i tid _ hP => by
      have hInv := i.hAllTables.objects.1
      show ∀ u r r', SystemState.untypedCapAt (startInitialThreadOnCore i.state tid).slotCapAt
          (startInitialThreadOnCore i.state tid).getUntyped? r u →
          SystemState.untypedCapAt (startInitialThreadOnCore i.state tid).slotCapAt
          (startInitialThreadOnCore i.state tid).getUntyped? r' u → r = r'
      rw [startInitialThreadOnCore_getUntyped? i.state tid hInv]
      have hBack : ∀ {r u}, SystemState.untypedCapAt (startInitialThreadOnCore i.state tid).slotCapAt
          i.state.getUntyped? r u → SystemState.untypedCapAt i.state.slotCapAt i.state.getUntyped? r u :=
        fun {r _} ⟨c, hc, ht, hu⟩ => ⟨c, (startInitialThreadOnCore_slotCapAt_of_ne_none i.state tid
          hInv r (by rw [hc]; exact Option.some_ne_none _)).symm.trans hc, ht, hu⟩
      exact fun u r r' hr hr' => hP u r r' (hBack hr) (hBack hr'))
    L ist ist' h hL

/-- **WS-ZA ZA5.4 part 20**: the starts keep every capability naming an untyped
an untyped capability: they write no capability slot and no untyped. -/
theorem startInitialThreads_untypedNamed (L : List InitialThread)
    (ist ist' : IntermediateState) (h : startInitialThreads L ist = .ok ist')
    (hL : ∀ r u, SystemState.namesAt ist.state.slotCapAt r u → ist.state.getUntyped? u ≠ none →
      SystemState.untypedCapAt ist.state.slotCapAt ist.state.getUntyped? r u) :
    ∀ r u, SystemState.namesAt ist'.state.slotCapAt r u → ist'.state.getUntyped? u ≠ none →
      SystemState.untypedCapAt ist'.state.slotCapAt ist'.state.getUntyped? r u :=
  startInitialThreads_induct₂
    (fun i => ∀ r u, SystemState.namesAt i.state.slotCapAt r u → i.state.getUntyped? u ≠ none →
      SystemState.untypedCapAt i.state.slotCapAt i.state.getUntyped? r u)
    (fun i tid scId _ hP => by
      have hInv := i.hAllTables.objects.1
      show ∀ r u, SystemState.namesAt (bindInitialContextOnCore i.state tid scId).slotCapAt r u →
          (bindInitialContextOnCore i.state tid scId).getUntyped? u ≠ none →
          SystemState.untypedCapAt (bindInitialContextOnCore i.state tid scId).slotCapAt
            (bindInitialContextOnCore i.state tid scId).getUntyped? r u
      rw [bindInitialContextOnCore_slotCapAt _ _ _ hInv, bindInitialContextOnCore_getUntyped? _ _ _ hInv]
      exact hP)
    (fun i tid _ hP => by
      have hInv := i.hAllTables.objects.1
      show ∀ r u, SystemState.namesAt (startInitialThreadOnCore i.state tid).slotCapAt r u →
          (startInitialThreadOnCore i.state tid).getUntyped? u ≠ none →
          SystemState.untypedCapAt (startInitialThreadOnCore i.state tid).slotCapAt
            (startInitialThreadOnCore i.state tid).getUntyped? r u
      rw [startInitialThreadOnCore_getUntyped? i.state tid hInv]
      intro r u hr hu
      have hEq := startInitialThreadOnCore_slotCapAt_of_ne_none i.state tid hInv r
        (SystemState.namesAt_occupied hr)
      obtain ⟨c, hc, ht, hu'⟩ := hP r u ((SystemState.namesAt_of_eq hEq).mp hr) hu
      exact ⟨c, hEq.trans hc, ht, hu'⟩)
    L ist ist' h hL

/-- **WS-ZA ZA5.4**: the checked, idle-storing boot lists every slot holding a
capability among the configuration's boot capability slots: each such slot is
a configured object's (`bootFromPlatformCheckedWithIdleThreadsFor_ok_capObject_of_config`). -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_bootSlotsListed
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist) :
    bootSlotsListed (bootCapabilitySlots config.initialObjects) ist.state := by
  intro r hr
  rw [SystemState.slotCapAt_eq_bind] at hr
  cases hO : ist.state.objects[r.cnode]? with
  | none => rw [hO] at hr; exact absurd rfl hr
  | some o =>
    rw [hO, Option.bind_some] at hr
    obtain ⟨e, he, hId, hObj⟩ :=
      bootFromPlatformCheckedWithIdleThreadsFor_ok_capObject_of_config cores config ist h
        r.cnode o hO r.slot hr
    have hm := mem_bootCapabilitySlots he (s := r.slot) (by rw [hObj]; exact hr)
    rw [hId] at hm
    exact hm

/-- **WS-ZA ZA5.4**: the starts keep every capability slot listed. -/
theorem startInitialThreads_bootSlotsListed (rs : List SlotRef) (L : List InitialThread)
    (ist ist' : IntermediateState) (h : startInitialThreads L ist = .ok ist')
    (hL : bootSlotsListed rs ist.state) : bootSlotsListed rs ist'.state :=
  startInitialThreads_induct₂ (fun i => bootSlotsListed rs i.state)
    (fun i tid scId _ hP r hr => hP r (by
      rw [bindInitialContext_state, bindInitialContextOnCore_slotCapAt _ _ _ i.hAllTables.objects.1] at hr
      exact hr))
    (fun i tid _ hP r hr => hP r
      (startInitialThreadOnCore_slotCapAt_ne_none i.state tid i.hAllTables.objects.1 r hr))
    L ist ist' h hL

/-- **The started boot keeps the object index within `maxObjects`**: the starts
and the linking keep the index, and the node install adds one entry per line,
at most `InterruptLineSet.capacity`, which the idle boot left room for
(`bootFromPlatformCheckedWithIdleThreadsFor_objectIndex_room`). -/
theorem bootFromPlatformCheckedStartedFor_objectIndex_length_le
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (hNodup : cores.Nodup)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    ist.state.objectIndex.length ≤ maxObjects := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  have hCores : cores.length ≤ SeLe4n.Kernel.Concurrency.numCores := by
    have := SeLe4n.Model.length_le_of_nodup_mem hNodup
      (m := SeLe4n.Kernel.Concurrency.allCores)
      (fun a _ => SeLe4n.Kernel.Concurrency.mem_allCores a)
    rwa [SeLe4n.Kernel.Concurrency.allCores_length] at this
  have hRoom := bootFromPlatformCheckedWithIdleThreadsFor_objectIndex_room cores config base
    hCores hBase
  have hS : started.state.objectIndex = base.state.objectIndex :=
    startInitialThreads_induct₂ (fun i => i.state.objectIndex = base.state.objectIndex)
      (fun i tid scId _ hP => by
        show (bindInitialContextOnCore i.state tid scId).objectIndex = _
        rw [bindInitialContextOnCore_frame i.state tid scId]
        exact hP)
      (fun i tid _ hP => by
        show (startInitialThreadOnCore i.state tid).objectIndex = _
        rw [startInitialThreadOnCore_frame i.state tid]
        exact hP)
      _ _ _ hStart rfl
  have hI := foldObjects_objectIndex_length_le (irqNodeEntries (irqNodeLineCount config)) started
  have hN : (irqNodeEntries (irqNodeLineCount config)).length ≤ InterruptLineSet.capacity := by
    simp only [irqNodeEntries, List.length_map, List.length_range, irqNodeLineCount]
    exact Nat.min_le_right _ _
  have hL : (linkBootCapabilities config (markBootUntypedsFull config
      (installRootServer config (installIrqNodes (irqNodeLineCount config) started)))).state.objectIndex =
      (installRootServer config (installIrqNodes (irqNodeLineCount config) started)).state.objectIndex := by
    rw [linkBootCapabilities_fields]
    show (markBootUntypedsFull config _).state.objectIndex = _
    rw [markBootUntypedsFull_fields]
  have hR := installRootServer_objectIndex_length_le config
    (installIrqNodes (irqNodeLineCount config) started)
  rw [hL]
  unfold installIrqNodes at hR ⊢
  rw [hS] at hI
  omega

/-- The checked idle boot's configuration is well formed. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_wellFormed
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist) :
    config.wellFormed = true := by
  unfold bootFromPlatformCheckedWithIdleThreadsFor at h
  cases hBase : bootFromPlatformChecked config with
  | error e => rw [hBase] at h; simp [Except.bind] at h
  | ok base => exact (bootFromPlatformChecked_ok_shape config base hBase).1

/-- **WS-SX SX53.1 (D87): the started boot's id pools are sound** — every free
id is held by no object and the ranges are placed, from the configuration's
placed ranges (`PlatformConfig.wellFormed_objIdRangesPlaced`). -/
theorem bootFromPlatformCheckedStartedFor_idPoolsSound
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    ist.state.idPoolsFresh ∧ idPoolsPlaced ist.state.idPools := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  exact linkBootCapabilities_idPoolsSound config _ (config.wellFormed_objIdRangesPlaced
    (bootFromPlatformCheckedWithIdleThreadsFor_wellFormed cores config base hBase))

/-- **A configured pool object sits at no reserved id**: every configured
object's id is above `0` (`bootObjIdsIndexed`, part of `objIdRangesPlaced`). -/
theorem bootPoolPairs_word_ne_zero {config : PlatformConfig}
    (hPl : objIdRangesPlaced config = true) :
    ∀ p ∈ bootPoolPairs config.initialObjects, p.2.word ≠ 0 := by
  have hB : bootObjIdsIndexed config = true := by
    unfold objIdRangesPlaced at hPl; simp only [Bool.and_eq_true] at hPl; exact hPl.2
  unfold bootObjIdsIndexed labelledBootObjIds at hB
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hB
  intro p hp
  obtain ⟨e, he, hE⟩ := List.mem_filterMap.mp hp
  unfold bootEntryPool? at hE
  split at hE
  · cases hE
    have := (hB.1 e.id.toNat (List.mem_append_left _ (List.mem_map_of_mem he))).1
    simp only [SeLe4n.ObjId.toNat, SeLe4n.ObjId.val] at this
    show e.id.word ≠ 0
    intro h0; rw [h0] at this; exact absurd this (by decide)
  · cases hE

/-- **WS-SX SX53.2 (D84), part 8: the started boot's ASID pools.**  The booted
state's pool table names the configured pool objects, each in the slot it is
made for, a slot of the table, and every address space the configuration
installs for a thread has a valid ASID in a slot the table names a pool object
in — as seL4's initial thread's address space takes its ASID from pool `0`. -/
theorem bootFromPlatformCheckedStartedFor_asidsPooled
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    ist.state.asidPools = AsidPoolTable.withPools (bootPoolPairs config.initialObjects) ∧
    (∀ p ∈ bootPoolPairs config.initialObjects, p.1 < asidPoolCount) ∧
    (∀ e ∈ config.initialObjects, ∀ r : VSpaceRoot,
      e.obj = .vspaceRoot r → r.asid ≠ SeLe4n.ASID.invalid ∧
        ∃ pool, ist.state.asidPools.poolAt? r.asid.poolSlot = some pool) := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  have hP := bootAsidsPooled_sound (config.wellFormed_bootAsidsPooled
    (bootFromPlatformCheckedWithIdleThreadsFor_wellFormed cores config base hBase))
  have hS : started.state.asidPools = base.state.asidPools :=
    startInitialThreads_induct₂ (fun i => i.state.asidPools = base.state.asidPools)
      (fun i tid scId _ hQ => by
        show (bindInitialContextOnCore i.state tid scId).asidPools = _
        rw [bindInitialContextOnCore_asidPools]; exact hQ)
      (fun i tid _ hQ => by
        show (startInitialThreadOnCore i.state tid).asidPools = _
        rw [startInitialThreadOnCore_asidPools]; exact hQ) _ _ _ hStart rfl
  have hT : (linkBootCapabilities config (markBootUntypedsFull config (installRootServer config
      (installIrqNodes (irqNodeLineCount config) started)))).state.asidPools =
      AsidPoolTable.withPools (bootPoolPairs config.initialObjects) := by
    rw [linkBootCapabilities_fields]
    show (markBootUntypedsFull config _).state.asidPools = _
    rw [markBootUntypedsFull_fields]
    simp only [installRootServer_asidPools, installIrqNodes_asidPools, hS]
    exact bootFromPlatformCheckedWithIdleThreadsFor_asidPools cores config base hBase
  refine ⟨hT, hP.1, fun e he r hr => ?_⟩
  obtain ⟨hV, p, hp, hk⟩ := hP.2.2.1 e he r hr
  refine ⟨hV, p.2, ?_⟩
  rw [hT, AsidPoolTable.poolAt?_withPools _ (bootPoolPairs_word_ne_zero
    (config.wellFormed_objIdRangesPlaced
      (bootFromPlatformCheckedWithIdleThreadsFor_wellFormed cores config base hBase))),
    ← hk, ite_eq_left (hP.1 p hp)]
  exact bootPoolPairs_lookup hP.2.1 hp

/-! ### The started boot's objects and free ids fit the table -/

/-- An or-filter keeps no more than its two filters together. -/
theorem filter_or_length_le {α : Type} (f g : α → Bool) :
    ∀ l : List α,
      (l.filter fun x => f x || g x).length ≤ (l.filter f).length + (l.filter g).length
  | [] => by simp
  | a :: l => by
    have ih := filter_or_length_le f g l
    simp only [List.filter_cons]
    cases f a <;> cases g a <;> simp <;> omega

/-- **A pool's free ids and the listed ids its range holds fit its range**,
when no free id is listed. -/
theorem ObjIdPool.free_add_held_le (p : ObjIdPool) {L : List SeLe4n.ObjId} (hL : L.Nodup)
    (hF : ∀ x ∈ p.free.toList, x ∉ L) :
    p.free.size + (L.filter p.holds).length ≤ p.size := by
  have hN : (p.free.toList ++ L.filter p.holds).Nodup := by
    rw [List.nodup_append]
    exact ⟨p.nodup, hL.filter _, fun a ha b hb e => hF a ha (e ▸ (List.mem_filter.mp hb).1)⟩
  have hS : ∀ a ∈ p.free.toList ++ L.filter p.holds,
      a ∈ (List.range' p.base p.size).map SeLe4n.ObjId.ofNat := by
    intro a ha
    have hR : p.base ≤ a.toNat ∧ a.toNat < p.base + p.size := by
      rcases List.mem_append.mp ha with h | h
      · exact p.inRange a h
      · have := (List.mem_filter.mp h).2
        simpa only [ObjIdPool.holds, Bool.and_eq_true, decide_eq_true_eq] using this
    exact List.mem_map.mpr ⟨a.toNat, List.mem_range'_1.mpr hR, SeLe4n.ObjId.ofNat_toNat a⟩
  have := SeLe4n.Model.length_le_of_nodup_mem hN hS
  simpa using this

/-- **Pools' free ids and the listed ids their ranges hold fit the ranges**,
when no free id is listed: each pool's do (`ObjIdPool.free_add_held_le`). -/
theorem idPools_free_add_held_le : ∀ (ps : List ObjIdPool) {L : List SeLe4n.ObjId}, L.Nodup →
    (∀ p ∈ ps, ∀ x ∈ p.free.toList, x ∉ L) →
    (ps.map fun p => p.free.size).sum + (L.filter fun x => ps.any (·.holds x)).length ≤
      (ps.map (·.size)).sum
  | [], _, _, _ => by simp
  | p :: ps, L, hL, hF => by
    have h1 := ObjIdPool.free_add_held_le p hL (hF p (List.mem_cons_self ..))
    have h2 := idPools_free_add_held_le ps hL fun q hq => hF q (List.mem_cons_of_mem _ hq)
    have h3 := filter_or_length_le p.holds (fun x => ps.any (·.holds x)) L
    simp only [List.map_cons, List.sum_cons, List.any_cons]
    omega

/-- The extents' sizes added up are their sizes' sum. -/
theorem extentsTotalSize_eq_sum : ∀ rs : List (Nat × Nat),
    extentsTotalSize rs = (rs.map (·.2)).sum
  | [] => rfl
  | r :: rs => by simp [extentsTotalSize, extentsTotalSize_eq_sum rs]

/-- A filter and its complement split a list. -/
theorem length_filter_add_not {α : Type} (f : α → Bool) :
    ∀ l : List α, (l.filter f).length + (l.filter fun x => !f x).length = l.length
  | [] => rfl
  | a :: l => by
    have ih := length_filter_add_not f l
    simp only [List.filter_cons]
    cases f a <;> simp <;> omega

/-- A boot pool holds the ids of its range. -/
theorem bootIdPool_holds (st : SystemState) {r : Nat × Nat} (hR : r.1 + r.2 ≤ maxObjects)
    (x : SeLe4n.ObjId) : (bootIdPool st r).holds x = objIdInRange r x.toNat := by
  unfold ObjIdPool.holds objIdInRange
  rw [bootIdPool_base hR, bootIdPool_size hR]

/-- The boot's pools are the pools of its ranges, in order. -/
theorem bootIdPools_toList (ranges : List (Nat × Nat)) (st : SystemState)
    (h : ranges.length < 2 ^ 32) :
    (bootIdPools ranges st).toArray.toList = ranges.map (bootIdPool st) := by
  rw [bootIdPools_toArray ranges st h]

/-- **Every object the checked boot holds is a configured object or the boot
VSpace root.** -/
theorem bootFromPlatformChecked_ok_objId_cases (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist) (x : SeLe4n.ObjId)
    (hx : ist.state.objects[x]? ≠ none) :
    (∃ e ∈ config.initialObjects, e.id = x) ∨ ∃ v, config.bootVSpaceRoot = some v ∧ v.id = x := by
  obtain ⟨_, _, hShape⟩ := bootFromPlatformChecked_ok_shape config ist h
  have hBase : (bootFromPlatform config).state.objects[x]? ≠ none →
      ∃ e ∈ config.initialObjects, e.id = x := fun hb => by
    cases hc : (bootFromPlatform config).state.objects[x]? with
    | none => exact absurd hc hb
    | some o =>
      obtain ⟨e, he, hid, -⟩ := bootFromPlatform_objects_of_config config x o hc
      exact ⟨e, he, hid⟩
  rcases hShape with ⟨_, rfl⟩ | ⟨entry, hE, rfl⟩
  · rw [bootEnableInterruptsOp_objects_eq] at hx; exact .inl (hBase hx)
  · rw [bootEnableInterruptsOp_objects_eq] at hx
    by_cases hEq : entry.id = x
    · exact .inr ⟨entry, hE, hEq⟩
    · rw [installBootVSpaceRoot_objects_ne _ _ _ _ hEq] at hx
      exact .inl (hBase hx)

/-- A successful idle boot is the checked boot with the idle threads stored. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_ok_fold
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist) :
    ∃ base, bootFromPlatformChecked config = .ok base ∧ ist = cores.foldl storeIdleThread base := by
  have hNd := bootFromPlatformCheckedWithIdleThreadsFor_ok_nodup cores config ist h
  unfold bootFromPlatformCheckedWithIdleThreadsFor at h
  cases hBase : bootFromPlatformChecked config with
  | error e => rw [hBase] at h; simp [Except.bind] at h
  | ok base =>
      rw [hBase] at h
      simp only [Except.bind] at h
      by_cases hAff : bootAffinitiesDeclared cores config
      · simp only [hAff, ite_true, ite_eq_left hNd] at h
        exact ⟨base, rfl, by simpa using h.symm⟩
      · simp [hAff] at h

/-- **Every object the started boot holds, before its links, is one the boot
gives a label, an idle thread, an interrupt node or the boot VSpace root**:
the checked boot stores the configured objects and the boot root, the idle
fold the idle threads, the starts no object, the node install the nodes, and
the root-server stage its pages at its own ids. -/
theorem bootFromPlatformCheckedStartedFor_objId_cases
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (base started : IntermediateState)
    (hBase : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok base)
    (hStart : startInitialThreads config.initialThreads base = .ok started) (x : SeLe4n.ObjId)
    (hx : (installRootServer config
      (installIrqNodes (irqNodeLineCount config) started)).state.objects[x]? ≠ none) :
    x.toNat ∈ labelledBootObjIds config ∨ (∃ c, (idleThreadId c).toObjId = x) ∨
      (∃ c, (idleSchedContextId c).toObjId = x) ∨
      isIrqNodeObjId InterruptLineSet.capacity x = true ∨
      ∃ v, config.bootVSpaceRoot = some v ∧ v.id = x := by
  have hRoot : (installIrqNodes (irqNodeLineCount config) started).state.objects[x]? ≠ none ∨
      x.toNat ∈ labelledBootObjIds config := by
    cases hr : config.rootServer with
    | none => simp only [installRootServer, hr] at hx; exact .inl hx
    | some r =>
      simp only [installRootServer, hr] at hx
      rcases installRootServerAt_cases r (installIrqNodes (irqNodeLineCount config) started) with
        e | ⟨t, cn, vs, hT, hC, hV, -, e⟩
      · rw [e] at hx; exact .inl hx
      · by_cases hk : ∃ i, i < rootServerPages ∧ r.objId i = x
        · obtain ⟨i, hi, rfl⟩ := hk
          refine .inr ?_
          unfold labelledBootObjIds
          rw [hr]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
        · refine .inl fun hp => hx ?_
          rw [e, recordBootPhysicalWrites_objects, createEntries_objects_ne _ _ _ ?_]
          · exact hp
          intro en hen hEq
          simp only [rootServerEntries, List.mem_cons, List.not_mem_nil, or_false] at hen
          rcases hen with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hk ⟨0, by decide, hEq⟩
          · exact hk ⟨1, by decide, hEq⟩
          · exact hk ⟨2, by decide, hEq⟩
          · exact hk ⟨3, by decide, hEq⟩
          · simp only at hEq; subst hEq; rw [hV] at hp; cases hp
          · simp only at hEq; subst hEq; rw [hC] at hp; cases hp
          · simp only at hEq; subst hEq; rw [hT] at hp; cases hp
  rcases hRoot with hI | hl
  · rw [installIrqNodes_objects (n := irqNodeLineCount config)
      (by unfold irqNodeLineCount; omega)] at hI
    split at hI
    · next hq =>
      refine .inr (.inr (.inr (.inl ?_)))
      have hn : irqNodeLineCount config ≤ InterruptLineSet.capacity := by
        unfold irqNodeLineCount; exact Nat.min_le_right _ _
      simp only [isIrqNodeObjId, Bool.and_eq_true, decide_eq_true_eq] at hq ⊢
      omega
    · have hS : started.state.objectIndex = base.state.objectIndex :=
        startInitialThreads_induct₂ (fun i => i.state.objectIndex = base.state.objectIndex)
          (fun i tid scId _ hP => by
            show (bindInitialContextOnCore i.state tid scId).objectIndex = _
            rw [bindInitialContextOnCore_frame i.state tid scId]
            exact hP)
          (fun i tid _ hP => by
            show (startInitialThreadOnCore i.state tid).objectIndex = _
            rw [startInitialThreadOnCore_frame i.state tid]
            exact hP)
          _ _ _ hStart rfl
      have hB : base.state.objects[x]? ≠ none :=
        (base.hLifecycleConsistent.index x).mp
          (hS ▸ (started.hLifecycleConsistent.index x).mpr hI)
      obtain ⟨B, hChecked, rfl⟩ := bootFromPlatformCheckedWithIdleThreadsFor_ok_fold cores config
        base hBase
      by_cases hIdle : ∃ c ∈ cores, (idleThreadId c).toObjId = x
      · obtain ⟨c, -, hc⟩ := hIdle
        exact .inr (.inl ⟨c, hc⟩)
      by_cases hIdleS : ∃ c ∈ cores, (idleSchedContextId c).toObjId = x
      · obtain ⟨c, -, hc⟩ := hIdleS
        exact .inr (.inr (.inl ⟨c, hc⟩))
      rw [foldl_storeIdleThread_objects_frame_of_not_idle cores B x
        (fun c hc e => hIdle ⟨c, hc, e⟩) (fun c hc e => hIdleS ⟨c, hc, e⟩)] at hB
      rcases bootFromPlatformChecked_ok_objId_cases config B hChecked x hB with
        ⟨e, he, rfl⟩ | hv
      · refine .inl ?_
        unfold labelledBootObjIds
        exact List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)
      · exact .inr (.inr (.inr (.inr hv)))
  · exact .inl hl

/-- **WS-SX SX53.1 part 3 (D87): the started boot's objects and free ids fit
the table** (`SystemState.idPoolsCounted`), from the configuration's placed
ranges (`objIdRangesPlaced`).  Each range's free ids and the objects inside it
fit the range; every object outside every range is an idle thread or context, an
interrupt node or the boot VSpace root, since every object the boot gives a
label lies in a range; and the ranges, the idle threads, the nodes and the
root together fit `maxObjects`.  With no range there is no free id, and the
object count is the budget's (`bootFromPlatformCheckedStartedFor_objectIndex_length_le`). -/
theorem bootFromPlatformCheckedStartedFor_idPoolsCounted
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (hNodup : cores.Nodup)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    ist.state.idPoolsCounted := by
  have hLen := bootFromPlatformCheckedStartedFor_objectIndex_length_le cores hNodup config ist h
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  have hPl := config.wellFormed_objIdRangesPlaced
    (bootFromPlatformCheckedWithIdleThreadsFor_wellFormed cores config base hBase)
  have hPools : (linkBootCapabilities config (markBootUntypedsFull config (installRootServer config
      (installIrqNodes (irqNodeLineCount config) started)))).state.idPools =
      bootIdPools config.objIdRanges (markBootUntypedsFull config (installRootServer config
        (installIrqNodes (irqNodeLineCount config) started))).state := by
    rw [linkBootCapabilities_state]
  have hIdx : (linkBootCapabilities config (markBootUntypedsFull config (installRootServer config
      (installIrqNodes (irqNodeLineCount config) started)))).state.objectIndex =
      (markBootUntypedsFull config (installRootServer config
        (installIrqNodes (irqNodeLineCount config) started))).state.objectIndex := by
    rw [linkBootCapabilities_fields]
  have hFr := markBootUntypedsFull_frame config
    (installRootServer config (installIrqNodes (irqNodeLineCount config) started))
  unfold SystemState.idPoolsCounted idPoolsFreeCount
  rw [hPools, bootIdPools_toList _ _ (objIdRangesPlaced_length hPl)]
  by_cases hE : config.objIdRanges = []
  · rw [hE]; simpa using hLen
  rw [hIdx]
  generalize hSt : markBootUntypedsFull config
    (installRootServer config (installIrqNodes (irqNodeLineCount config) started)) = S
    at hIdx hFr ⊢
  have hL : S.state.objectIndex.Nodup := S.hLifecycleConsistent.nodup
  have hF : ∀ p ∈ config.objIdRanges.map (bootIdPool S.state), ∀ x ∈ p.free.toList,
      x ∉ S.state.objectIndex := by
    intro p hp x hx hxL
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
    exact (S.hLifecycleConsistent.index x).mp hxL (mem_bootIdPool_free hx)
  have hMain := idPools_free_add_held_le _ hL hF
  have hTabled : ∀ r ∈ config.objIdRanges, r.1 + r.2 ≤ maxObjects := by
    intro r hr
    unfold objIdRangesPlaced at hPl
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hPl
    exact (hPl.1.1.2 r hr).2
  have hSizes : ((config.objIdRanges.map (bootIdPool S.state)).map (·.size)).sum =
      extentsTotalSize config.objIdRanges := by
    rw [extentsTotalSize_eq_sum, List.map_map]
    congr 1
    exact List.map_congr_left fun r hr => bootIdPool_size (hTabled r hr)
  unfold objIdRangesPlaced at hPl
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.isEmpty_iff] at hPl
  obtain ⟨⟨⟨⟨-, hTot⟩, -⟩, hLab⟩, -⟩ := hPl
  have hLab' : ∀ x ∈ labelledBootObjIds config,
      config.objIdRanges.any (fun r => objIdInRange r x) = true := by
    rcases hLab with h0 | h0
    · exact absurd h0 hE
    · exact h0
  have hOut : ∀ x ∈ S.state.objectIndex.filter
      (fun x => !(config.objIdRanges.map (bootIdPool S.state)).any (·.holds x)),
      x ∈ SeLe4n.Kernel.Concurrency.allCores.map (fun c => (idleThreadId c).toObjId) ++
        SeLe4n.Kernel.Concurrency.allCores.map (fun c => (idleSchedContextId c).toObjId) ++
        (List.range InterruptLineSet.capacity).map irqNodeId ++
        (config.bootVSpaceRoot.map (·.id)).toList := by
    intro x hx
    obtain ⟨hxL, hn⟩ := List.mem_filter.mp hx
    have hP := (hFr.present x).mp ((S.hLifecycleConsistent.index x).mp hxL)
    rcases bootFromPlatformCheckedStartedFor_objId_cases cores config base started hBase hStart x hP
      with hl | ⟨c, rfl⟩ | ⟨c, rfl⟩ | hq | ⟨v, hv, rfl⟩
    · exfalso
      have hA := hLab' _ hl
      obtain ⟨r, hr, hIn⟩ := List.any_eq_true.mp hA
      have hT : (config.objIdRanges.map (bootIdPool S.state)).any (·.holds x) = true :=
        List.any_eq_true.mpr ⟨_, List.mem_map_of_mem hr, by
          rw [bootIdPool_holds _ (hTabled r hr)]; exact hIn⟩
      rw [hT] at hn
      exact absurd hn (by decide)
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨c, SeLe4n.Kernel.Concurrency.mem_allCores c, rfl⟩)))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨c, SeLe4n.Kernel.Concurrency.mem_allCores c, rfl⟩)))
    · obtain ⟨hl, hk⟩ := irqNodeId_of_isIrqNodeObjId hq
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨_, List.mem_range.mpr hl, hk⟩))
    · exact List.mem_append_right _ (by simp [hv])
  have hOutLen := SeLe4n.Model.length_le_of_nodup_mem (hL.filter _) hOut
  have hO : (SeLe4n.Kernel.Concurrency.allCores.map (fun c => (idleThreadId c).toObjId) ++
      SeLe4n.Kernel.Concurrency.allCores.map (fun c => (idleSchedContextId c).toObjId) ++
      (List.range InterruptLineSet.capacity).map irqNodeId ++
      (config.bootVSpaceRoot.map (·.id)).toList).length ≤
      2 * SeLe4n.Kernel.Concurrency.numCores + InterruptLineSet.capacity + 1 := by
    simp only [List.length_append, List.length_map, List.length_range,
      SeLe4n.Kernel.Concurrency.allCores_length]
    cases config.bootVSpaceRoot <;> simp <;> omega
  have hSplit := length_filter_add_not
    (fun x => (config.objIdRanges.map (bootIdPool S.state)).any (·.holds x)) S.state.objectIndex
  have hNM := SeLe4n.Kernel.Concurrency.twoNumCores_le_max
  omega

/-- **WS-SX SX53.3 part 3.7.4.13: every object of the started boot has an id
below `maxObjects`** (`SystemState.objectIndexBounded`): an object the boot
gives a label and the boot VSpace root are placed below it by the
configuration (`bootObjIdsIndexed`), and the idle threads and the interrupt
nodes sit at fixed ids below it. -/
theorem bootFromPlatformCheckedStartedFor_objectIndexBounded
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    ist.state.objectIndexBounded := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  have hPl := config.wellFormed_objIdRangesPlaced
    (bootFromPlatformCheckedWithIdleThreadsFor_wellFormed cores config base hBase)
  have hB : bootObjIdsIndexed config = true := by
    unfold objIdRangesPlaced at hPl; simp only [Bool.and_eq_true] at hPl; exact hPl.2
  unfold bootObjIdsIndexed at hB
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hB
  obtain ⟨hLab, hRoot⟩ := hB
  have hIdx : (linkBootCapabilities config (markBootUntypedsFull config (installRootServer config
      (installIrqNodes (irqNodeLineCount config) started)))).state.objectIndex =
      (installRootServer config (installIrqNodes (irqNodeLineCount config) started)).state.objectIndex := by
    rw [linkBootCapabilities_fields]
    show (markBootUntypedsFull config _).state.objectIndex = _
    rw [markBootUntypedsFull_fields]
  intro x hx
  rw [hIdx] at hx
  have hP := ((installRootServer config
    (installIrqNodes (irqNodeLineCount config) started)).hLifecycleConsistent.index x).mp hx
  rcases bootFromPlatformCheckedStartedFor_objId_cases cores config base started hBase hStart x hP
    with hl | ⟨c, rfl⟩ | ⟨c, rfl⟩ | hq | ⟨v, hv, rfl⟩
  · exact hLab _ hl
  · have hc := c.isLt
    have hv : (idleThreadId c).toObjId.toNat = idleThreadIdBase + c.val := idleThreadId_val c
    have hN := SeLe4n.Kernel.Concurrency.numCores_le_max
    unfold SeLe4n.Kernel.Concurrency.maxCoreCount at hN
    rw [hv]
    unfold idleThreadIdBase maxObjects at *
    have hk : c.val < 4096 := Nat.lt_of_lt_of_le hc hN
    generalize c.val = k at hk ⊢
    omega
  · have hc := c.isLt
    have hv : (idleSchedContextId c).toObjId.toNat =
        idleThreadIdBase + SeLe4n.Kernel.Concurrency.numCores + c.val := idleSchedContextId_val c
    have hN := SeLe4n.Kernel.Concurrency.twoNumCores_le_max
    unfold SeLe4n.Kernel.Concurrency.maxCoreCount at hN
    rw [hv]
    unfold idleThreadIdBase maxObjects at *
    omega
  · simp only [isIrqNodeObjId, Bool.and_eq_true, decide_eq_true_eq] at hq
    have := hq.2
    have := hq.1
    unfold irqNodeIdBase InterruptLineSet.capacity at *
    unfold maxObjects
    omega
  · rw [hv] at hRoot
    simpa using hRoot

/-- **WS-BP BP7.11**: the started stage leaves a state of linked boot shape:
the starts keep the boot shape, and the linking takes it to the linked one
(`linkBootCapabilities_bootLinkedShape`). -/
theorem bootFromPlatformCheckedStartedFor_bootLinkedShape
    (cores : List SeLe4n.Kernel.Concurrency.CoreId)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    bootLinkedShape ist := by
  have hZ := SystemState.nullFree_of_indexed ist.hLifecycleConsistent
    (bootFromPlatformCheckedStartedFor_objectIndexBounded cores config ist h)
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  have hFresh := bootFromPlatformCheckedStartedFor_irqNodesFresh cores config base started hBase hStart
  have hSole := startInitialThreads_untypedCapUnique _ _ _ hStart
    (bootFromPlatformCheckedWithIdleThreadsFor_ok_untypedCapUnique cores config base hBase)
  obtain ⟨hListed0, hLive0, hUnique0, hNamedU0⟩ := installIrqNodes_linkInputs hFresh _
    (startInitialThreads_bootSlotsListed _ _ _ _ hStart
      (bootFromPlatformCheckedWithIdleThreadsFor_bootSlotsListed cores config base hBase))
    (startInitialThreads_capabilitiesLive _ _ _ hStart
      (bootFromPlatformCheckedWithIdleThreadsFor_ok_capabilitiesLive cores config base hBase))
    hSole
    (startInitialThreads_untypedNamed _ _ _ hStart
      (bootFromPlatformCheckedWithIdleThreadsFor_ok_untypedNamed cores config base hBase))
  obtain ⟨hListed1, hLive1, hUnique1, hNamedU1⟩ :=
    installRootServer_linkInputs config _ hListed0 hLive0 hUnique0 hNamedU0
  obtain ⟨hListed, hLive, hUnique, hNamedU⟩ :=
    markBootUntypedsFull_linkInputs config _ hListed1 hLive1 hUnique1 hNamedU1
  have hMF := markBootUntypedsFull_frame config
    (installRootServer config (installIrqNodes (irqNodeLineCount config) started))
  exact linkBootCapabilities_bootLinkedShape config _
    (markBootUntypedsFull_bootStartShape config _ (installRootServer_bootStartShape config _
      (installIrqNodes_bootStartShape hFresh (startInitialThreads_induct₂ bootStartShape
        (fun ist tid scId hb hP => bindInitialContext_preserves_bootStartShape ist tid scId hb hP)
        (fun ist tid hs hP => startInitialThread_preserves_bootStartShape ist tid hs hP)
        _ _ _ hStart
        (bootFromPlatformCheckedWithIdleThreadsFor_bootStartShape cores config base hBase)))))
    hListed hLive hUnique hNamedU
    (hMF.capTargetKindBacked (installRootServer_capTargetKindBacked config _
      (installIrqNodes_capTargetKindBacked hFresh (startInitialThreads_capTargetKindBacked _ _ _ hStart
        (bootFromPlatformCheckedWithIdleThreadsFor_ok_capTargetKindBacked cores config base hBase)))))
    (hMF.cnodeCapGeometry (installRootServer_cnodeCapGeometry config _
      (installIrqNodes_cnodeCapGeometry hFresh
        (startInitialThreads_capabilitiesLive _ _ _ hStart
          (bootFromPlatformCheckedWithIdleThreadsFor_ok_capabilitiesLive cores config base hBase))
        (startInitialThreads_cnodeCapGeometry _ _ _ hStart
          (bootFromPlatformCheckedWithIdleThreadsFor_ok_cnodeCapGeometry cores config base hBase)))))
    hZ

/-- **WS-SX SX53.1 (D87): every boot untyped draws from a pool** — where ranges
are configured, each boot untyped's id lies in the range of one of the started
boot's pools, its label's (`PlatformConfig.wellFormed_bootUntypedsLabelled`),
so a retype from it draws its ids there and never finds no range. -/
theorem bootFromPlatformCheckedStartedFor_untypedsPooled
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist)
    (hRanges : config.objIdRanges ≠ []) :
    ∀ e ∈ config.initialObjects, ∀ ut, e.obj = .untyped ut →
      ∃ (k : Nat) (p : ObjIdPool), ist.state.idPools[k]? = some p ∧ p.holds e.id = true := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  have hL := config.wellFormed_bootUntypedsLabelled
    (bootFromPlatformCheckedWithIdleThreadsFor_wellFormed cores config base hBase)
  intro e he ut hu
  unfold bootUntypedsLabelled at hL
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true] at hL
  rcases hL.2 with hE | hAll
  · exact absurd hE hRanges
  have hE := hAll e he
  simp only [hu, untypedLabelled, List.any_eq_true, Bool.and_eq_true] at hE
  obtain ⟨rp, hrp, hIn, -⟩ := hE
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (List.of_mem_zip hrp).1
  refine ⟨k, bootIdPool (markBootUntypedsFull config (installRootServer config
    (installIrqNodes (irqNodeLineCount config) started))).state rp.1, ?_, ?_⟩
  · rw [linkBootCapabilities_state]
    show (bootIdPools config.objIdRanges _)[k]? = _
    rw [bootIdPools_getElem? _ _ (objIdRangesPlaced_length (config.wellFormed_objIdRangesPlaced
      (bootFromPlatformCheckedWithIdleThreadsFor_wellFormed cores config base hBase))), hk]; rfl
  · have hPl := config.wellFormed_objIdRangesPlaced
      (bootFromPlatformCheckedWithIdleThreadsFor_wellFormed cores config base hBase)
    unfold objIdRangesPlaced at hPl
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hPl
    rw [bootIdPool_holds _ (hPl.1.1.2 _ (List.of_mem_zip hrp).1).2]
    exact hIn

/-- **WS-BP BP7.11**: **the state the started boot installs satisfies the
proof-layer invariant bundle** — the idle boot's argument, applied to the state
after the starts and the linking, because the starts keep what it reads and the
linking leaves a sound tree. -/
theorem bootFromPlatformCheckedStartedFor_proofLayerInvariantBundle
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (hNodup : cores.Nodup)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    Architecture.proofLayerInvariantBundle ist.state :=
  proofLayerInvariantBundle_of_bootLinkedShape ist
    (bootFromPlatformCheckedStartedFor_bootLinkedShape cores config ist h)
    (bootFromPlatformCheckedStartedFor_idPoolsSound cores config ist h).1
    (bootFromPlatformCheckedStartedFor_idPoolsSound cores config ist h).2
    (bootFromPlatformCheckedStartedFor_idPoolsCounted cores hNodup config ist h)
    (bootFromPlatformCheckedStartedFor_objectIndexBounded cores config ist h)

/-! ### WS-SX SX60.1: every boot binding is a configured pair

The boot binds each initial thread to its context and nothing else: every
context bound after the boot is bound to the thread the configuration pairs it
with (`bootContextsListed`).  The idle boot binds nothing, the starts bind the
listed pairs, and every stage after them writes no context. -/

/-- Every context the state holds that is bound to a thread is bound to the
thread `L` pairs it with. -/
def bootContextsListed (L : List InitialThread) (st : SystemState) : Prop :=
  ∀ (s : SeLe4n.SchedContextId) (sc : SchedContext),
    st.objects[s.toObjId]? = some (.schedContext sc) →
      ∀ t, sc.boundThread = some t →
        (⟨t, s⟩ : InitialThread) ∈ L ∨ ∃ c, t = idleThreadId c ∧ s = idleSchedContextId c

/-- A step that writes no context keeps the pairs listed. -/
theorem bootContextsListed.of_contextsKept {L : List InitialThread} {st st' : SystemState}
    (hK : ∀ (k : SeLe4n.ObjId) (sc : SchedContext), st'.objects[k]? = some (.schedContext sc) →
      st.objects[k]? = some (.schedContext sc))
    (h : bootContextsListed L st) : bootContextsListed L st' :=
  fun s sc hS t hB => h s sc (hK _ _ hS) t hB

/-- **The starts list what they bind**: a bind of a listed pair writes that
pair's context, and an unbound start writes no context. -/
theorem startInitialThreads_contextsListed (L₀ : List InitialThread) :
    ∀ (L : List InitialThread), (∀ it ∈ L, it ∈ L₀) → ∀ (ist ist' : IntermediateState),
      startInitialThreads L ist = .ok ist' → bootContextsListed L₀ ist.state →
        bootContextsListed L₀ ist'.state := by
  intro L
  induction L with
  | nil => intro _ ist ist' h hP; cases h; exact hP
  | cons it rest ih =>
    intro hSub ist ist' h hP
    unfold startInitialThreads at h
    split at h
    · refine ih (fun x hx => hSub x (List.mem_cons_of_mem _ hx)) _ _ h ?_
      have hInv := ist.hAllTables.objects.1
      have hInv1 := bindInitialContextOnCore_preserves_objects_invExt ist.state it.thread it.context hInv
      show bootContextsListed L₀ (startInitialThreadOnCore
        (bindInitialContextOnCore ist.state it.thread it.context) it.thread)
      refine bootContextsListed.of_contextsKept
        (st := bindInitialContextOnCore ist.state it.thread it.context) (fun k sc hS => ?_) ?_
      · rcases startInitialThreadOnCore_objects_cases _ _ hInv1 k _ hS with e | ⟨_, _, _, e, _⟩
        · exact e
        · cases e
      · intro s sc hS t hB
        rcases bindInitialContextOnCore_objects_cases ist.state it.thread it.context hInv _ _ hS with
          e | ⟨_, _, _, e⟩ | ⟨sc₀, hk, -, e⟩
        · exact hP s sc e t hB
        · cases e
        · cases e
          have hs : s = it.context := SeLe4n.SchedContextId.toObjId_injective _ _ hk
          subst hs
          rw [(initialContextOf_shape _ _ it.thread sc₀ (by
              rename_i hA
              unfold initialThreadAdmitted initialContextBindable at hA
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
              exact hA.1.1.1.2)
            (by
              rename_i hA
              unfold initialThreadAdmitted initialContextBindable at hA
              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hA
              exact hA.1.1.1.1.2)).2.2.1] at hB
          cases hB
          exact .inl (hSub it (List.mem_cons_self ..))
    · cases h

/-- **WS-SX SX60.1: every context the started boot leaves bound is bound to
the thread the configuration pairs it with.** -/
theorem bootFromPlatformCheckedStartedFor_contextsListed
    (cores : List SeLe4n.Kernel.Concurrency.CoreId)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    bootContextsListed config.initialThreads ist.state := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  have hFresh := bootFromPlatformCheckedStartedFor_irqNodesFresh cores config base started hBase hStart
  have h0 : bootContextsListed config.initialThreads started.state :=
    startInitialThreads_contextsListed config.initialThreads _ (fun _ h => h) _ _ hStart
      (fun s sc hS t hB => by
        rcases bootFromPlatformCheckedWithIdleThreadsFor_ok_schedContext_unbound cores config base
          hBase _ sc hS with h0 | ⟨c, -, hK, rfl⟩
        · rw [h0] at hB; cases hB
        · rw [idleContextOf_boundThread] at hB
          cases hB
          exact .inr ⟨c, rfl, SeLe4n.SchedContextId.toObjId_injective _ _ hK⟩)
  have h1 : bootContextsListed config.initialThreads
      (installIrqNodes (irqNodeLineCount config) started).state :=
    h0.of_contextsKept fun k sc hS => by
      rcases installIrqNodes_objects_cases hFresh k with e | ⟨-, e⟩
      · exact e ▸ hS
      · rw [e] at hS; cases hS
  have h2 : bootContextsListed config.initialThreads (installRootServer config
      (installIrqNodes (irqNodeLineCount config) started)).state :=
    h1.of_contextsKept fun k sc hS => by
      rcases installRootServer_objects_cases config _ k with e | ⟨r', -, h⟩
      · exact e ▸ hS
      · rcases h with ⟨-, h1 | ⟨_, _, h1⟩⟩ | ⟨_, -, h1⟩ | ⟨_, _, -, h1⟩ | ⟨_, -, -, h1⟩ <;>
          (rw [h1] at hS; cases hS)
  have h3 : bootContextsListed config.initialThreads (markBootUntypedsFull config
      (installRootServer config (installIrqNodes (irqNodeLineCount config) started))).state :=
    h2.of_contextsKept fun k sc hS =>
      ((markBootUntypedsFull_frame config _).other _ _ (fun _ e => by cases e)).mp hS
  exact h3.of_contextsKept fun k sc hS =>
    ((linkBootCapabilities_agree config _).obj_iff (fun _ e => by cases e)).mp hS

/-- WS-SX SX10.1, SX60.1: **the state the started boot installs has equal
binding labels under every labelling that labels each configured thread, and
each core's idle thread, as its context** — the base case of the equal-binding-labels invariant.  The boot
binds each initial thread to its own context and nothing else
(`bootFromPlatformCheckedStartedFor_contextsListed`); every binding is the
reciprocal one (`schedContextBindingConsistent`), none is lent and no
notification is bound to a context (`bootObjectShapeOffLinks`). -/
theorem bootFromPlatformCheckedStartedFor_bindingLabelsEqual
    (cores : List SeLe4n.Kernel.Concurrency.CoreId)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) (ctx : LabelingContext)
    (hLab : ∀ it ∈ config.initialThreads,
      ctx.threadLabelOf it.thread = ctx.objectLabelOf it.context.toObjId)
    (hLabIdle : ∀ c, ctx.threadLabelOf (idleThreadId c) =
      ctx.objectLabelOf (idleSchedContextId c).toObjId) :
    bindingLabelsEqual ctx ist.state := by
  obtain ⟨hShape, -, -, -, -, -, -, -, -, -, hSCB⟩ :=
    bootFromPlatformCheckedStartedFor_bootLinkedShape cores config ist h
  have hList := bootFromPlatformCheckedStartedFor_contextsListed cores config ist h
  -- a context bound to a thread pairs it as configured
  have hCtx : ∀ (s : SeLe4n.SchedContextId) (sc : SchedContext) (t : SeLe4n.ThreadId),
      ist.state.objects[s.toObjId]? = some (.schedContext sc) → sc.boundThread = some t →
        ctx.threadLabelOf t = ctx.objectLabelOf s.toObjId :=
    fun s sc t hS hB => by
      rcases hList s sc hS t hB with hM | ⟨c, rfl, rfl⟩
      · exact hLab ⟨t, s⟩ hM
      · exact hLabIdle c
  -- a thread holding a context's word holds it bound
  have hBound : ∀ (t : SeLe4n.ThreadId) (tcb : TCB) (s : SeLe4n.SchedContextId),
      ist.state.objects[t.toObjId]? = some (.tcb tcb) →
        SeLe4n.SchedContextId.linkIs tcb.scBindingScCode s = true →
          tcb.schedContextBinding = .bound s := fun t tcb s hT hC => by
    have hND := ((hShape _ _ hT).2.2.2.1 tcb rfl).2.2.1
    simp only [SeLe4n.SchedContextId.linkIs, Bool.and_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at hC
    obtain ⟨hNz, hEq⟩ := hC
    show SchedContextBinding.ofCodes _ _ = _
    unfold SchedContextBinding.ofCodes
    rw [ite_eq_right hNz]
    split
    · rw [hEq]
    · rename_i hO
      exact absurd (show tcb.schedContextBinding = .donated ⟨tcb.scBindingScCode⟩
        ⟨tcb.scBindingOwnerCode⟩ by
          show SchedContextBinding.ofCodes _ _ = _
          unfold SchedContextBinding.ofCodes; rw [ite_eq_right hNz, ite_eq_right hO]) (hND _ _)
  refine ⟨fun t tcb s hT hC => ?_, fun s sc t hS hC => ?_, fun n ntfn s hN hC => ?_,
    fun t tcb s o hT hC hO => ?_⟩
  · obtain ⟨sc, hS, hB⟩ := hSCB.1 t tcb hT s (hBound t tcb s hT hC)
    exact hCtx s sc t hS hB
  · exact hCtx s sc t hS ((SeLe4n.ThreadId.ofLinkCode_eq_some_iff _ _).mpr hC)
  · have h0 := ((hShape _ _ hN).2.1 ntfn rfl).2.2.2
    simp [h0, SeLe4n.SchedContextId.linkIs] at hC
  · have hB := hBound t tcb s hT hC
    simp only [SeLe4n.ThreadId.linkIs, Bool.and_eq_true, bne_iff_ne, ne_eq] at hO
    exact absurd hB (by
      show SchedContextBinding.ofCodes _ _ ≠ _
      have hNz : tcb.scBindingScCode ≠ 0 := by
        simp only [SeLe4n.SchedContextId.linkIs, Bool.and_eq_true, bne_iff_ne, ne_eq] at hC
        exact hC.1
      unfold SchedContextBinding.ofCodes; rw [ite_eq_right hNz, ite_eq_right hO.1]; simp)

/-- WS-SX SX11.1: **the state the started boot installs blocks no thread**, so
under every labelling each thread blocked on an endpoint has the endpoint's
label — the base case of `endpointWaitersLabelsEqual`.  Every boot thread is of
boot shape, whose IPC state is `.ready` (`bootTcbShape`): the configured
threads (`bootSafeTcbCheck`), the idle threads and the started threads alike,
so the predicate's antecedent is empty. -/
theorem bootFromPlatformCheckedStartedFor_endpointWaitersLabelsEqual
    (cores : List SeLe4n.Kernel.Concurrency.CoreId)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) (ctx : LabelingContext) :
    endpointWaitersLabelsEqual ctx ist.state := by
  have hReady : ∀ tid t, lookupTcb ist.state tid = some t → t.ipcState = .ready :=
    fun tid t hLook => (((bootFromPlatformCheckedStartedFor_bootLinkedShape cores config
      ist h).1 _ _ (lookupTcb_some_objects _ tid t hLook)).2.2.2.1 t rfl).2.1
  refine ⟨blockedSenderLabelsEqual_of_none_blocked fun tid t epId hL => ?_,
    blockedReceiverLabelsEqual_of_none_blocked fun tid t epId hL => ?_⟩
  · rw [hReady tid t hL]; exact ⟨by simp, by simp⟩
  · rw [hReady tid t hL]; simp

/-- WS-SX SX24 (D46): **the state the started boot installs links no thread
into an endpoint queue**, so under every labelling every endpoint queue's ends
and every thread's endpoint-queue neighbours carry the label the agreement asks
for — the base case of `endpointQueueLabelsAgree`, the third part of
`QueueLabelsStage`'s domain.  Every boot endpoint's queues are empty and every
boot thread's endpoint-queue links are clear (`bootObjectShapeOffLinks`), so
each clause's antecedent is empty. -/
theorem bootFromPlatformCheckedStartedFor_endpointQueueLabelsAgree
    (cores : List SeLe4n.Kernel.Concurrency.CoreId)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) (ctx : LabelingContext) :
    endpointQueueLabelsAgree ctx ist.state := fun k o hk => by
  have hS := (bootFromPlatformCheckedStartedFor_bootLinkedShape cores config ist h).1 k o hk
  cases o with
  | endpoint ep =>
    exact fun t ht => (by rw [hS.1 ep rfl] at ht; cases ht)
  | _ => trivial

/-- WS-ZA ZA6.8: **the state the started boot installs keeps no linked thread
current or resident** — the first entry's precondition for
`syscallDispatchEntryState_preserves_yieldLinkedNotResident` and its siblings. -/
theorem bootFromPlatformCheckedStartedFor_yieldLinkedNotResident
    (cores : List SeLe4n.Kernel.Concurrency.CoreId)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    ist.state.yieldLinkedNotResident :=
  yieldLinkedNotResident_of_bootLinkedShape ist
    (bootFromPlatformCheckedStartedFor_bootLinkedShape cores config ist h)

/-- WS-ZA ZA6.37: **the state the started boot installs satisfies
`faultRecordParked`**: no thread it holds carries a fault record (the boot refuses
a configured one, `bootSafeTcbCheck`), so the first entry starts from a state the
invariant holds of. -/
theorem bootFromPlatformCheckedStartedFor_faultRecordParked
    (cores : List SeLe4n.Kernel.Concurrency.CoreId)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    ist.state.faultRecordParked :=
  faultRecordParked_of_bootLinkedShape ist
    (bootFromPlatformCheckedStartedFor_bootLinkedShape cores config ist h)

/-! ### WS-UC UC8: every booted untyped capability is full

seL4's boot hands each untyped out with its free index at the untyped's size
(`create_untypeds_for_region`, `MAX_FREE_INDEX`), so the first retype through it
resets the region.  The boot pass `markBootUntypedsFull` does the same, and it
reaches every untyped capability: the linking lists every slot holding one, and
each sits in a CNode — the boot check refuses a thread space slot naming an
untyped (`bootThreadSlotsHoldTheirKinds`), and no later stage writes one. -/

/-- Slots naming an untyped from a store that names none from a thread slot sit
in CNodes. -/
theorem untypedCapInCNode_of_threadSlots {st : SystemState}
    (h : ∀ (oid : SeLe4n.ObjId) (t : TCB) (s : SeLe4n.Slot) (c : Capability) (u : SeLe4n.ObjId),
      st.objects[oid]? = some (.tcb t) → t.spaceSlotCap s = some c →
      c.target = .object u → st.getUntyped? u = none) (r : SlotRef) :
    untypedCapInCNode st r := by
  intro c u ut hc ht hu
  rw [SystemState.slotCapAt_eq_bind] at hc
  cases hO : st.objects[r.cnode]? with
  | none => rw [hO] at hc; cases hc
  | some o =>
    rw [hO] at hc
    simp only [Option.bind_some] at hc
    cases o with
    | cnode cn => exact ⟨cn, rfl⟩
    | tcb t => rw [h r.cnode t r.slot c u hO hc ht] at hu; cases hu
    | _ => simp [KernelObject.slotCap] at hc

/-- A start writes one thread and no capability slot. -/
theorem startInitialThreadOnCore_untypedCapInCNode (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) {r : SlotRef} (h : untypedCapInCNode st r) :
    untypedCapInCNode (startInitialThreadOnCore st tid) r := by
  intro c u ut hc ht hu
  rw [startInitialThreadOnCore_getUntyped? st tid hInv] at hu
  have hc0 := (startInitialThreadOnCore_slotCapAt_of_ne_none st tid hInv r
    (by rw [hc]; exact Option.some_ne_none _)).symm.trans hc
  obtain ⟨cn, hO⟩ := h c u ut hc0 ht hu
  exact ⟨cn, startInitialThreadOnCore_objects_of_nonTcb st tid hInv _ _ (fun _ e => by cases e) hO⟩

theorem installIrqNodes_untypedCapInCNode {n : Nat} {ist : IntermediateState}
    (hFresh : irqNodesFresh n ist.state = true) {r : SlotRef} (h : untypedCapInCNode ist.state r) :
    untypedCapInCNode (installIrqNodes n ist).state r := by
  intro c u ut hc ht hu
  rw [installIrqNodes_slotCapAt hFresh] at hc
  rw [installIrqNodes_getUntyped? hFresh] at hu
  obtain ⟨cn, hO⟩ := h c u ut hc ht hu
  rcases installIrqNodes_objects_cases hFresh r.cnode with e | ⟨e0, -⟩
  · exact ⟨cn, e.trans hO⟩
  · rw [e0] at hO; cases hO

theorem installRootServer_untypedCapInCNode (config : PlatformConfig) (ist : IntermediateState)
    {r : SlotRef} (h : untypedCapInCNode ist.state r) :
    untypedCapInCNode (installRootServer config ist).state r := by
  intro c u ut hc ht hu
  rw [installRootServer_getUntyped?] at hu
  rcases installRootServer_slotCapAt_some config ist r c hc with h0 | ⟨-, o, ho, h0, -⟩ |
      ⟨-, core, rfl⟩
  · obtain ⟨cn, hO⟩ := h c u ut h0 ht hu
    rcases installRootServer_objects_cases config ist r.cnode with e | ⟨_, _, hc' | hc' | hc' | hc'⟩
    · exact ⟨cn, e.trans hO⟩
    · rw [hO] at hc'; cases hc'.1
    · obtain ⟨vs, e, -⟩ := hc'; rw [hO] at e; cases e
    · obtain ⟨cn0, asid, -, e⟩ := hc'; exact ⟨_, e⟩
    · obtain ⟨t, -, e, -⟩ := hc'; rw [hO] at e; cases e
  · rw [ho] at ht; cases ht
    rw [SystemState.getUntyped?_eq_bind, h0] at hu; cases hu
  · cases ht

/-- **WS-UC UC8: every untyped capability the started boot leaves is full**:
its free index is its untyped's size, as seL4's boot leaves it. -/
theorem bootFromPlatformCheckedStartedFor_untypedCapsFull
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    ∀ r, untypedCapFullAt ist.state r := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  have hFresh := bootFromPlatformCheckedStartedFor_irqNodesFresh cores config base started hBase hStart
  have hSole := startInitialThreads_untypedCapUnique _ _ _ hStart
    (bootFromPlatformCheckedWithIdleThreadsFor_ok_untypedCapUnique cores config base hBase)
  obtain ⟨hListed0, hLive0, hUnique0, hNamedU0⟩ := installIrqNodes_linkInputs hFresh _
    (startInitialThreads_bootSlotsListed _ _ _ _ hStart
      (bootFromPlatformCheckedWithIdleThreadsFor_bootSlotsListed cores config base hBase))
    (startInitialThreads_capabilitiesLive _ _ _ hStart
      (bootFromPlatformCheckedWithIdleThreadsFor_ok_capabilitiesLive cores config base hBase))
    hSole
    (startInitialThreads_untypedNamed _ _ _ hStart
      (bootFromPlatformCheckedWithIdleThreadsFor_ok_untypedNamed cores config base hBase))
  obtain ⟨hListed1, -, -, -⟩ :=
    installRootServer_linkInputs config _ hListed0 hLive0 hUnique0 hNamedU0
  have hCN : ∀ r, untypedCapInCNode started.state r :=
    startInitialThreads_induct₂ (fun i => ∀ r, untypedCapInCNode i.state r)
      (fun i tid scId _ hP r => by
        have hInv := i.hAllTables.objects.1
        intro c u ut hc ht hu
        rw [bindInitialContext_state, bindInitialContextOnCore_getUntyped? _ _ _ hInv] at hu
        rw [bindInitialContext_state, bindInitialContextOnCore_slotCapAt _ _ _ hInv] at hc
        obtain ⟨cn, hO⟩ := hP r c u ut hc ht hu
        exact ⟨cn, bindInitialContextOnCore_objects_of_other _ _ _ hInv _ _ (fun _ e => by cases e)
          (fun _ e => by cases e) hO⟩)
      (fun i tid _ hP r => startInitialThreadOnCore_untypedCapInCNode i.state tid
        i.hAllTables.objects.1 (hP r))
      _ _ _ hStart (untypedCapInCNode_of_threadSlots
        (bootFromPlatformCheckedWithIdleThreadsFor_ok_threadSlotsNameNoUntyped cores config base hBase))
  have hCNX : ∀ r, untypedCapInCNode (installRootServer config (installIrqNodes (irqNodeLineCount config) started)).state r := fun r =>
    installRootServer_untypedCapInCNode config _ (installIrqNodes_untypedCapInCNode hFresh (hCN r))
  have hFull : ∀ r, untypedCapFullAt (markBootUntypedsFull config (installRootServer config (installIrqNodes (irqNodeLineCount config) started))).state r := by
    rw [markBootUntypedsFull_state]
    exact markUntypedsFull_full _ _ (installRootServer config (installIrqNodes (irqNodeLineCount config) started)).hAllTables.objects.1 fun r c u ut hc ht hu =>
      ⟨hListed1 r (by rw [hc]; exact Option.some_ne_none _), hCNX r c u ut hc ht hu⟩
  have hA := linkBootCapabilities_agree config (markBootUntypedsFull config (installRootServer config (installIrqNodes (irqNodeLineCount config) started)))
  intro r c u ut hc ht hu
  rw [hA.slotCapAt] at hc
  rw [hA.getUntyped?] at hu
  exact hFull r c u ut hc ht hu

/-- WS-ZA ZA5.4 part 36: **the state the started boot installs satisfies the
untyped memory invariant.**  Every untyped capability is full, its free index
its untyped's size (`bootFromPlatformCheckedStartedFor_untypedCapsFull`, WS-UC
UC8), nothing is carved
(the tree is empty until the linking, which keeps its carve records) and no
untyped is named from two slots
(`bootFromPlatformCheckedWithIdleThreadsFor_ok_untypedCapUnique`); the starts
write no capability slot and no untyped, and the linking writes derivation links
and the tree alone. -/
theorem bootFromPlatformCheckedStartedFor_untypedMemoryInvariant
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    untypedMemoryInvariant ist.state := by
  have hK := (bootFromPlatformCheckedStartedFor_bootLinkedShape cores config ist
    h).2.2.2.2.2.2.2.1.2.2.2.2.2.2
  have hFull := bootFromPlatformCheckedStartedFor_untypedCapsFull cores config ist h
  have hIdx : untypedFreeIndexInvariant ist.state := fun r c oid ut hc ht hO => by
    unfold UntypedObject.freeIndexValid
    exact Nat.le_of_eq (hFull r c oid ut hc ht ((SystemState.getUntyped?_eq_some_iff _ _ _).mpr hO))
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  have hSole := startInitialThreads_untypedCapUnique _ _ _ hStart
    (bootFromPlatformCheckedWithIdleThreadsFor_ok_untypedCapUnique cores config base hBase)
  have hFresh := bootFromPlatformCheckedStartedFor_irqNodesFresh cores config base started hBase hStart
  have hCI : ∀ r, (installIrqNodes (irqNodeLineCount config) started).state.slotCapAt r =
      started.state.slotCapAt r := fun r => congrFun (installIrqNodes_slotCapAt hFresh) r
  have hUI := installIrqNodes_getUntyped? hFresh (n := irqNodeLineCount config) (ist := started)
  have hMF := markBootUntypedsFull_frame config (installRootServer config (installIrqNodes (irqNodeLineCount config) started))
  have hA := linkBootCapabilities_agree config (markBootUntypedsFull config (installRootServer config (installIrqNodes (irqNodeLineCount config) started)))
  have hBack : ∀ {r u}, SystemState.untypedCapAt
      (linkBootCapabilities config (markBootUntypedsFull config (installRootServer config (installIrqNodes (irqNodeLineCount config) started)))).state.slotCapAt
      (linkBootCapabilities config (markBootUntypedsFull config (installRootServer config (installIrqNodes (irqNodeLineCount config) started)))).state.getUntyped? r u →
      SystemState.untypedCapAt started.state.slotCapAt started.state.getUntyped? r u :=
    fun {r u} ⟨c, hc, ht, hu⟩ => by
      obtain ⟨c', hc', ht', hu'⟩ := installRootServer_untypedCapAt config _ r u
        ((hMF.untypedCapAt r u).mp ⟨c, (hA.slotCapAt r).symm.trans hc, ht, hA.getUntyped? ▸ hu⟩)
      exact ⟨c', (hCI r).symm.trans hc', ht', hUI ▸ hu'⟩
  exact untypedMemoryInvariant_of_pristine hIdx
    (fun u => by rw [hK]; rfl)
    (fun u r r' hr hr' => hSole u r r' (hBack hr) (hBack hr'))

/-- **WS-UC UC8: the started boot's untyped regions are cleared from each
capability's free index**, vacuously: the boot hands every untyped capability
out full (`bootFromPlatformCheckedStartedFor_untypedCapsFull`, seL4's
`MAX_FREE_INDEX`), so no byte of any region lies above an index, and the first
retype through each capability resets the region before it carves. -/
theorem bootFromPlatformCheckedStartedFor_untypedRegionsCleared
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    untypedRegionsCleared ist.state := by
  have hFull := bootFromPlatformCheckedStartedFor_untypedCapsFull cores config ist h
  intro r c oid ut hc ht hO _ a h1 h2
  have hE := hFull r c oid ut hc ht ((SystemState.getUntyped?_eq_some_iff _ _ _).mpr hO)
  exact absurd h2 (by omega)

/-- A step that keeps every untyped record keeps every region inside the
address space. -/
theorem untypedRegionsFit_of_getUntyped {st st' : SystemState}
    (hU : st'.getUntyped? = st.getUntyped?) (h : untypedRegionsFit st) : untypedRegionsFit st' :=
  fun oid u hO => h oid u ((SystemState.getUntyped?_eq_some_iff _ _ _).mp
    (hU ▸ (SystemState.getUntyped?_eq_some_iff _ _ _).mpr hO))

/-- **WS-UC UC8**: the starts keep every region inside the address space: they
keep every untyped record. -/
theorem startInitialThreads_untypedRegionsFit (L : List InitialThread)
    (ist ist' : IntermediateState) (h : startInitialThreads L ist = .ok ist')
    (hL : untypedRegionsFit ist.state) : untypedRegionsFit ist'.state :=
  startInitialThreads_induct₂ (fun i => untypedRegionsFit i.state)
    (fun i tid scId _ hP => untypedRegionsFit_of_getUntyped
      (bindInitialContextOnCore_getUntyped? i.state tid scId i.hAllTables.objects.1) hP)
    (fun i tid _ hP => by
      show untypedRegionsFit (startInitialThreadOnCore i.state tid)
      exact untypedRegionsFit_of_getUntyped
        (startInitialThreadOnCore_getUntyped? i.state tid i.hAllTables.objects.1) hP)
    L ist ist' h hL

/-- **WS-UC UC8: every untyped the started boot holds ends inside the address
space**: the boot checks it of every configured untyped
(`untypedEndsInAddressSpace`), and no later stage writes an untyped record. -/
theorem bootFromPlatformCheckedStartedFor_untypedRegionsFit
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    untypedRegionsFit ist.state := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  have hFresh := bootFromPlatformCheckedStartedFor_irqNodesFresh cores config base started hBase hStart
  have hS := startInitialThreads_untypedRegionsFit _ _ _ hStart
    (bootFromPlatformCheckedWithIdleThreadsFor_ok_untypedRegionsFit cores config base hBase)
  have hMF := markBootUntypedsFull_frame config
    (installRootServer config (installIrqNodes (irqNodeLineCount config) started))
  have hA := linkBootCapabilities_agree config (markBootUntypedsFull config
    (installRootServer config (installIrqNodes (irqNodeLineCount config) started)))
  refine untypedRegionsFit_of_getUntyped hA.getUntyped? ?_
  intro oid u hU
  exact untypedRegionsFit_of_getUntyped (installRootServer_getUntyped? config _)
    (untypedRegionsFit_of_getUntyped (installIrqNodes_getUntyped? hFresh) hS) oid u
    ((hMF.other oid _ (fun _ e => by cases e)).mp hU)

/-- **WS-SX SX5.3 (D15): the end-to-end bridge for the state the boot entry
installs** — the started boot's state with the physical writes it owes
performed and its ledger drained (`drainBootPhysicalWrites`,
`Platform.FFI.bootAndInitialiseFromPlatformOn`) satisfies the bundle. -/
theorem bootToRuntime_invariantBridge_installed
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (hNodup : cores.Nodup)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    Architecture.proofLayerInvariantBundle (drainBootPhysicalWrites ist).state :=
  proofLayerInvariantBundle_drainBootPhysicalWrites ist
    (bootFromPlatformCheckedStartedFor_proofLayerInvariantBundle cores hNodup config ist h)

/-- **WS-BP BP7.11**: the started boot dispatches nothing — every core's current
slot is still `none`, so each core's first scheduling point is what selects. -/
theorem bootFromPlatformCheckedStartedFor_currentOnCore
    (cores : List SeLe4n.Kernel.Concurrency.CoreId)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    ist.state.scheduler.currentOnCore c = none := by
  obtain ⟨_, _, _, _, ⟨rq, re, rp, hSch⟩, _⟩ :=
    bootFromPlatformCheckedStartedFor_bootLinkedShape cores config ist h
  rw [hSch]
  exact (default_state_perCoreInitialized c).1

-- ============================================================================
-- §4  The classification, the started threads, and what the stage frames
-- ============================================================================

/-- **WS-BP BP7.11**: **every named thread is started** — queued on some core
and stored `.Ready` — on the state a successful stage leaves.  Each start
starts its own thread (`Kernel.startInitialThreadOnCore_threadStarted`) and
leaves every earlier one started
(`Kernel.startInitialThreadOnCore_preserves_threadStarted`). -/
theorem startInitialThreads_ok_started :
    ∀ (L : List InitialThread) (ist ist' : IntermediateState),
      ist.state.runQueueRefined →
      startInitialThreads L ist = .ok ist' → ∀ it ∈ L, threadStarted ist'.state it.thread := by
  intro L
  induction L with
  | nil => intro _ _ _ _ it hMem; cases hMem
  | cons it rest ih =>
    intro ist ist' hR h it' hMem
    unfold startInitialThreads at h
    split at h
    · rename_i hA
      have hA2 := initialThreadAdmitted_startable_bound ist.hAllTables.objects.1 hA
      have hInvB := (bindInitialContext ist it.thread it.context).hAllTables.objects.1
      have hRB := bindInitialContextOnCore_runQueueRefined ist.state it.thread it.context
        ist.hAllTables.objects.1 hR
      rcases List.mem_cons.mp hMem with rfl | hRest
      · exact startInitialThreads_induct₂ (fun i => threadStarted i.state it'.thread)
          (fun i t sc _ hP => bindInitialContextOnCore_preserves_threadStarted _ t sc
            i.hAllTables.objects.1 hP)
          (fun i t hs hP => startInitialThreadOnCore_preserves_threadStarted hs i.hAllTables.objects.1 hP)
          rest _ _ h (startInitialThreadOnCore_threadStarted hA2 hInvB hRB)
      · exact ih _ _ (startInitialThreadOnCore_runQueueRefined _ _ hInvB hRB) h it' hRest
    · cases h

/-- **WS-BP BP7.11**: ...on the started boot, every thread the configuration
names. -/
theorem bootFromPlatformCheckedStartedFor_started
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    ∀ it ∈ config.initialThreads, threadStarted ist.state it.thread := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  obtain ⟨_, _, _, _, _, hRun, _⟩ := bootFromPlatformCheckedWithIdleThreadsFor_bootStartShape cores
    config base hBase
  have hFresh := bootFromPlatformCheckedStartedFor_irqNodesFresh cores config base started hBase hStart
  exact fun tid hT => threadStarted_of_agree (linkBootCapabilities_agree config _)
    (markBootUntypedsFull_threadStarted config _ (installRootServer_threadStarted
      (installIrqNodes_threadStarted hFresh (startInitialThreads_ok_started _ _ _ hRun hStart tid hT))))

/-- **WS-BP BP7.11**: **the started boot keeps the full thread-state
classification** — the idle boot's (`bootFromPlatformCheckedWithIdleThreads_threadStateConsistent`)
carried across every start, which stores a started thread `.Ready` exactly as
it queues it. -/
theorem bootFromPlatformCheckedStartedFor_allCores_threadStateConsistent
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor SeLe4n.Kernel.Concurrency.allCores config = .ok ist) :
    threadStateConsistent ist.state := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok _ config ist h
  obtain ⟨_, _, _, _, _, hRun, _⟩ := bootFromPlatformCheckedWithIdleThreadsFor_bootStartShape _
    config base hBase
  have hFresh := bootFromPlatformCheckedStartedFor_irqNodesFresh _ config base started hBase hStart
  rw [bootFromPlatformCheckedWithIdleThreadsFor_allCores] at hBase
  refine threadStateConsistent_of_agree (linkBootCapabilities_agree config _)
    (linkBootCapabilities_scheduler config _)
    (markBootUntypedsFull_threadStateConsistent config _
      (installRootServer_threadStateConsistent (installIrqNodes_threadStateConsistent hFresh ?_)))
  exact (startInitialThreads_induct₂ (fun i => i.state.runQueueRefined ∧ threadStateConsistent i.state)
    (fun i t sc _ hP => ⟨bindInitialContextOnCore_runQueueRefined _ _ _ i.hAllTables.objects.1 hP.1,
      bindInitialContextOnCore_preserves_threadStateConsistent _ _ _ i.hAllTables.objects.1 hP.2⟩)
    (fun i t hs hP => ⟨startInitialThreadOnCore_runQueueRefined _ _ i.hAllTables.objects.1 hP.1,
      startInitialThreadOnCore_preserves_threadStateConsistent hs i.hAllTables.objects.1 hP.1 hP.2⟩)
    _ _ _ hStart ⟨hRun, bootFromPlatformCheckedWithIdleThreads_threadStateConsistent config base hBase⟩).2

/-- **WS-BP BP7.11**: ...and with it the inactive-flag relation the live
decisions read. -/
theorem bootFromPlatformCheckedStartedFor_allCores_threadInactiveFlagConsistent
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor SeLe4n.Kernel.Concurrency.allCores config = .ok ist) :
    threadInactiveFlagConsistent ist.state :=
  threadStateConsistent_implies_threadInactiveFlagConsistent _
    (bootFromPlatformCheckedStartedFor_allCores_threadStateConsistent config ist h)

/-- **The start of a startable thread is a run-queue stage off the contexts it
holds** (WS-ZA ZA6.33): the `.Ready` mark leaves its run links alone, and the
wake that follows queues a thread no core runs, now active.  The mark
unsuspends the thread, so a context it holds has its refill obligations read
anew (`RunQueueFrameStage.updateTcb_heldBy`). -/
theorem startInitialThreadOnCore_runQueueStage (st : SystemState) (tid : SeLe4n.ThreadId)
    (hs : initialThreadStartable st tid = true) :
    SystemState.RunQueueFrameStage (SystemState.HeldBy st tid) st
      (startInitialThreadOnCore st tid) :=
  SystemState.RunQueueFrameStage.of_invExt fun hInv => by
    obtain ⟨tcb, hT, -, -, -, hRun⟩ := initialThreadStartable_spec hs
    unfold startInitialThreadOnCore
    refine (SystemState.RunQueueFrameStage.updateTcb_heldBy st tid
      (f := fun t => { t with threadState := .Ready }) (fun _ _ => rfl)).trans
      ((enqueueRunnableOnCore_runQueueStage _ _ tid ?_ ?_
        (fun x hx => by
          rw [SystemState.updateTcb_getTcb?_self _ _ _ hInv, hT] at hx
          cases hx; exact homedOn_determineTargetCore st tid tcb hT)).toFrame _)
    · have h0 : st.currentNowhere tid := fun c hc => by
        simp only [runningOnSomeCore, SeLe4n.Kernel.Concurrency.allCores,
          List.any_eq_false] at hRun
        exact hRun c (List.mem_finRange c) (by simp [hc])
      exact SystemState.currentNowhere.of_scheduler_eq
        (by rw [SystemState.updateTcb_scheduler]) h0
    · refine ⟨{ tcb with threadState := .Ready }, ?_, by simp [TCB.Active]⟩
      rw [SystemState.updateTcb_getTcb?_self _ _ _ hInv, hT]; rfl

/-- **The started boot keeps every current thread off the run queues** — the
idle boot's `currentDequeuedUnique`
(`bootFromPlatformCheckedWithIdleThreads_currentDequeuedUnique`) carried across
every start, each a run-queue stage. -/
theorem bootFromPlatformCheckedStartedFor_allCores_currentDequeuedUnique
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor SeLe4n.Kernel.Concurrency.allCores config = .ok ist) :
    ist.state.runQueueRefined ∧ ist.state.currentDequeuedUnique := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok _ config ist h
  obtain ⟨_, _, _, _, _, hRun, _⟩ := bootFromPlatformCheckedWithIdleThreadsFor_bootStartShape _
    config base hBase
  have hFresh := bootFromPlatformCheckedStartedFor_irqNodesFresh _ config base started hBase hStart
  rw [bootFromPlatformCheckedWithIdleThreadsFor_allCores] at hBase
  have hA := linkBootCapabilities_agree config (markBootUntypedsFull config
    (installRootServer config (installIrqNodes (irqNodeLineCount config) started)))
  have hSch : (linkBootCapabilities config (markBootUntypedsFull config (installRootServer config
      (installIrqNodes (irqNodeLineCount config) started)))).state.scheduler =
      started.state.scheduler :=
    (linkBootCapabilities_scheduler config _).trans ((markBootUntypedsFull_scheduler _ _).trans
      ((installRootServer_scheduler _ _).trans (installIrqNodes_scheduler _ _)))
  have hTcb := installIrqNodes_getTcb? hFresh
  have hRL : ∀ c t, (linkBootCapabilities config (markBootUntypedsFull config (installRootServer config
      (installIrqNodes (irqNodeLineCount config) started)))).state.runLinkOn c t =
      started.state.runLinkOn c t := fun c t =>
    (runLinkOn_of_agree hA c t).trans ((markBootUntypedsFull_runLinkOn _ _ c t).trans
      ((installRootServer_runLinkOn _ _ c t).trans (SystemState.runLinkOn_of_getTcb? (hTcb t) c)))
  suffices hP : started.state.runQueueRefined ∧ started.state.currentDequeuedUnique from
    ⟨SystemState.runQueueRefined_of_frame hRL (by rw [hSch]) (by rw [hSch]) hP.1,
     SystemState.currentDequeuedUniqueExcept_of_eq (by rw [hSch]) hRL
      ((((SystemState.StateMono.of_getTcb hTcb).trans (installRootServer_stateMono _ _)).trans
        (markBootUntypedsFull_stateMono _ _)).trans (stateMono_of_agree hA)) hP.2⟩
  exact startInitialThreads_induct₂
    (fun i => i.state.runQueueRefined ∧ i.state.currentDequeuedUnique)
    (fun i t sc _ hP => ⟨bindInitialContextOnCore_runQueueRefined _ _ _ i.hAllTables.objects.1 hP.1,
      bindInitialContextOnCore_currentDequeuedUnique _ _ _ i.hAllTables.objects.1 hP.2⟩)
    (fun i t hs hP => by
      have hS := startInitialThreadOnCore_runQueueStage _ _ hs
      have hR' := (hS.1.links i.hAllTables.objects.1 hP.1).2
      exact ⟨hR', hS.2.1 none i.hAllTables.objects.1 hP.1 hR' hP.2⟩)
    _ _ _ hStart
    ⟨hRun, bootFromPlatformCheckedWithIdleThreads_currentDequeuedUnique config base hBase⟩

/-- **WS-BP BP7.11** (frame): the starts write the object store and the
scheduler, and nothing else — the machine the boot configured is the machine it
installs. -/
theorem startInitialThreads_machine :
    ∀ (L : List InitialThread) (ist ist' : IntermediateState),
      startInitialThreads L ist = .ok ist' → ist'.state.machine = ist.state.machine := by
  intro L ist ist' h
  exact startInitialThreads_induct₂ (fun i => i.state.machine = ist.state.machine)
    (fun i tid scId _ hP => by
      show (bindInitialContextOnCore i.state tid scId).machine = _
      rw [bindInitialContextOnCore_machine]; exact hP)
    (fun i t _ hP => by
      show (startInitialThreadOnCore i.state t).machine = _
      rw [startInitialThreadOnCore_frame i.state t]; exact hP)
    L ist ist' h rfl

/-- **WS-BP BP7.11** (frame): every object that is neither a TCB nor a
scheduling context is where the idle boot put it. -/
theorem startInitialThreads_objects_of_nonTcb (L : List InitialThread)
    (ist ist' : IntermediateState) (h : startInitialThreads L ist = .ok ist')
    (k : SeLe4n.ObjId) (obj : KernelObject) (hNot : ∀ t, obj ≠ .tcb t)
    (hNotSc : ∀ sc, obj ≠ .schedContext sc)
    (hObj : ist.state.objects[k]? = some obj) :
    ist'.state.objects[k]? = some obj :=
  startInitialThreads_induct₂ (fun i => i.state.objects[k]? = some obj)
    (fun i _ _ _ hP => bindInitialContextOnCore_objects_of_other _ _ _ i.hAllTables.objects.1 _ _
      hNot hNotSc hP)
    (fun i _ _ hP => startInitialThreadOnCore_objects_of_nonTcb _ _ i.hAllTables.objects.1 _ _ hNot hP)
    L ist ist' h hObj

/-- **WS-BP BP7.11** (frame): every thread that resolved still resolves. -/
theorem startInitialThreads_getTcb?_isSome (L : List InitialThread)
    (ist ist' : IntermediateState) (h : startInitialThreads L ist = .ok ist')
    (t : SeLe4n.ThreadId) (hT : (ist.state.getTcb? t).isSome = true) :
    (ist'.state.getTcb? t).isSome = true :=
  startInitialThreads_induct₂ (fun i => (i.state.getTcb? t).isSome = true)
    (fun i _ _ _ hP => bindInitialContextOnCore_getTcb?_isSome _ _ _ i.hAllTables.objects.1 _ hP)
    (fun i _ _ hP => startInitialThreadOnCore_getTcb?_isSome _ _ _ i.hAllTables.objects.1 hP)
    L ist ist' h hT

/-- **WS-BP BP7.11**: the labeling's declared witnesses, installed on the idle
boot, are installed on the started one. -/
theorem startInitialThreads_preserves_declaredWitnessesInstalled (L : List InitialThread)
    (ist ist' : IntermediateState) (h : startInitialThreads L ist = .ok ist')
    (ctx : LabelingContext) (hW : declaredWitnessesInstalled ist.state ctx = true) :
    declaredWitnessesInstalled ist'.state ctx = true := by
  unfold declaredWitnessesInstalled at hW ⊢
  cases hSep : ctx.separatedThreads with
  | none => rw [hSep] at hW; exact hW
  | some p =>
    rw [hSep] at hW
    simp only [Bool.and_eq_true] at hW ⊢
    exact ⟨startInitialThreads_getTcb?_isSome L ist ist' h _ hW.1,
      startInitialThreads_getTcb?_isSome L ist ist' h _ hW.2⟩

/-- **WS-SX SX60.1**: a reading of an object that cannot tell a thread from the
thread a start leaves reads the same after the start. -/
theorem startInitialThreadOnCore_reader {α : Type} (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) (F : Option KernelObject → α)
    (hT : ∀ t t' : TCB, (t'.withoutRunLinks = t.withoutRunLinks ∨
       t'.withoutRunLinks = ({ t with threadState := .Ready } : TCB).withoutRunLinks ∨
       t'.withoutRunLinks = (startedThread t).withoutRunLinks) →
      F (some (.tcb t')) = F (some (.tcb t))) (k : SeLe4n.ObjId) :
    F ((startInitialThreadOnCore st tid).objects[k]?) = F (st.objects[k]?) := by
  cases hO : (startInitialThreadOnCore st tid).objects[k]? with
  | none =>
    cases hP : st.objects[k]? with
    | none => rfl
    | some o =>
      exact absurd hO (startInitialThreadOnCore_objects_ne_none st tid hInv k (by rw [hP]; simp))
  | some o =>
    rcases startInitialThreadOnCore_objects_cases st tid hInv k o hO with e | ⟨t, t', e, rfl, hw⟩
    · rw [e]
    · rw [e]; exact hT t t' hw

/-- A thread's word read through the store. -/
theorem getTcb?_map_eq_objects {β : Type} (st : SystemState) (t : SeLe4n.ThreadId) (f : TCB → β) :
    (st.getTcb? t).map f =
      (match st.objects[t.toObjId]? with | some (.tcb x) => some (f x) | _ => none) := by
  unfold SystemState.getTcb?
  cases st.objects[t.toObjId]? with
  | none => rfl
  | some o => cases o <;> rfl

/-- **WS-SX SX60.1**: a start of one pair leaves another pair, of another thread
and another context, admitted: the bind writes only its own thread and
context, and the start only its own thread off its binding. -/
theorem initialThreadAdmitted_of_start_ne (ist : IntermediateState) {it it' : InitialThread}
    (hT : it'.thread ≠ it.thread) (hC : it'.context ≠ it.context)
    (h : initialThreadAdmitted ist.state it' = true) :
    initialThreadAdmitted (startInitialThread ist it).state it' = true := by
  have hInv := ist.hAllTables.objects.1
  have hInv1 := bindInitialContextOnCore_preserves_objects_invExt ist.state it.thread it.context hInv
  rw [startInitialThread_state]
  unfold initialThreadAdmitted at h ⊢
  obtain ⟨hB, hS⟩ := (Bool.and_eq_true _ _).mp h
  rw [Bool.and_eq_true]
  refine ⟨?_, initialThreadStartable_of_start_ne hT hInv1
    (by rw [initialThreadStartable_bind _ _ _ hInv]; exact hS)⟩
  -- the bind's own question: the slice, the context's word and the thread's
  let S := startInitialThreadOnCore (bindInitialContextOnCore ist.state it.thread it.context) it.thread
  obtain ⟨rq, re, rp, hSch⟩ := startInitialThreadOnCore_scheduler_runQueueOnly
    (bindInitialContextOnCore ist.state it.thread it.context) it.thread
  have hSl : S.scheduler.configDefaultTimeSlice = ist.state.scheduler.configDefaultTimeSlice := by
    show (startInitialThreadOnCore _ _).scheduler.configDefaultTimeSlice = _
    rw [hSch, bindInitialContextOnCore_scheduler]
  have hSc : S.getSchedContext? it'.context = ist.state.getSchedContext? it'.context := by
    have e := bindInitialContextOnCore_getSchedContext? ist.state it.thread it.context hInv it'.context
    rw [ite_eq_right hC] at e
    rw [← e]
    unfold SystemState.getSchedContext?
    exact startInitialThreadOnCore_reader _ it.thread hInv1
      (fun o => match o with | some (.schedContext sc) => some sc | _ => none) (fun _ _ _ => rfl) _
  have hTc : (S.getTcb? it'.thread).map (·.scBindingScCode) =
      (ist.state.getTcb? it'.thread).map (·.scBindingScCode) := by
    have e1 : (S.getTcb? it'.thread).map (·.scBindingScCode) =
        ((bindInitialContextOnCore ist.state it.thread it.context).getTcb? it'.thread).map
          (·.scBindingScCode) := by
      rw [getTcb?_map_eq_objects, getTcb?_map_eq_objects]
      exact startInitialThreadOnCore_reader _ it.thread hInv1
        (fun o => match o with | some (.tcb x) => some x.scBindingScCode | _ => none)
        (fun t t' hw => by
          show some t'.scBindingScCode = some t.scBindingScCode
          rcases hw with hw | hw | hw <;>
          exact congrArg some (TCB.proj_eq_of_withoutRunLinks_eq TCB.scBindingScCode hw)) _
    rw [e1, bindInitialContextOnCore_getTcb? _ _ _ hInv, Option.map_map]
    congr 1; funext x; simp [boundAt, hT]
  unfold initialContextBindable at hB ⊢
  rw [hSl, hSc, hTc]
  exact hB

/-- **WS-BP BP7.11, WS-SX SX60.1**: a list of pairs of distinct threads and
distinct contexts, each admitted on the state the stage begins from, is started
in full — the stage is the fold of the start, with no refusal. -/
theorem startInitialThreads_eq_foldl :
    ∀ (L : List InitialThread) (ist : IntermediateState), (L.map (·.thread)).Nodup →
      (L.map (·.context)).Nodup →
      (∀ it ∈ L, initialThreadAdmitted ist.state it = true) →
      startInitialThreads L ist = .ok (L.foldl startInitialThread ist) := by
  intro L
  induction L with
  | nil => intro _ _ _ _; rfl
  | cons it rest ih =>
    intro ist hNT hNC hAll
    have hHead := hAll it (List.mem_cons_self ..)
    unfold startInitialThreads
    rw [ite_eq_left hHead, List.foldl_cons]
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hNT hNC
    apply ih _ hNT.2 hNC.2
    intro it' hMem
    exact initialThreadAdmitted_of_start_ne ist
      (fun e => hNT.1 ⟨it', hMem, e⟩) (fun e => hNC.1 ⟨it', hMem, e⟩)
      (hAll it' (List.mem_cons_of_mem _ hMem))

/-- **WS-BP BP7.11**: **on the all-cores idle boot, a configured thread is
startable** exactly when its own record allows it — a positive time
slice.  Everything else is the boot's: the thread resolves, it is on no
queue (the idle boot queues nothing) and on no current slot, and the idle boot's classification makes it
`.Inactive` because it is unplaced and `.ready`. -/
theorem bootFromPlatformCheckedWithIdleThreads_initialThreadStartable
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedWithIdleThreads config = .ok ist)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (hT : ist.state.getTcb? tid = some tcb)
    (hNotIdle : ∀ c, tid ≠ idleThreadId c) (hLk : tid.isLinkable = true)
    (hSlice : 0 < tcb.timeSlice) :
    initialThreadStartable ist.state tid = true := by
  have hRun : runningOnSomeCore ist.state tid = false := by
    unfold runningOnSomeCore
    rw [List.any_eq_false]
    intro c _
    rw [bootFromPlatformCheckedWithIdleThreads_currentAllNone config ist h c]
    simp
  have hQ : runnableOnSomeCore ist.state tid = false := by
    unfold runnableOnSomeCore
    rw [List.any_eq_false]
    intro c _ hMem
    rw [(bootFromPlatformCheckedWithIdleThreads_runQueueRefined config ist h c).queuedOn] at hMem
    exact bootFromPlatformCheckedWithIdleThreads_not_mem_runQueueOnCore config ist h c tid
      ((SeLe4n.Kernel.RunQueue.mem_toList_iff_mem _ _).mpr hMem)
  have hI : isIdleThreadId tid = false := by
    cases hI : isIdleThreadId tid
    · rfl
    · obtain ⟨c, hc⟩ := (isIdleThreadId_iff tid).mp hI
      exact absurd hc (hNotIdle c)
  have hObj := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
  have hCons := bootFromPlatformCheckedWithIdleThreads_threadStateConsistent config ist h _ _ hObj
  rw [← bootFromPlatformCheckedWithIdleThreadsFor_allCores] at h
  have hIpc := (bootFromPlatformCheckedWithIdleThreadsFor_ok_tcb_quiescent _ config ist h _ _ hObj).1
  have hInactive : tcb.threadState = .Inactive := by
    rw [hCons]
    unfold inferThreadState threadRunningOnSomeCore threadQueuedOnSomeCore
    have hEta : (⟨tid.toObjId.word⟩ : SeLe4n.ThreadId) = tid := rfl
    rw [hEta, hRun, hQ, hI, hIpc]
    rfl
  unfold initialThreadStartable
  rw [hT, hRun, hQ, hI, hLk]
  simp [hInactive, hSlice]

/-- **WS-SX SX60.1**: **on the all-cores idle boot, a configured pair is
admitted** when its thread is startable there and its context is a configured
one, not an idle one: every configured thread and context is unbound
(`bootSafeObjectCheck`), so the bind may take them, and the bind moves nothing the start asks. -/
theorem bootFromPlatformCheckedWithIdleThreads_initialThreadAdmitted
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedWithIdleThreads config = .ok ist)
    (it : InitialThread) (tcb : TCB) (hT : ist.state.getTcb? it.thread = some tcb)
    (sc : SchedContext) (hS : ist.state.getSchedContext? it.context = some sc)
    (hNotIdle : ∀ c, it.thread ≠ idleThreadId c)
    (hNotIdleS : ∀ c, it.context ≠ idleSchedContextId c) (hLk : it.thread.isLinkable = true)
    (hSlice : 0 < tcb.timeSlice) (hNz : it.context.val ≠ 0 ∧ it.thread.word ≠ 0) :
    initialThreadAdmitted ist.state it = true := by
  have hBoot : 0 < ist.state.scheduler.configDefaultTimeSlice.toNat := by
    obtain ⟨-, -, -, -, ⟨rq, re, rp, hSch⟩, -⟩ := bootFromPlatformCheckedWithIdleThreadsFor_bootStartShape
      _ config ist ((bootFromPlatformCheckedWithIdleThreadsFor_allCores config).symm ▸ h)
    rw [hSch]
    show 0 < (default : SystemState).scheduler.configDefaultTimeSlice.toNat
    decide
  have hStart := bootFromPlatformCheckedWithIdleThreads_initialThreadStartable config ist h
    it.thread tcb hT hNotIdle hLk hSlice
  have hInv := ist.hAllTables.objects.1
  rw [← bootFromPlatformCheckedWithIdleThreadsFor_allCores] at h
  have hTq := (bootFromPlatformCheckedWithIdleThreadsFor_ok_tcb_quiescent _ config ist h _ _
    ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT)).2.1
    (fun c e => hNotIdle c (congrArg (fun o : SeLe4n.ObjId => (⟨o.word⟩ : SeLe4n.ThreadId)) e))
  have hSu : sc.boundThread = none := by
    rcases bootFromPlatformCheckedWithIdleThreadsFor_ok_schedContext_unbound _ config ist h _ sc
      ((SystemState.getSchedContext?_eq_some_iff _ _ _).mp hS) with h0 | ⟨c, -, hK, -⟩
    · exact h0
    · exact absurd (SeLe4n.SchedContextId.toObjId_injective _ _ hK) (hNotIdleS c)
  have hT0 : tcb.scBindingScCode = 0 := (SchedContextBinding.ofCodes_eq_unbound_iff _ _).mp hTq
  have hS0 : sc.boundThreadCode = 0 := by
    unfold SchedContext.boundThread SeLe4n.ThreadId.ofLinkCode at hSu
    split at hSu
    · assumption
    · cases hSu
  unfold initialThreadAdmitted initialContextBindable
  rw [hStart, hT, hS]
  simp [hNz.1, hNz.2, hBoot, hT0, hS0]

end SeLe4n.Platform.Boot
