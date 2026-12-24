-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Scheduler.Operations.PerCoreWake
import SeLe4n.Kernel.Lifecycle.Suspend
import SeLe4n.Kernel.Concurrency.Runtime

/-!
# What a core dispatches when an entry commits

* `computeCrossCoreSgis`: the `.reschedule` SGIs a transition's state difference
  owes the other cores, the specification the reschedule flags are proven to cover.
* `scheduleLocalSuccessor`: the dispatch of a core whose current thread left it.
* `dispatchVacatedCore`: the same step on the state alone.
* `deferResidentElsewhere`, `pokeReleasedResident`, `settleResidencyOnCore`: a
  thread whose registers still live on another core is not resumed until that
  core has saved them.
* `contextSwitchSites`: the sites that install a thread on a core.
-/

namespace SeLe4n.Kernel.PriorityInheritance

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (bootCoreId CoreId SgiKind)

-- ============================================================================
-- §12  SM5.F.4 — cross-core wake dispatch (the SM6 runtime firing layer)
-- ============================================================================
--
-- The per-core PIP transitions (§3/§4/§5) return the set of cross-core
-- `.reschedule` SGIs a boost warrants; SM5.I's runtime fires them.  This section is
-- the **dispatch** that pulls that firing forward: `computeCrossCoreSgis` derives the
-- SGIs from a transition's *state diff*.  Since KSC-1 PR C the commit seams fire the
-- reschedule flags instead (`rescheduleSgisFromFlags`), and the diff is the
-- specification the flags are proven to cover (`stepCovers`); the `BaseIO` combinator
-- below commits nothing new but *fires* a surfaced SGI over the FFI
-- (`Concurrency.fireCrossCoreSgis`).

/-- WS-SM SM5.F.4 / SM6.B: the per-object body of the diff-based dispatch — emits a
`.reschedule` SGI to a thread's *remote* home core iff its presence/bucket in that
core's run queue *changed* across `pre → post`.  Two material cases:

* a **wake / migration** — the thread became newly runnable on its home core (in
  `post`'s home run queue, not in `pre`'s).  This is the SM6.A endpoint-call
  receiver / SM6.B notification-waiter / bound-TCB wake: it leaves the effective
  priority unchanged, yet a freshly-runnable remote thread must be scheduled on its
  home core.  (The earlier priority-only gate dropped this SGI — the live wake
  arrived only at the home core's next timer tick.)
* a **re-bucketing / re-ranking** — the thread was already runnable on its home
  core but its *effective* priority, deadline or domain (`effectiveSchedParams`,
  all three components — audit closure: within-bucket selection is EDF, so a
  deadline-only change re-ranks the candidate without moving its bucket; and
  the selector admits only threads of the core's active domain, so a domain
  move can make a queued thread eligible) changed: a PIP boost (PR #811 P2-2)
  or a `schedContextConfigure` deadline or domain rewrite.  An *immaterial*
  rewrite (every component unchanged on an already-runnable thread) fires
  nothing.
* a **deschedule** (WS-SM SM6.E) — the thread was *actively current* on its remote
  home core in `pre` and in `post` is neither current nor queued there: a
  cross-core suspend/cancellation removed it, so the home core must be poked to
  stop executing it and dispatch a successor.  (Without this rule a live
  `.tcbSuspend` of a remote-running victim would leave that core executing the
  suspended thread until its next timer tick.)
* a **weakened current** (WS-SM SM6.E, PR #831 review 2 + audit closure) — the
  thread is still current on the same core in both `pre` and `post` but its
  claim to the CPU weakened: its effective priority *dropped* (a PIP-revert
  disinheritance), its effective deadline moved *later* (EDF re-ranking —
  `schedContextConfigure`) or its domain moved (`schedContextConfigure`; the
  running thread may have left the core's active domain): a ready thread on
  that core may now outrank the running choice, or the running one may no
  longer be eligible, so the core must re-run its scheduling decision.  A strengthening
  (priority raise / deadline pulled earlier) fires nothing (the running choice
  can only outrank strictly more), and a still-current thread is not in the
  run queue (dequeue-on-dispatch), so the queue rules never cover this case.

**Queue-branch precedence (audit note).**  A tid queued on its post-home
never reaches the CURRENT rules.  This is sound under today's transitions —
no single transition both removes a thread from being current on core A and
re-enqueues it on a different core's queue (suspend never re-enqueues; wakes
target non-current threads; migrating a *running* thread to a different
specific core is rejected) — but it is a precedence assumption, not a
theorem.  If such a transition is ever added, restructure this body to run
the current scan unconditionally and union the emissions.

**Scan completeness.**  The pre-current scan takes the FIRST core whose slot
holds the tid; completeness rests on `currentThreadUniqueAcrossCores`
(`Scheduler/Invariant/PerCore.lean`, audit closure) — a thread is current on
at most one core, so there is no second core to miss.

Factored out so the dispatch theorems reference it by name (the single object-store
read site, mirroring `waitersOf`'s raw iteration). -/
def crossCoreSgiBody (pre post : SystemState) (execCore : CoreId) (oid : ObjId)
    : Option (CoreId × SgiKind) :=
  match post.getObject? oid with
  | some (KernelObject.tcb tpost) =>
    match pre.getTcb? tpost.tid with
    | some tpre =>
      let home := SeLe4n.Kernel.determineTargetCore post tpost.tid
      if post.queuedOn home tpost.tid then
        -- QUEUE rules (wake / re-bucketing), home-keyed: a queued thread lives
        -- on its home core's run queue (the SM5.H.4 migration maintains this).
        -- A home on the executing core needs no poke (single-core inert); fire
        -- UNLESS the thread was already runnable on `home` (not a wake) AND its
        -- effective bucket is unchanged (not a re-bucketing).
        if home == execCore then none
        else if pre.queuedOn home tpost.tid
            && ((SeLe4n.Kernel.effectiveSchedParams pre tpre).1
                  == (SeLe4n.Kernel.effectiveSchedParams post tpost).1)
            && ((SeLe4n.Kernel.effectiveSchedParams pre tpre).2.1.val
                  == (SeLe4n.Kernel.effectiveSchedParams post tpost).2.1.val)
            && ((SeLe4n.Kernel.effectiveSchedParams pre tpre).2.2
                  == (SeLe4n.Kernel.effectiveSchedParams post tpost).2.2) then none
        else some (home, SgiKind.reschedule)
      else
        -- CURRENT rules (descheduled / weakened), keyed on the core the
        -- thread was ACTUALLY current on in `pre` (PR #831 review 4): an
        -- unbound thread can be current on a NON-home core (unbinding a
        -- running secondary-core thread is admitted, and its home reverts to
        -- boot — see `runningCoreOf?`), so keying these rules on `home` made
        -- a deschedule/deboost of such a thread invisible to the diff.
        match SeLe4n.Kernel.Concurrency.allCores.find? (fun c =>
            pre.scheduler.currentOnCore c == some tpost.tid) with
        | some preCur =>
          if preCur == execCore then none
          else if !(post.scheduler.currentOnCore preCur == some tpost.tid) then
            -- descheduled-current (WS-SM SM6.E): a cross-core cancellation
            -- removed the running victim — poke the core that was executing it.
            some (preCur, SgiKind.reschedule)
          else if ((SeLe4n.Kernel.effectiveSchedParams post tpost).1.val
                < (SeLe4n.Kernel.effectiveSchedParams pre tpre).1.val)
              || ((SeLe4n.Kernel.effectiveSchedParams pre tpre).2.1.val
                < (SeLe4n.Kernel.effectiveSchedParams post tpost).2.1.val)
              || ((SeLe4n.Kernel.effectiveSchedParams pre tpre).2.2
                != (SeLe4n.Kernel.effectiveSchedParams post tpost).2.2) then
            -- weakened-current (PR #831 review 2): still current, effective
            -- priority dropped, deadline later or domain moved — the running
            -- core must re-run its decision.  A raise fires nothing.
            some (preCur, SgiKind.reschedule)
          else none
        | none => none
    | none => none
  | _ => none

/-- WS-SM SM8.B (PR #861 review round 16): the cross-core `.reschedule` SGIs
warranted by a **changed `current` slot**, independent of any object.

`crossCoreSgiBody` is indexed by the post-state's object identifiers and opens by matching `post.objects[oid]?` against `some (.tcb tpost)`, falling through to `none`
otherwise — so a change whose subject no longer *exists* in the post-state is
structurally invisible to it.  Destroying a TCB that is current on a remote core is exactly that case: the
retype scrubs and repurposes the object, the sweep clears that core's `current`,
and the object rule then finds no TCB to reason about — so the remote core was
left executing a thread whose storage had already been reused, with no poke.

Deriving the poke from the **slot** rather than from the object closes the whole
class: a remote core whose current thread changed must re-run its scheduler, and
that is true whether the outgoing thread was descheduled, deboosted, or
destroyed.  The executing core is excluded by construction, so a single-core
build (where it is the only core) emits nothing — the same inertness the object
rules maintain. -/
def currentSlotChangeSgis (pre post : SystemState) (execCore : CoreId) :
    List (CoreId × SgiKind) :=
  (SeLe4n.Kernel.Concurrency.allCores.filter (fun c =>
      (c != execCore) && (post.scheduler.currentOnCore c != pre.scheduler.currentOnCore c))).map
    (fun c => (c, SgiKind.reschedule))

/-- WS-UC UC2: the SGIs the object rules warrant, walking the post-state's object
table (the object index they walked is a ghost).  What they warrant does not
depend on the table's order: `mem_objectRuleSgis` names each one by the object
that warrants it. -/
def objectRuleSgis (pre post : SystemState) (execCore : CoreId) : List (CoreId × SgiKind) :=
  post.objects.fold [] fun acc oid _ =>
    (crossCoreSgiBody pre post execCore oid).elim acc (· :: acc)

/-- WS-UC UC2: an object rule's SGI is listed exactly when an object the post-state
holds warrants it — whatever order the table visits its objects in. -/
theorem mem_objectRuleSgis (pre post : SystemState) (execCore : CoreId)
    (hInv : post.objects.invExt) (p : CoreId × SgiKind) :
    p ∈ objectRuleSgis pre post execCore ↔
      ∃ (oid : SeLe4n.ObjId) (o : KernelObject), post.objects[oid]? = some o ∧
        crossCoreSgiBody pre post execCore oid = some p :=
  ObjectStore.mem_fold_elim_cons_iff post.objects hInv (fun oid _ => crossCoreSgiBody pre post execCore oid) p

/-- WS-UC UC2: an object rule's SGI is warranted by some identifier — the
forward half of `mem_objectRuleSgis`, with no table invariant. -/
theorem exists_of_mem_objectRuleSgis {pre post : SystemState} {execCore : CoreId}
    {p : CoreId × SgiKind} (h : p ∈ objectRuleSgis pre post execCore) :
    ∃ oid : SeLe4n.ObjId, crossCoreSgiBody pre post execCore oid = some p := by
  obtain ⟨oid, _, hg⟩ := ObjectStore.exists_of_mem_fold_elim_cons post.objects
    (fun oid (_ : KernelObject) => crossCoreSgiBody pre post execCore oid) p h
  exact ⟨oid, hg⟩

/-- WS-SM SM5.F.4 (SM6 dispatch decision): the cross-core `.reschedule` SGIs a
transition `pre → post` warrants, derived from the state diff — one per *remote*
(home ≠ `execCore`) thread whose *effective* run-queue bucket
(`resolveEffectivePrioDeadline`) changed,
coalesced by target core.  This is the dispatch for the generic syscall path, which
returns only a post-state (the per-core boost transitions return their SGIs directly). -/
def computeCrossCoreSgis (pre post : SystemState) (execCore : CoreId) : List (CoreId × SgiKind) :=
  SeLe4n.Kernel.Concurrency.dedupCrossCoreSgis
    (objectRuleSgis pre post execCore ++ currentSlotChangeSgis pre post execCore)

/-- WS-SM SM8.B: the slot rule is **inert on one core** — the executing core is
excluded by construction, and on a single-core build it is the only core. -/
theorem currentSlotChangeSgis_not_execCore (pre post : SystemState) (execCore c : CoreId)
    (k : SgiKind) (h : (c, k) ∈ currentSlotChangeSgis pre post execCore) :
    c ≠ execCore ∧ post.scheduler.currentOnCore c ≠ pre.scheduler.currentOnCore c := by
  unfold currentSlotChangeSgis at h
  simp only [List.mem_map, List.mem_filter] at h
  obtain ⟨c', ⟨-, hFilter⟩, hEq⟩ := h
  simp only [Prod.mk.injEq] at hEq
  obtain ⟨hc, -⟩ := hEq
  subst hc
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hFilter
  exact ⟨hFilter.1, hFilter.2⟩

/-- WS-SM SM8.B: and it emits only `.reschedule`. -/
theorem currentSlotChangeSgis_reschedule (pre post : SystemState) (execCore : CoreId)
    (p : CoreId × SgiKind) (h : p ∈ currentSlotChangeSgis pre post execCore) :
    p.2 = SgiKind.reschedule := by
  unfold currentSlotChangeSgis at h
  simp only [List.mem_map, List.mem_filter] at h
  obtain ⟨c, -, hEq⟩ := h
  rw [← hEq]

/-- WS-SM SM8.B (**the destroy case, which the object rule cannot see**): a core
whose `current` slot changed is poked even when the thread that was running
there no longer exists in the post-state. -/
theorem currentSlotChangeSgis_fires_on_change (pre post : SystemState)
    (execCore c : CoreId) (hne : c ≠ execCore)
    (hChanged : post.scheduler.currentOnCore c ≠ pre.scheduler.currentOnCore c) :
    (c, SgiKind.reschedule) ∈ currentSlotChangeSgis pre post execCore := by
  unfold currentSlotChangeSgis
  simp only [List.mem_map, List.mem_filter]
  exact ⟨c, ⟨SeLe4n.Kernel.Concurrency.mem_allCores c, by
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨hne, hChanged⟩⟩, rfl⟩

/-! WS-BP BP7.6 (v0.36.19): `contextRestoreSeamLive` and its module
`SeLe4n.Kernel.Concurrency.ContextRestoreSeam` are retired.  The flag held the
one fact that no core could install a switched-in thread's context; every state-
committing entry now does, so the three guards that read it are gone with it and
the transitions they gated run unconditionally. -/

/-- WS-SM SM8.B (PR #861 review round 17): did this transition **vacate the
executing core** — leave it with no current thread when it had one?

The local half of `currentSlotChangeSgis`.  That rule pokes every *remote* core
whose `current` slot changed and excludes the executing core by construction,
for the correct reason — a core does not send itself an interrupt, it runs the
handler inline.  The inline half was never built, so the exclusion was total: a
core that vacated its own slot ran no scheduler at all.

Gated on the **change**, not on the post-state alone.  `post.current = none` by
itself would fire on a core that was already idle before the syscall, which is
not a vacated core and needs no reschedule; and firing unconditionally would add
preemption points that do not exist today, since
`handleRescheduleSgiOnCore` switches whenever a candidate outranks the current
thread.

`caller?` is the executing core's pre-entry thread, which the commit seams
capture before the transition consumes the pre-state (KSC-1). -/
@[inline] def localSuccessorNeededFrom (caller? : Option SeLe4n.ThreadId) (post : SystemState)
    (execCore : CoreId) : Bool :=
  caller?.isSome && (post.scheduler.currentOnCore execCore).isNone

/-- `localSuccessorNeededFrom` with the caller read off the pre-state. -/
def localSuccessorNeeded (pre post : SystemState) (execCore : CoreId) : Bool :=
  localSuccessorNeededFrom (pre.scheduler.currentOnCore execCore) post execCore

/-- WS-SM SM8.B (PR #861 review round 17): **run the executing core's scheduler
when the transition vacated it.**

Every blocking leg of the IPC surface — `endpointSendDualOnCore` on the block
path, `endpointReceiveDualOnCore`, `endpointCallOnCore`,
`notificationWaitOnCore` — clears the caller's `current` slot and stops.
Nothing then selects a successor: the timer tick cannot
(`timerTickOnCore_eq_prepared`'s `none` arm returns the prepared state
untouched, and `processReplenishmentsDueOnCore_currentOnCore_eq` says the
prepared state leaves the slot alone), and the SGI list deliberately excludes
the executing core.  The core therefore idles with a populated run queue until
some *other* core happens to poke it — a liveness defect, and a denial of
service when no other core does.

Stated as a **pure state function** so every property below is a theorem about a
pure function, in the project's style; the `BaseIO` entry seam calls it once.

The `.error` arm keeps the committed post-state (fail-closed: a reschedule that
cannot pick a successor must not discard the transition that just committed).
It is reachable only through `switchToThreadOnCore`'s own rejections — the
*selection* side is total, since `chooseBestRunnableEffective_always_ok` (this
PR, review round 15) made the scan skip a non-TCB entry rather than fail.  That
is what lets this be stated without a scheduler-invariant hypothesis. -/
noncomputable def scheduleLocalSuccessorFrom (caller? : Option SeLe4n.ThreadId) (post : SystemState)
    (execCore : CoreId) : SystemState :=
  if localSuccessorNeededFrom caller? post execCore then
    match handleRescheduleSgiOnCore post execCore with
    | .ok st => st
    | .error _ => post
  else post

/-- WS-ZA ZA4.7: the compiled `scheduleLocalSuccessorFrom`. -/
@[inline] def scheduleLocalSuccessorFromImpl (caller? : Option SeLe4n.ThreadId) (post : SystemState)
    (execCore : CoreId) : SystemState :=
  if localSuccessorNeededFrom caller? post execCore then
    handleRescheduleOnCoreState post execCore
  else post

theorem handleRescheduleSgiOnCore_total (st : SystemState) (c : CoreId) :
    (match handleRescheduleSgiOnCore st c with
      | .ok s => s
      | .error _ => st) = handleRescheduleOnCoreState st c := by
  rw [handleRescheduleSgiOnCore_eq_state]

@[csimp] theorem scheduleLocalSuccessorFrom_eq_impl :
    @scheduleLocalSuccessorFrom = @scheduleLocalSuccessorFromImpl := by
  funext caller? post execCore
  unfold scheduleLocalSuccessorFrom scheduleLocalSuccessorFromImpl
  split
  · exact handleRescheduleSgiOnCore_total post execCore
  · rfl

/-- `scheduleLocalSuccessorFrom` with the caller read off the pre-state. -/
def scheduleLocalSuccessor (pre post : SystemState) (execCore : CoreId) : SystemState :=
  scheduleLocalSuccessorFrom (pre.scheduler.currentOnCore execCore) post execCore

/-- WS-SM SM8.B: the rule is **inert unless the executing core was vacated** —
so a transition that left the slot alone, or that rescheduled the core itself,
passes through unchanged. -/
@[simp] theorem scheduleLocalSuccessor_of_not_needed (pre post : SystemState) (execCore : CoreId)
    (h : localSuccessorNeeded pre post execCore = false) :
    scheduleLocalSuccessor pre post execCore = post := by
  unfold localSuccessorNeeded at h
  unfold scheduleLocalSuccessor scheduleLocalSuccessorFrom
  simp [h]

/-- WS-SM SM8.B: in particular, inert when the core was **already idle** before
the transition.  A core with nothing to run is not a vacated core. -/
theorem scheduleLocalSuccessor_of_pre_idle (pre post : SystemState) (execCore : CoreId)
    (h : pre.scheduler.currentOnCore execCore = none) :
    scheduleLocalSuccessor pre post execCore = post := by
  apply scheduleLocalSuccessor_of_not_needed
  unfold localSuccessorNeeded localSuccessorNeededFrom
  simp [h]

/-- WS-SM SM8.B: and inert when the transition **left a thread running** on the
executing core.

This is what makes it safe to apply the rule at *every* entry, including the
`.tcbSuspend` arm, whose transition already runs its own scheduling point
(`suspendRescheduleOnCore`): where a transition rescheduled the core
itself, the post-state slot is populated and this rule does not fire.  The two
mechanisms cannot both dispatch. -/
theorem scheduleLocalSuccessor_of_post_running (pre post : SystemState) (execCore : CoreId)
    (tid : SeLe4n.ThreadId) (h : post.scheduler.currentOnCore execCore = some tid) :
    scheduleLocalSuccessor pre post execCore = post := by
  apply scheduleLocalSuccessor_of_not_needed
  unfold localSuccessorNeeded localSuccessorNeededFrom
  simp [h]

/-- **`v0.36.40`: dispatch a core another core vacated.**  A core entered
from EL0 whose committed slot is already `none` is running, in hardware, a
thread the model has taken off it — another core's transition cleared the slot
(`removeRunnableOnCore`, reached by a remote `.tcbSuspend` or a donation
holder's deschedule), and the `.reschedule` SGI that would have told this core
has not yet been taken: it was pending while the core waited on the
kernel-entry lock with IRQs masked.  An entry that names no thread to act on
hands the core its runnable successor rather than leaving it in the idle loop
an empty slot resumes (`Architecture.restoreTargetOnCore`).

`scheduleLocalSuccessor` is inert here by design — its guard is a *change*
between two states the entry computed, and this core was vacated before the
entry began — so the vacated case is its own rule: run the core's reschedule,
which with no current thread admits any budget-eligible candidate (the core's
idle thread among them when it is queued in the active domain).  The `.error` arm keeps the state
(fail-closed, as `scheduleLocalSuccessor`'s does); a populated slot is left
alone, so the rule is the identity wherever the entry has a thread to act on. -/
noncomputable def dispatchVacatedCore (st : SystemState) (c : CoreId) : SystemState :=
  match st.scheduler.currentOnCore c with
  | some _ => st
  | none =>
    match handleRescheduleSgiOnCore st c with
    | .ok st' => st'
    | .error _ => st

/-- **WS-ZA ZA6.1**: the compiled `dispatchVacatedCore`: the reschedule's state
form (`handleRescheduleOnCoreState`), which never refuses, so nothing keeps the
pre-state for a refusal and the dispatch writes the state in place. -/
def dispatchVacatedCoreImpl (st : SystemState) (c : CoreId) : SystemState :=
  match st.scheduler.currentOnCore c with
  | some _ => st
  | none => handleRescheduleOnCoreState st c

@[csimp] theorem dispatchVacatedCore_eq_impl :
    @dispatchVacatedCore = @dispatchVacatedCoreImpl := by
  funext st c
  unfold dispatchVacatedCore dispatchVacatedCoreImpl
  cases st.scheduler.currentOnCore c with
  | some _ => rfl
  | none => simp only [handleRescheduleSgiOnCore_eq_state]

/-- `v0.36.40`: the rule does nothing on a core that runs a thread. -/
theorem dispatchVacatedCore_of_current (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) (h : st.scheduler.currentOnCore c = some tid) :
    dispatchVacatedCore st c = st := by
  simp [dispatchVacatedCore, h]

/-- `v0.36.40`: on a vacated core the rule **is** the core's reschedule. -/
theorem dispatchVacatedCore_of_vacated (st st' : SystemState) (c : CoreId)
    (h : st.scheduler.currentOnCore c = none)
    (hR : handleRescheduleSgiOnCore st c = .ok st') :
    dispatchVacatedCore st c = st' := by
  simp [dispatchVacatedCore, h, hR]

/-- **PR #904 review (`v0.36.41`): is `tid` still resident on a core other than
`c`?**  Some other core's registers still hold `tid`'s EL0 context
(`MachineState.residentOnCore`): that core was vacated remotely and has not yet
taken the exception that saves the context. -/
noncomputable def residentElsewhere (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId) : Bool :=
  Concurrency.allCores.any fun c' => c' != c && st.machine.residentOnCore c' == some tid

/-- WS-ZA ZA2.2: `residentElsewhere` over an explicit list of cores, comparing
with `Option.isEqSome`: no closure over the state and no `some tid` per core. -/
def residentElsewhereAmong (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId) :
    List CoreId → Bool
  | [] => false
  | d :: ds =>
      (d != c && (st.machine.residentOnCore d).isEqSome tid) || residentElsewhereAmong st c tid ds

/-- WS-ZA ZA2.2: `residentElsewhere` as compiled. -/
def residentElsewhereImpl (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId) : Bool :=
  residentElsewhereAmong st c tid Concurrency.allCores

@[csimp] theorem residentElsewhere_eq_impl : @residentElsewhere = @residentElsewhereImpl := by
  funext st c tid
  unfold residentElsewhere residentElsewhereImpl
  have hEq : ∀ o : Option SeLe4n.ThreadId, o.isEqSome tid = (o == some tid) := by
    intro o; cases o <;> rfl
  induction Concurrency.allCores with
  | nil => rfl
  | cons d ds ih => simp only [List.any_cons, residentElsewhereAmong, ih, hEq]

/-- **PR #904 review (`v0.36.41`): a thread still resident elsewhere is not
resumed here.**  Its saved context is stale until the core it is resident on
saves it, and resuming it here would run it on two cores at once; switching it
out later would also save this core's stale copy over the fresh one.  So the
core switches to its idle thread instead, which re-enqueues the thread on this
core's run queue (`switchToThreadOnCore` → `preemptCurrentOnCore`); the next
scheduling point here selects it again once the other core has saved it.
Should the switch fail (no idle thread the core admits: the boot stores every
core's idle thread pinned to it and no capability can name one,
`capTargetsReservedKernelObject`, but no kernel-wide invariant states it), the
thread is still taken off the core: re-enqueued and the slot cleared
(`dropCurrentOnCore`), so the property never depends on the idle switch.

WS-ZA ZA6.28: **the deferral writes no saved register.**  Both branches
preempt the thread, and the preemption saves the core's bank into the
thread's saved context.  The bank holds none of the thread's live state: its
live registers are on the core it is resident on, whose next entry saves them
over its saved context (`Architecture.saveVacatedFrameOnCore`), and this core
only loaded a copy of that saved context when it chose the thread.  So the
deferral first reloads the thread's saved context into the bank
(`restoreIncomingContextOnCore`), and the save then writes back what the
context already holds, whatever the bank held before
(`deferResidentElsewhere_savedRegs`).  Without the reload the save would write
the bank into the saved context of a thread another core holds, the write the
saved-register census forbids (`savedRegsKeptOffCore`). -/
noncomputable def deferResidentElsewhere (st : SystemState) (c : CoreId) : SystemState :=
  match st.scheduler.currentOnCore c with
  | some tid =>
    if residentElsewhere st c tid then
      let st0 := restoreIncomingContextOnCore st c tid
      match switchToThreadOnCore st0 c (idleThreadId c) with
      | .ok st' => st'
      | .error _ => dropCurrentOnCore st0 c
    else st
  | none => st

/-- Whether `switchToThreadOnCore st c tid` succeeds: `tid` a stored TCB whose
affinity admits `c`.  Out of line, with the state borrowed, so the deferral
reads it before handing the state to the switch. -/
@[noinline] def switchToThreadOnCoreAdmits (st : @& SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) : Bool :=
  match st.getTcb? tid with
  | some t => affinityAdmitsCore t c
  | none => false

/-- The state `switchToThreadOnCore` commits when it admits `tid`: the preempt,
the dequeue, the restore and the set-current, returned as a state. -/
@[inline] def switchToThreadOnCoreState (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) : SystemState :=
  let stRestored := restoreIncomingContextOnCoreUnlessCurrent
    ((preemptCurrentOnCore st c tid).runRemoveOnCore c tid) c tid
  { stRestored with scheduler := stRestored.scheduler.setCurrentOnCore c (some tid) }

theorem switchToThreadOnCore_of_admits (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId) :
    (switchToThreadOnCoreAdmits st c tid = true →
      switchToThreadOnCore st c tid = .ok (switchToThreadOnCoreState st c tid)) ∧
    (switchToThreadOnCoreAdmits st c tid = false →
      ∃ e, switchToThreadOnCore st c tid = .error e) := by
  unfold switchToThreadOnCoreAdmits switchToThreadOnCore switchToThreadOnCoreState
  cases st.getTcb? tid with
  | none => exact ⟨fun h => (by cases h), fun _ => ⟨_, rfl⟩⟩
  | some t =>
    dsimp only
    by_cases hA : affinityAdmitsCore t c = true
    · simp only [hA, ↓reduceIte, Bool.true_eq_false, false_implies, and_true]
      exact fun _ => trivial
    · simp only [hA, Bool.false_eq_true, ↓reduceIte, false_implies, true_and]
      exact fun _ => ⟨_, rfl⟩

/-- `deferResidentElsewhere` as compiled: whether the idle switch succeeds is
read before the switch is handed the state, so the switch's branch holds no
other reference to it and its writes land in place, and the switch commits its
state with no result built around it
(`deferResidentElsewhere_eq_impl`). -/
def deferResidentElsewhereImpl (st : SystemState) (c : CoreId) : SystemState :=
  match st.scheduler.currentOnCore c with
  | some tid =>
    if residentElsewhere st c tid then
      let st0 := restoreIncomingContextOnCore st c tid
      if switchToThreadOnCoreAdmits st0 c (idleThreadId c) then
        switchToThreadOnCoreState st0 c (idleThreadId c)
      else dropCurrentOnCore st0 c
    else st
  | none => st

@[csimp] theorem deferResidentElsewhere_eq_impl :
    @deferResidentElsewhere = @deferResidentElsewhereImpl := by
  funext st c
  unfold deferResidentElsewhere deferResidentElsewhereImpl
  cases st.scheduler.currentOnCore c with
  | none => rfl
  | some tid =>
    dsimp only
    split
    · obtain ⟨hT, hF⟩ := switchToThreadOnCore_of_admits
        (restoreIncomingContextOnCore st c tid) c (idleThreadId c)
      cases hA : switchToThreadOnCoreAdmits (restoreIncomingContextOnCore st c tid) c
          (idleThreadId c) with
      | true =>
        simp only [hT hA, ↓reduceIte]
      | false =>
        obtain ⟨e, h⟩ := hF hA
        simp only [h, Bool.false_eq_true, ↓reduceIte]
    · rfl

/-- WS-ZA ZA6.10: **a resident released by core `c`'s settle wakes the core
that queued it.**  `oldCode` is the thread code (`ThreadId.optCode`) of `c`'s
resident before the settle and `newCode` the one the settle records.  When the
settle moves the record off a thread `t` — `c` has now entered the kernel, and
the entry's save (`Architecture.saveVacatedFrameOnCore`) wrote `t`'s live
registers into its TCB — and `t` sits on another core `q`'s run queue (its
links name `q`, `TCB.runCoreCode`), `q` may have passed `t` over while it was
resident here (`deferResidentElsewhere`), so `q`'s scheduling decision is
stale: its reschedule flag is raised, and the entry's flag-derived SGIs poke
it, as every cross-core wake does.  seL4 never reaches the deferral (its
`remoteTCBStall` holds the remote core's registers in the TCB before another
core can choose the thread); this is the poke that keeps the deferral from
costing `q` its idle thread's whole time slice.  The identity otherwise.  Read
off codes and the thread's own TCB, so it builds nothing. -/
def pokeReleasedResident (st : SystemState) (c : CoreId) (oldCode newCode : UInt64) : SystemState :=
  if oldCode = 0 ∨ oldCode = newCode then st
  else
    match st.getTcb? ⟨oldCode⟩ with
    | some tcb =>
      if h : tcb.runCoreCode < Concurrency.numCores ∧ tcb.runCoreCode ≠ c.val then
        st.markReschedulePendingOnCore ⟨tcb.runCoreCode, h.1⟩
      else st
    | none => st

/-- The poke writes one reschedule flag, if any, and nothing else. -/
theorem pokeReleasedResident_cases (st : SystemState) (c : CoreId) (oldCode newCode : UInt64) :
    pokeReleasedResident st c oldCode newCode = st ∨
      ∃ q, q ≠ c ∧ pokeReleasedResident st c oldCode newCode = st.markReschedulePendingOnCore q := by
  unfold pokeReleasedResident
  split
  · exact Or.inl rfl
  · split
    · split
      · rename_i h
        exact Or.inr ⟨_, fun hq => h.2 (congrArg Fin.val hq ▸ rfl), rfl⟩
      · exact Or.inl rfl
    · exact Or.inl rfl

@[simp] theorem pokeReleasedResident_machine (st : SystemState) (c : CoreId) (o n : UInt64) :
    (pokeReleasedResident st c o n).machine = st.machine := by
  rcases pokeReleasedResident_cases st c o n with h | ⟨q, -, h⟩ <;> rw [h]; rfl

@[simp] theorem pokeReleasedResident_objects (st : SystemState) (c : CoreId) (o n : UInt64) :
    (pokeReleasedResident st c o n).objects = st.objects := by
  rcases pokeReleasedResident_cases st c o n with h | ⟨q, -, h⟩ <;> rw [h]; rfl

/-- The poke keeps the scheduler but for one raised flag. -/
theorem pokeReleasedResident_scheduler (st : SystemState) (c : CoreId) (o n : UInt64) :
    (pokeReleasedResident st c o n).scheduler =
      { st.scheduler with
        reschedulePending := (pokeReleasedResident st c o n).scheduler.reschedulePending } := by
  rcases pokeReleasedResident_cases st c o n with h | ⟨q, -, h⟩ <;> rw [h]; rfl

@[simp] theorem pokeReleasedResident_currentOnCore (st : SystemState) (c d : CoreId) (o n : UInt64) :
    (pokeReleasedResident st c o n).scheduler.currentOnCore d = st.scheduler.currentOnCore d := by
  rw [pokeReleasedResident_scheduler]; rfl

/-- The poke lowers no flag. -/
theorem pokeReleasedResident_flag_mono (st : SystemState) (c d : CoreId) (o n : UInt64)
    (h : st.scheduler.reschedulePendingOnCore d = true) :
    (pokeReleasedResident st c o n).scheduler.reschedulePendingOnCore d = true := by
  rcases pokeReleasedResident_cases st c o n with e | ⟨q, -, e⟩ <;> rw [e]
  · exact h
  · by_cases hq : q = d
    · subst hq; simp [SystemState.markReschedulePendingOnCore]
    · simp [SystemState.markReschedulePendingOnCore, hq, h]

/-- WS-ZA ZA6.10: **the poke wakes the queueing core**: a released resident `t`
(the old code names it, the new one does not) whose run-queue links name a core
`q` other than `c` has `q`'s reschedule flag raised. -/
theorem pokeReleasedResident_raises (st : SystemState) (c q : CoreId) (t : SeLe4n.ThreadId)
    (n : UInt64) (tcb : TCB) (hN : n ≠ t.word) (ht : t.word ≠ 0) (hT : st.getTcb? t = some tcb)
    (hq : tcb.runCoreCode = q.val) (hqc : q ≠ c) :
    (pokeReleasedResident st c t.word n).scheduler.reschedulePendingOnCore q = true := by
  have hlt : tcb.runCoreCode < Concurrency.numCores := by rw [hq]; exact q.isLt
  have hne : tcb.runCoreCode ≠ c.val := by
    rw [hq]; exact fun h => hqc (Fin.ext h)
  have hQ : (⟨tcb.runCoreCode, hlt⟩ : CoreId) = q := Fin.ext hq
  unfold pokeReleasedResident
  rw [if_neg (by rintro (h | h) <;> first | exact ht h | exact hN h.symm)]
  rw [show (⟨t.word⟩ : SeLe4n.ThreadId) = t from rfl, hT]
  simp only
  rw [dif_pos ⟨hlt, hne⟩, hQ]
  simp [SystemState.markReschedulePendingOnCore]

/-- The flags up in either word: an entry's own raised flags and the ones its
settle raised (`settleRaisedOnCore`), fired together. -/
def _root_.SeLe4n.Model.PerCoreFlags.union (a b : PerCoreFlags) : PerCoreFlags :=
  ⟨a.bits ||| b.bits⟩

@[simp] theorem _root_.SeLe4n.Model.PerCoreFlags.get_union (a b : PerCoreFlags) (c : CoreId) :
    (a.union b).get c = (a.get c || b.get c) := by
  simp [PerCoreFlags.get, PerCoreFlags.union]

/-- **PR #904 review (`v0.36.41`): settle what core `c` resumes, and record it.**

The last step of every state-committing entry, after its transition and before
its restore target is read:

1. a vacated core dispatches a successor (`dispatchVacatedCore`) — every entry,
   not only the fault and FP/SIMD ones `v0.36.40` gave the rule, since a syscall
   or a tick on a vacated core would otherwise resume nothing;
2. a thread still resident on another core is not resumed here
   (`deferResidentElsewhere`);
3. the thread the core will resume at EL0 becomes its resident thread
   (`MachineState.residentOnCore`), and a core resuming its idle loop or nothing
   holds none — which is what the next exception's save reads when a remote
   deschedule has emptied the slot (`Architecture.saveVacatedFrameOnCore`);
4. a thread the record releases that another core has queued wakes that core
   (`pokeReleasedResident`, WS-ZA ZA6.10). -/
noncomputable def settleResidencyOnCore (st : SystemState) (c : CoreId) : SystemState :=
  let st2 := deferResidentElsewhere (dispatchVacatedCore st c) c
  let resident : Option SeLe4n.ThreadId :=
    match Architecture.restoreTargetOnCore st2 c with
    | .user .. => st2.scheduler.currentOnCore c
    | _ => none
  pokeReleasedResident { st2 with machine := st2.machine.setResidentOnCore c resident } c
    (st2.machine.residentCode.get c) (SeLe4n.ThreadId.linkCode resident)

/-- The code of the thread `settleResidencyOnCore` records as core `c`'s
resident: read in a call of its own, so the settled state is not held while
the record is written (WS-ZA ZA4.7). -/
@[noinline] def settledResidentCode (st2 : SystemState) (c : CoreId) : UInt64 :=
  SeLe4n.ThreadId.linkCode (match Architecture.restoreTargetOnCore st2 c with
    | .user .. => st2.scheduler.currentOnCore c
    | _ => none)

/-- Core `c`'s resident thread recorded as `code`, in its slot; a call of its
own, so the code is computed before the state is taken apart. -/
def writeResidentCode (st : SystemState) (c : CoreId) (code : UInt64) : SystemState :=
  { st with machine :=
      { st.machine with residentCode := st.machine.residentCode.set c.val code c.isLt } }

/-- WS-ZA ZA4.7: the compiled `settleResidencyOnCore`: the resident is computed
as its code before the machine is rewritten, so the write finds the state
exclusive and stores a scalar. -/
def settleResidencyOnCoreImpl (st : SystemState) (c : CoreId) : SystemState :=
  let st2 := deferResidentElsewhere (dispatchVacatedCore st c) c
  let oldCode := st2.machine.residentCode.get c
  let code := settledResidentCode st2 c
  pokeReleasedResident (writeResidentCode st2 c code) c oldCode code

@[csimp] theorem settleResidencyOnCore_eq_impl :
    @settleResidencyOnCore = @settleResidencyOnCoreImpl := by
  funext st c
  simp only [settleResidencyOnCore, settleResidencyOnCoreImpl, writeResidentCode,
    settledResidentCode, MachineState.setResidentOnCore]

/-- `settleResidencyOnCore` for a per-core entry's raw core id — nothing when the
id names no core, as the verified steps commit nothing for such an id. -/
def settleResidencyAt (st : SystemState) (coreId : UInt64) : SystemState :=
  match Concurrency.coreIdOfUInt64? coreId with
  | some c => settleResidencyOnCore st c
  | none => st

/-- **The record is what the core resumes**: after settling, core `c`'s resident
thread is its current thread exactly when the core resumes a thread at EL0. -/
theorem settleResidencyOnCore_resident (st : SystemState) (c : CoreId) :
    (settleResidencyOnCore st c).machine.residentOnCore c =
      SeLe4n.ThreadId.linkNorm (match Architecture.restoreTargetOnCore
          (deferResidentElsewhere (dispatchVacatedCore st c) c) c with
      | .user .. => (deferResidentElsewhere (dispatchVacatedCore st c) c).scheduler.currentOnCore c
      | _ => none) := by
  simp only [settleResidencyOnCore, pokeReleasedResident_machine,
    MachineState.residentOnCore_setResidentOnCore_self_norm]

/-- The settle writes no current slot: its scheduler is the deferral's, with at
most one flag raised (`pokeReleasedResident`). -/
@[simp] theorem settleResidencyOnCore_currentOnCore (st : SystemState) (c d : CoreId) :
    (settleResidencyOnCore st c).scheduler.currentOnCore d =
      (deferResidentElsewhere (dispatchVacatedCore st c) c).scheduler.currentOnCore d := by
  simp only [settleResidencyOnCore, pokeReleasedResident_currentOnCore]

/-- The settle records core `c`'s resident alone: every other core keeps the
deferral's record. -/
theorem settleResidencyOnCore_residentOnCore_ne (st : SystemState) (c d : CoreId) (h : c ≠ d) :
    (settleResidencyOnCore st c).machine.residentOnCore d =
      (deferResidentElsewhere (dispatchVacatedCore st c) c).machine.residentOnCore d := by
  simp only [settleResidencyOnCore, pokeReleasedResident_machine]
  exact MachineState.residentOnCore_setResidentOnCore_ne _ c d _ h

/-- WS-ZA ZA6.10: **the settle wakes the core that queued the thread it
releases**: when core `c`'s record moves off a thread `t` resident here after
the deferral, and `t`'s run-queue links name another core `q`, `q`'s reschedule
flag is up after the settle — so the entry that ran it fires `q` its SGI
(`PerCoreFlags.raised`, `Concurrency.fireRaisedReschedules`). -/
theorem settleResidencyOnCore_pokes (st : SystemState) (c q : CoreId) (t : SeLe4n.ThreadId)
    (tcb : TCB)
    (hR : (deferResidentElsewhere (dispatchVacatedCore st c) c).machine.residentOnCore c = some t)
    (hNew : (settleResidencyOnCore st c).machine.residentOnCore c ≠ some t)
    (hT : (deferResidentElsewhere (dispatchVacatedCore st c) c).getTcb? t = some tcb)
    (hq : tcb.runCoreCode = q.val) (hqc : q ≠ c) :
    (settleResidencyOnCore st c).scheduler.reschedulePendingOnCore q = true := by
  simp only [settleResidencyOnCore] at hNew ⊢
  rw [pokeReleasedResident_machine, MachineState.residentOnCore_setResidentOnCore_self_norm] at hNew
  have hL := (SeLe4n.ThreadId.ofLinkCode_eq_some_iff _ t).mp hR
  simp only [SeLe4n.ThreadId.linkIs, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hL
  obtain ⟨h0, hCode⟩ := hL
  rw [hCode]
  refine pokeReleasedResident_raises _ c q t _ tcb (fun h => hNew ?_) (hCode ▸ h0) hT hq hqc
  rw [SeLe4n.ThreadId.linkNorm, h, ← hCode]
  exact hR

/-- The settle's record and poke write the machine's residency slot and one
reschedule flag: the store, the run queues, the current slots and the release
slots are the deferral's. -/
theorem settleResidencyOnCore_frame (st : SystemState) (c : CoreId) :
    let y := deferResidentElsewhere (dispatchVacatedCore st c) c
    let m := settleResidencyOnCore st c
    m.objects = y.objects ∧ m.scheduler.runQueue = y.scheduler.runQueue ∧
      m.scheduler.runQueueEnds = y.scheduler.runQueueEnds ∧
      m.scheduler.currentCode = y.scheduler.currentCode ∧
      m.scheduler.releaseSlots = y.scheduler.releaseSlots := by
  intro y m
  have key : ∀ (X : SystemState) (o n : UInt64),
      (pokeReleasedResident X c o n).objects = X.objects ∧
      (pokeReleasedResident X c o n).scheduler.runQueue = X.scheduler.runQueue ∧
      (pokeReleasedResident X c o n).scheduler.runQueueEnds = X.scheduler.runQueueEnds ∧
      (pokeReleasedResident X c o n).scheduler.currentCode = X.scheduler.currentCode ∧
      (pokeReleasedResident X c o n).scheduler.releaseSlots = X.scheduler.releaseSlots := by
    intro X o n
    rw [pokeReleasedResident_scheduler, pokeReleasedResident_objects]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [m, y, settleResidencyOnCore]
  exact key _ _ _

/-- **No thread runs on two cores**: a non-idle thread the core is left running
after the deferral is resident on no other core. -/
theorem deferResidentElsewhere_current_not_elsewhere (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId)
    (hCur : (deferResidentElsewhere st c).scheduler.currentOnCore c = some tid)
    (hIdle : isIdleThreadId tid = false) :
    residentElsewhere st c tid = false := by
  unfold deferResidentElsewhere at hCur
  cases hC : st.scheduler.currentOnCore c with
  | none => rw [hC] at hCur; simp only at hCur; rw [hC] at hCur; cases hCur
  | some t =>
    rw [hC] at hCur; simp only at hCur
    cases hR : residentElsewhere st c t with
    | false =>
      rw [hR] at hCur; simp only [Bool.false_eq_true, if_false] at hCur
      rw [hC] at hCur; cases hCur; exact hR
    | true =>
      rw [hR] at hCur; simp only [if_true] at hCur
      cases hS : switchToThreadOnCore (restoreIncomingContextOnCore st c t) c (idleThreadId c) with
      | ok st' =>
        rw [hS] at hCur; simp only at hCur
        rw [switchToThreadOnCore_sets_current _ c _ st' (idleThreadId_ne_reserved c) hS] at hCur
        cases hCur
        rw [isIdleThreadId_idleThreadId] at hIdle; cases hIdle
      | error e =>
        rw [hS] at hCur; simp [dropCurrentOnCore] at hCur

/-- The settle step writes the scheduler only through the reschedule and the
switch; the record touches the machine's residency table alone. -/
theorem settleResidencyOnCore_machine_regs (st : SystemState) (c : CoreId) :
    (settleResidencyOnCore st c).machine.coreRegs =
      (deferResidentElsewhere (dispatchVacatedCore st c) c).machine.coreRegs := by
  simp [settleResidencyOnCore]

-- WS-BP BP7.6 (v0.36.19): `scheduleLocalSuccessorLive` is retired.  It gated the
-- vacated-core dispatch on the context-restore seam, because a successor the
-- hardware could not install would have been attributed the next syscall
-- (`syscallDispatchFromAbi` names its caller by `currentOnCore`).  The restore is
-- live, so every entry runs `scheduleLocalSuccessor` itself and the core resumes
-- the thread it dispatched (`Architecture.restoreTargetOnCore`).

/-- WS-SM SM8.B: the two halves of the guard, forward. -/
theorem localSuccessorNeeded_post_none (pre post : SystemState) (execCore : CoreId)
    (h : localSuccessorNeeded pre post execCore = true) :
    post.scheduler.currentOnCore execCore = none := by
  unfold localSuccessorNeeded localSuccessorNeededFrom at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact h.2

theorem localSuccessorNeeded_pre_some (pre post : SystemState) (execCore : CoreId)
    (h : localSuccessorNeeded pre post execCore = true) :
    pre.scheduler.currentOnCore execCore ≠ none := by
  unfold localSuccessorNeeded localSuccessorNeededFrom at h
  simp only [Bool.and_eq_true, Option.isSome_iff_ne_none] at h
  exact h.1

/-- WS-SM SM8.B: a vacated core admits **any** candidate — the preemption gate's
`none` arm.  There is no incumbent to outrank, so the comparison the gate would
otherwise make does not arise. -/
theorem candidateOutranksCurrentOnCore_of_vacated (post : SystemState) (execCore : CoreId)
    (tid : SeLe4n.ThreadId) (h : post.scheduler.currentOnCore execCore = none) :
    candidateOutranksCurrentOnCore post execCore tid = true := by
  unfold candidateOutranksCurrentOnCore
  rw [h]

/-- WS-SM SM8.B (**the headline**): a vacated core **dispatches its successor**.

When the transition left the executing core with no current thread and that
core's run queue holds a budget-eligible candidate, the post-entry state has
that candidate running.  This is the property whose absence was the defect: the
same premises previously left `current = none` with the queue untouched, and
nothing in the system would have changed that before the next unrelated
cross-core poke.

`hOutrank` — the premise its cross-core sibling
`wakeThread_then_handle_dispatches_current` has to assume — is *discharged*
here rather than assumed, because a vacated core has no incumbent. -/
theorem scheduleLocalSuccessor_dispatches (pre post : SystemState) (execCore : CoreId)
    (tid : SeLe4n.ThreadId) (st' : SystemState)
    (hNeeded : localSuccessorNeeded pre post execCore = true)
    (hChosen : chooseThreadEffectiveOnCore post execCore = .ok (some tid))
    (hSwitch : switchToThreadOnCore post execCore tid = .ok st') :
    (scheduleLocalSuccessor pre post execCore).scheduler.currentOnCore execCore = some tid := by
  have hOutrank : candidateOutranksCurrentOnCore post execCore tid = true :=
    candidateOutranksCurrentOnCore_of_vacated post execCore tid
      (localSuccessorNeeded_post_none pre post execCore hNeeded)
  have hHandle : handleRescheduleSgiOnCore post execCore
      = .ok (st'.clearReschedulePendingOnCore execCore) := by
    rw [handleRescheduleSgiOnCore_eq_switch_of_choose_some post execCore tid hChosen hOutrank,
      hSwitch]
  unfold localSuccessorNeeded at hNeeded
  unfold scheduleLocalSuccessor scheduleLocalSuccessorFrom
  rw [if_pos hNeeded, hHandle]
  exact handleRescheduleSgiOnCore_switches_current post execCore tid _ hChosen hOutrank
    ⟨_, hSwitch⟩ hHandle

/-- WS-SM SM8.B: and the selection side cannot be what blocks it.  A vacated
core whose run queue holds no budget-eligible thread keeps the committed
post-state — the honest idle outcome, distinct from the defect it replaces
(which idled a core whose queue *did* hold an eligible thread). -/
theorem scheduleLocalSuccessor_idle_of_no_candidate (pre post : SystemState) (execCore : CoreId)
    (hNeeded : localSuccessorNeeded pre post execCore = true)
    (hChosen : chooseThreadEffectiveOnCore post execCore = .ok none) :
    scheduleLocalSuccessor pre post execCore
      = post.clearReschedulePendingOnCore execCore := by
  have hIn : currentOutsideActiveDomainOnCore post execCore = false := by
    unfold currentOutsideActiveDomainOnCore
    rw [localSuccessorNeeded_post_none pre post execCore hNeeded]
  unfold localSuccessorNeeded at hNeeded
  unfold scheduleLocalSuccessor scheduleLocalSuccessorFrom handleRescheduleSgiOnCore
  rw [if_pos hNeeded, hChosen]
  simp [hIn]

/-- WS-SM SM5.F.4: the dispatch body emits only `.reschedule` SGIs. -/
theorem crossCoreSgiBody_reschedule (pre post : SystemState) (ec : CoreId) (oid : ObjId)
    (p : CoreId × SgiKind) (h : crossCoreSgiBody pre post ec oid = some p) :
    p.2 = SgiKind.reschedule := by
  unfold crossCoreSgiBody SystemState.getObject? at h
  split at h
  · split at h
    · simp only [] at h
      split at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · simp only [Option.some.injEq] at h; rw [← h]
      · split at h
        · split at h
          · simp at h
          · split at h
            · simp only [Option.some.injEq] at h; rw [← h]
            · split at h
              · simp only [Option.some.injEq] at h; rw [← h]
              · simp at h
        · simp at h
    · simp at h
  · simp at h

/-- PR #831 review 4: on a single-core deployment the pre-state current scan
can only resolve to the boot core — every secondary current slot is empty. -/
theorem currentScan_boot_of_single_core (pre : SystemState) (tid : SeLe4n.ThreadId)
    (hNoRemoteCur : ∀ c : CoreId, c ≠ bootCoreId →
      pre.scheduler.currentOnCore c = none)
    {c : CoreId}
    (hFind : SeLe4n.Kernel.Concurrency.allCores.find? (fun c =>
        pre.scheduler.currentOnCore c == some tid) = some c) :
    c = bootCoreId := by
  have hp := List.find?_some hFind
  by_cases hB : c = bootCoreId
  · exact hB
  · rw [hNoRemoteCur c hB] at hp
    simp at hp

/-- WS-SM SM5.F.4: under all-boot homes AND empty secondary current slots
(single-core deployment — PR #831 review 4 added the current-slot premise when
the descheduled/deboosted rules were re-keyed from the home to the pre-state
running core) the dispatch body is `none`. -/
theorem crossCoreSgiBody_none_single_core (pre post : SystemState) (oid : ObjId)
    (hAllBoot : ∀ t, SeLe4n.Kernel.determineTargetCore post t = bootCoreId)
    (hNoRemoteCur : ∀ c : CoreId, c ≠ bootCoreId →
      pre.scheduler.currentOnCore c = none) :
    crossCoreSgiBody pre post bootCoreId oid = none := by
  unfold crossCoreSgiBody SystemState.getObject?
  split
  · split
    · simp only []
      split
      · rw [if_pos (by simp [hAllBoot])]
      · split
        · rename_i preCur heq
          rw [if_pos (by
            simp [currentScan_boot_of_single_core pre _ hNoRemoteCur heq])]
        · rfl
    · rfl
  · rfl

/-- WS-SM SM6.B (the wake-SGI fix, positive direction): a thread that becomes newly
runnable on a *remote* home core — present in `pre`, in `post`'s home-core run queue
but *not* in `pre`'s home-core run queue — makes the dispatch body emit a
`.reschedule` SGI to that home core.  This is the cross-core poke a notification /
endpoint-call wake warrants; the earlier priority-only gate dropped it (a wake leaves
the effective priority unchanged).  The positive companion of
`crossCoreSgiBody_reschedule` (kind) and `crossCoreSgiBody_none_single_core`
(single-core inertness). -/
theorem crossCoreSgiBody_remote_wake (pre post : SystemState) (execCore : CoreId)
    (oid : ObjId) (tpost tpre : TCB)
    (hPost : post.objects[oid]? = some (.tcb tpost))
    (hPre : pre.getTcb? tpost.tid = some tpre)
    (hRemote : SeLe4n.Kernel.determineTargetCore post tpost.tid ≠ execCore)
    (hPostRq : post.queuedOn (SeLe4n.Kernel.determineTargetCore post tpost.tid) tpost.tid = true)
    (hPreNotRq : pre.queuedOn (SeLe4n.Kernel.determineTargetCore post tpost.tid) tpost.tid = false) :
    crossCoreSgiBody pre post execCore oid
      = some (SeLe4n.Kernel.determineTargetCore post tpost.tid, SgiKind.reschedule) := by
  unfold crossCoreSgiBody SystemState.getObject?
  rw [hPost]
  simp only [hPre]
  rw [if_pos hPostRq, if_neg (by simpa using hRemote),
      if_neg (by simp [hPreNotRq])]

/-- WS-SM SM6.E (the deschedule-SGI rule, positive direction): a thread that was
**actively current** on some *remote* core in `pre` (the pre-state running-core
scan — PR #831 review 4: keyed on the core actually running it, which for an
unbound thread may differ from its home) and in `post` is neither current there
nor queued on its home makes the dispatch body emit a `.reschedule` SGI to that
running core — the cross-core poke a suspend/cancellation of a running victim
warrants, so that core stops executing it.  The suspend-side companion of
`crossCoreSgiBody_remote_wake`. -/
theorem crossCoreSgiBody_remote_deschedule (pre post : SystemState) (execCore : CoreId)
    (oid : ObjId) (tpost tpre : TCB) (preCur : CoreId)
    (hPost : post.objects[oid]? = some (.tcb tpost))
    (hPre : pre.getTcb? tpost.tid = some tpre)
    (hPostNotRq : post.queuedOn (SeLe4n.Kernel.determineTargetCore post tpost.tid) tpost.tid
        = false)
    (hFind : SeLe4n.Kernel.Concurrency.allCores.find? (fun c =>
        pre.scheduler.currentOnCore c == some tpost.tid) = some preCur)
    (hRemote : preCur ≠ execCore)
    (hPostNotCur : post.scheduler.currentOnCore preCur ≠ some tpost.tid) :
    crossCoreSgiBody pre post execCore oid
      = some (preCur, SgiKind.reschedule) := by
  unfold crossCoreSgiBody SystemState.getObject?
  rw [hPost]
  simp only [hPre, hFind]
  rw [if_neg (by simp [hPostNotRq]), if_neg (by simpa using hRemote),
      if_pos (by simp [hPostNotCur])]

/-- WS-SM SM6.E (the deboosted-current rule, positive direction — PR #831
review 2, re-keyed by review 4 on the pre-state running core): a thread that is
**still current** on the same *remote* core across `pre → post` but whose
effective priority *dropped* (a PIP-revert disinheritance) makes the dispatch
body emit a `.reschedule` SGI to that core, so a ready thread that now outranks
the deboosted current is dispatched instead of waiting for the next timer tick.
The still-current companion of `crossCoreSgiBody_remote_deschedule`. -/
theorem crossCoreSgiBody_remote_deboost_current (pre post : SystemState)
    (execCore : CoreId) (oid : ObjId) (tpost tpre : TCB) (preCur : CoreId)
    (hPost : post.objects[oid]? = some (.tcb tpost))
    (hPre : pre.getTcb? tpost.tid = some tpre)
    (hPostNotRq : post.queuedOn (SeLe4n.Kernel.determineTargetCore post tpost.tid) tpost.tid
        = false)
    (hFind : SeLe4n.Kernel.Concurrency.allCores.find? (fun c =>
        pre.scheduler.currentOnCore c == some tpost.tid) = some preCur)
    (hRemote : preCur ≠ execCore)
    (hPostCur : post.scheduler.currentOnCore preCur = some tpost.tid)
    (hDrop : (SeLe4n.Kernel.resolveEffectivePrioDeadline post tpost).1.val
        < (SeLe4n.Kernel.resolveEffectivePrioDeadline pre tpre).1.val) :
    crossCoreSgiBody pre post execCore oid
      = some (preCur, SgiKind.reschedule) := by
  unfold crossCoreSgiBody SystemState.getObject?
  rw [hPost]
  simp only [hPre, hFind]
  rw [if_neg (by simp [hPostNotRq]), if_neg (by simpa using hRemote),
      if_neg (by simp [hPostCur]), if_pos (by simp [SeLe4n.Kernel.effectiveSchedParams_fst_eq_resolve, hDrop])]

/-- WS-SM SM5.F.4: every SGI the diff-based dispatch emits is a `.reschedule` — it
pokes cores only to reschedule, never with a foreign SGI kind. -/
theorem computeCrossCoreSgis_all_reschedule (pre post : SystemState) (ec : CoreId) :
    ∀ p ∈ computeCrossCoreSgis pre post ec, p.2 = SgiKind.reschedule := by
  intro p hp
  have hsub := SeLe4n.Kernel.Concurrency.dedupCrossCoreSgis_subset _ p hp
  -- Round 16: two sources now — the object-indexed rules and the slot rule.
  rcases List.mem_append.mp hsub with hObj | hSlot
  · obtain ⟨oid, _, hbody⟩ := ObjectStore.exists_of_mem_fold_elim_cons post.objects
      (fun oid _ => crossCoreSgiBody pre post ec oid) p hObj
    exact crossCoreSgiBody_reschedule pre post ec oid p hbody
  · exact currentSlotChangeSgis_reschedule pre post ec p hSlot

/-- WS-SM SM5.F.4 (single-core inertness): on a single-core deployment (every thread
on the boot core ⇒ home = `bootCoreId` = `execCore`) the diff-based dispatch emits NO
SGI.  No production thread on the current single-core path has a remote home, so
`computeCrossCoreSgis` is `[]` there — the dispatch is safe to wire (trace-preserving)
and activates only once per-core affinities exist. -/
theorem computeCrossCoreSgis_nil_single_core (pre post : SystemState)
    (hAllBoot : ∀ t, SeLe4n.Kernel.determineTargetCore post t = bootCoreId)
    (hNoRemoteCur : ∀ c : CoreId, c ≠ bootCoreId →
      pre.scheduler.currentOnCore c = none)
    (hNoRemoteCurPost : ∀ c : CoreId, c ≠ bootCoreId →
      post.scheduler.currentOnCore c = none) :
    computeCrossCoreSgis pre post bootCoreId = [] := by
  unfold computeCrossCoreSgis currentSlotChangeSgis objectRuleSgis
  rw [ObjectStore.fold_elim_cons_eq_nil post.objects _ (fun oid _ =>
    crossCoreSgiBody_none_single_core pre post oid hAllBoot hNoRemoteCur)]
  -- Round 16: the slot rule is nil for the same reason the object rules are —
  -- on a single-core deployment no remote core is running anything in EITHER
  -- state, so no remote slot can have changed.  The post-state hypothesis is
  -- new and is not a weakening: it is the same single-core fact as the
  -- pre-state one, which the object rules already required.
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  · intro c _
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Decidable.not_not]
    intro hne
    rw [hNoRemoteCur c (by simpa using hne), hNoRemoteCurPost c (by simpa using hne)]

/-- WS-SM SM5.F.4 (SM6 dispatch, single-boost / resume paths): fire the optional SGI a
`pipBoostWithWake` / `restoreToReadyWithWake` / `resumeThreadOnCore` returned — the
single-SGI dispatch (lifts SM5.C `emitWakeSgi`).  Used by the live timeout / resume
paths so a remote boost or resume fires its `.reschedule` SGI. -/
def emitBoostWakeSgi (sgi : Option (CoreId × SgiKind)) : BaseIO Unit :=
  SeLe4n.Kernel.Concurrency.emitWakeSgi sgi

/-- WS-SM SM5.F.4: a local boost/resume (`none`) fires nothing. -/
@[simp] theorem emitBoostWakeSgi_none : (emitBoostWakeSgi none : BaseIO Unit) = pure () := rfl

-- ============================================================================
-- WS-SM SM8.B — the context-restore obligation, as a tripwire
-- ============================================================================

/-- WS-SM SM8.B (PR #861 review round 18): **the sites that change which thread
a core's model says is current.**

Each of these writes `scheduler.currentOnCore` and — through
`switchToThreadOnCore` — `machine.regsOnCore`.  On hardware a change of current
thread is only real once the *outgoing* context is saved into the outgoing
TCB and the *incoming* `registerContext`, `ELR_EL1`, `SPSR_EL1` and address
space are restored before `eret`.  This enumeration exists so that obligation
is a checked partition rather than prose. -/
inductive ContextSwitchSite where
  /-- The periodic tick's preemption point (`timerTickOnCore` →
      `scheduleEffectiveOnCore` → `switchToThreadOnCore`). -/
  | timerPreemption
  /-- The cross-core `.reschedule` SGI handler (`handleRescheduleSgiOnCore`). -/
  | rescheduleSgi
  /-- The suspend pipeline's own scheduling point (`suspendRescheduleOnCore`). -/
  | suspendReschedule
  /-- The vacated-core successor dispatch added in review round 17
      (`scheduleLocalSuccessor`, in `syscallDispatchCrossCoreEntry`). -/
  | vacatedCoreSuccessor
  deriving DecidableEq, Repr, Inhabited

/-- WS-SM SM8.B: the enumeration. -/
def contextSwitchSites : List ContextSwitchSite :=
  [.timerPreemption, .rescheduleSgi, .suspendReschedule, .vacatedCoreSuccessor]

/-- WS-SM SM8.B (the tripwire): every constructor is listed.  A new site that
changes a core's current thread breaks this `decide`, which is the reminder
that it owes the hardware restore every present site carries (WS-BP BP7.6). -/
theorem contextSwitchSites_complete (s : ContextSwitchSite) : s ∈ contextSwitchSites := by
  cases s <;> decide

-- WS-BP BP7.6 (v0.36.19): `contextRestoreWired`, `contextSwitchSites_restore_pending`,
-- `contextRestoreWired_none`, `scheduleLocalSuccessorLive_guard_eq_register` and
-- `suspendReschedule_guard_eq_register` are retired.  They were the honesty
-- marker that no site restored hardware context; every site now does.  Each is
-- reached only through a state-committing entry, and every such entry ends by
-- handing the HAL the context its core resumes (`Platform.FFI.restoreTrapFrame`
-- on `Architecture.restoreTargetOnCore`): the syscall seam, the timer tick, the
-- `.reschedule` receiver, the secondary bring-up and both fault entries.  A new
-- site breaks `contextSwitchSites_complete`, which is the reminder that it owes
-- the same restore.


end SeLe4n.Kernel.PriorityInheritance
