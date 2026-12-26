-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.Invariant.Defs
import SeLe4n.Kernel.IPC.Invariant.PerCore

/-!
# WS-SM SM6.D — Per-core IPC structural invariant bundle

This module is the definitional layer of SM6.D (plan
WS-SM SM6.D, §3.3): it restricts
the full IPC invariant bundle (`ipcInvariantFull`, nineteen conjuncts since
`v0.36.136` — the plan's "15 conjuncts post-R4" grew by five during the
SM6.D reply-object hardening, and `passiveServerIdle` was retired) to **per-core views** parameterised by an
explicit `(c : CoreId)`.

## Restriction discipline

Following plan §3.3 ("each `_perCore` variant restricts to threads on a
specific core, via the `cpuAffinity` field"), a conjunct whose *subject* is
a thread (the TCB whose property the conjunct asserts) is restricted to the
threads **homed** on core `c` — where a thread's home core is its
`cpuAffinity`, defaulting to `bootCoreId` for an unpinned thread, exactly
the core the operational wake path targets (`determineTargetCore`; the
coherence lemma `determineTargetCore_eq_threadHomeCore` lives with the
preservation layer).  Three kinds of clause are deliberately **not**
restricted:

* **Shared-object clauses** (`ipcInvariant` — notification queue
  well-formedness, `badgeWellFormed`, the per-endpoint
  `dualQueueEndpointWellFormed` clause, the endpoint head-disjointness
  clause): endpoints, notifications and CNodes are shared kernel objects
  with no core affinity; every core's view carries the whole obligation,
  because every core can operate on the object.  Restricting them via
  queue-member affinity would *weaken* the bundle (a core would admit an
  ill-formed shared object as long as no local thread is enqueued on it).
* **Existence-asserting object clauses** (the backward
  `replyCallerLinkageReciprocal` clause: `reply.caller = some tid` ⇒ the
  TCB *exists* and reciprocates): the subject is the Reply object; the
  clause asserts the very existence of the TCB, so there is no TCB whose
  affinity could scope it without losing the ∀-core recovery direction.
* **Witness positions** (the `prev` thread witnessing queue reachability,
  the donation `owner`, the second thread of a uniqueness pair): witnesses
  are part of the asserted property, not the quantification domain.

This makes the decomposition **exact**: the ∀-core aggregate
(`ipcInvariantFull_smp`) is equivalent to the global bundle
(`ipcInvariantFull_smp_iff_full`) — instantiating each
restricted conjunct at the subject's own home core recovers the global
form, and the global form weakens to every slice.  Nothing is lost and
nothing is silently strengthened.

No conjunct reads the scheduler: the one that did, `passiveServerIdle`,
was retired in `v0.36.136`.

**AK7 typed-accessor discipline** (matching SM4.D): every per-core
predicate routes TCB / Reply / SchedContext lookups through the typed
`getTcb?` / `getReply?` / `getSchedContext?` accessors.  The endpoint /
notification predicates keep the raw `objects[oid]?` form so the bodies
stay textually parallel to the single-core surface; they are
propositions, so they sit in the census's diagnostic `STORE_READ_SPEC`
population rather than the enforced `STORE_READ_CODE` one, which is
**zero**.  (The older justification here named `RAW_LOOKUP_TID` and the
`tid`- versus `ObjId`-keyed distinction.  That metric was retired at
v0.35.7: it summed both populations, and the key type was never the
property -- four id types carry `.toObjId`.)

Axiom-clean: every theorem depends only on the standard foundational
axioms (`propext` / `Quot.sound` / `Classical.choice`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId bootCoreId)

-- ============================================================================
-- §0  Home core
-- ============================================================================

/-- WS-SM SM6.D: the core a thread is *homed* on — its `cpuAffinity`, with
an unpinned thread (`cpuAffinity = none`) homed on `bootCoreId`.  This is
the definitional counterpart of the operational wake target
`determineTargetCore` (which reads the same field through `getTcb?`); the
coherence lemma `determineTargetCore_eq_threadHomeCore` (preservation
layer) pins the two together, so the per-core invariant slices partition
threads by exactly the core the cross-core wake path delivers them to. -/
noncomputable def threadHomeCore (tcb : TCB) : CoreId :=
  tcb.cpuAffinity.getD bootCoreId

-- ============================================================================
-- §1  Per-core structural conjunct forms (SM6.D.3–D.6 + companions)
-- ============================================================================

def allPendingMessagesBounded_perCore (st : SystemState) (c : CoreId) : Prop :=
  ∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (msg : IpcMessage),
    st.getTcb? tid = some tcb → threadHomeCore tcb = c →
    tcb.pendingMessage = some msg →
    msg.bounded

/-- SM6.D: per-core form of `blockedThreadsPendingMessageConsistent` (V3-G1). -/
def blockedThreadsPendingMessageConsistent_perCore (st : SystemState) (c : CoreId) : Prop :=
  ∀ (tid : SeLe4n.ThreadId) (tcb : TCB),
    st.getTcb? tid = some tcb → threadHomeCore tcb = c →
    match tcb.ipcState with
    | .blockedOnReceive _ => tcb.pendingMessage = none
    | .blockedOnNotification _ => tcb.pendingMessage = none
    | .blockedOnSend _ => tcb.pendingMessage = none
    | .blockedOnCall _ => tcb.pendingMessage = none
    | _ => True

/-- SM6.D: per-core form of `blockedThreadTimeoutConsistent` (Z6-J).  The
referenced SchedContext lookup routes through the typed
`getSchedContext?`. -/
def blockedThreadTimeoutConsistent_perCore (st : SystemState) (c : CoreId) : Prop :=
  ∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (scId : SeLe4n.SchedContextId),
    st.getTcb? tid = some tcb → threadHomeCore tcb = c →
    tcb.timeoutBudget = some scId →
    (∃ sc, st.getSchedContext? scId = some sc) ∧
    (match tcb.ipcState with
     | .blockedOnSend _ | .blockedOnReceive _ | .blockedOnCall _ | .blockedOnReply _ => True
     | _ => False)

/-- SM6.D: per-core form of `donationChainAcyclic` (Z7-F).  Restricted on
the first thread of the 2-cycle; the ∀-core aggregate recovers the global
form at that thread's home core. -/
def donationChainAcyclic_perCore (st : SystemState) (c : CoreId) : Prop :=
  ∀ (tid1 tid2 : SeLe4n.ThreadId) (tcb1 tcb2 : TCB)
    (scId1 scId2 : SeLe4n.SchedContextId),
    st.getTcb? tid1 = some tcb1 → threadHomeCore tcb1 = c →
    st.getTcb? tid2 = some tcb2 →
    tcb1.schedContextBinding = .donated scId1 tid2 →
    tcb2.schedContextBinding = .donated scId2 tid1 →
    False

/-- SM6.D: per-core form of `donationOwnerValid` (Z7-G).  Restricted on
the donee (the thread holding the `.donated` binding); the SchedContext
and the original owner are witness positions.  The SchedContext lookup
routes through the typed `getSchedContext?`, the owner through
`getTcb?`. -/
def donationOwnerValid_perCore (st : SystemState) (c : CoreId) : Prop :=
  ∀ (tid : SeLe4n.ThreadId) (tcb : TCB)
    (scId : SeLe4n.SchedContextId) (owner : SeLe4n.ThreadId),
    st.getTcb? tid = some tcb → threadHomeCore tcb = c →
    tcb.schedContextBinding = .donated scId owner →
    (∃ sc, st.getSchedContext? scId = some sc ∧
      sc.boundThread = some tid) ∧
    (∃ ownerTcb, st.getTcb? owner = some ownerTcb ∧
      ownerTcb.schedContextBinding.isDonated = false ∧
      ∃ epId, ownerTcb.ipcState = .blockedOnReply epId)

/-- SM6.D: per-core form of `donationBudgetTransfer` (Z7-I).  Restricted on
the first holder of the uniqueness pair. -/
def donationBudgetTransfer_perCore (st : SystemState) (c : CoreId) : Prop :=
  ∀ (tid1 tid2 : SeLe4n.ThreadId) (tcb1 tcb2 : TCB)
    (scId : SeLe4n.SchedContextId),
    st.getTcb? tid1 = some tcb1 → threadHomeCore tcb1 = c →
    st.getTcb? tid2 = some tcb2 →
    tid1 ≠ tid2 →
    tcb1.schedContextBinding.scId? = some scId →
    tcb2.schedContextBinding.scId? = some scId →
    False

/-- SM6.D: per-core form of `replyCallerLinkageReciprocal`.  The forward
clause (TCB → Reply) restricts on the TCB subject; the backward clause
(Reply → TCB) asserts the very *existence* of the caller TCB — its subject
is the Reply object, which has no affinity — so it is carried whole in
every core's view (restricting it on the asserted TCB's affinity would be
circular and would lose the ∀-core recovery). -/
def replyCallerLinkageReciprocal_perCore (st : SystemState) (c : CoreId) : Prop :=
  (∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (rid : SeLe4n.ReplyId),
      st.getTcb? tid = some tcb → threadHomeCore tcb = c →
      tcb.replyObject = some rid →
      ∃ r, st.getReply? rid = some r ∧ r.caller = some tid) ∧
  (∀ (rid : SeLe4n.ReplyId) (r : Reply) (tid : SeLe4n.ThreadId),
      st.getReply? rid = some r →
      r.caller = some tid →
      ∃ tcb, st.getTcb? tid = some tcb ∧ tcb.replyObject = some rid ∧
        ∃ (ep : SeLe4n.ObjId),
          tcb.ipcState = .blockedOnReply ep)

/-- SM6.D: per-core form of `blockedOnReplyHasReplyObject` (#7.4). -/
def blockedOnReplyHasReplyObject_perCore (st : SystemState) (c : CoreId) : Prop :=
  ∀ (tid : SeLe4n.ThreadId) (tcb : TCB)
      (ep : SeLe4n.ObjId),
      st.getTcb? tid = some tcb → threadHomeCore tcb = c →
      tcb.ipcState = .blockedOnReply ep →
      ∃ rid, tcb.replyObject = some rid

/-- SM6.D: per-core form of `replyCallerLinkage` (16th conjunct). -/
def replyCallerLinkage_perCore (st : SystemState) (c : CoreId) : Prop :=
  replyCallerLinkageReciprocal_perCore st c ∧ blockedOnReplyHasReplyObject_perCore st c

/-- SM6.D: per-core form of `pendingReceiveReplyWellFormed` (17th
conjunct).  Both the stash well-formedness clause and the injectivity
clause restrict on the (first) stashing receiver. -/
def pendingReceiveReplyWellFormed_perCore (st : SystemState) (c : CoreId) : Prop :=
  (∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (rid : SeLe4n.ReplyId),
    st.getTcb? tid = some tcb → threadHomeCore tcb = c →
    tcb.pendingReceiveReply = some rid →
    (∃ ep, tcb.ipcState = .blockedOnReceive ep) ∧
    (∃ r, st.getReply? rid = some r ∧ r.caller = none)) ∧
  (∀ (tid₁ tid₂ : SeLe4n.ThreadId) (tcb₁ tcb₂ : TCB) (rid : SeLe4n.ReplyId),
    st.getTcb? tid₁ = some tcb₁ → threadHomeCore tcb₁ = c →
    st.getTcb? tid₂ = some tcb₂ →
    tcb₁.pendingReceiveReply = some rid → tcb₂.pendingReceiveReply = some rid →
    tid₁ = tid₂) ∧
  (∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (rid : SeLe4n.ReplyId),
    st.getTcb? tid = some tcb → threadHomeCore tcb = c →
    tcb.pendingReceiveReply = some rid →
    ∃ r, st.getReply? rid = some r ∧ SeLe4n.ThreadId.linkIs r.stasherCode tid = true)

/-- SM6.D: per-core form of `donationOwnerUnique` (Z7-H').  Restricted on
the first donation holder of the uniqueness pair. -/
def donationOwnerUnique_perCore (st : SystemState) (c : CoreId) : Prop :=
  ∀ (tid1 tid2 : SeLe4n.ThreadId) (tcb1 tcb2 : TCB)
    (scId1 scId2 : SeLe4n.SchedContextId) (owner : SeLe4n.ThreadId),
    st.getTcb? tid1 = some tcb1 → threadHomeCore tcb1 = c →
    st.getTcb? tid2 = some tcb2 →
    tcb1.schedContextBinding = .donated scId1 owner →
    tcb2.schedContextBinding = .donated scId2 owner →
    tid1 = tid2

-- ============================================================================
-- §2  Restriction bridges: the global conjunct weakens to every core's slice
-- ============================================================================

theorem allPendingMessagesBounded_perCore_of_global {st : SystemState}
    (h : allPendingMessagesBounded st) (c : CoreId) :
    allPendingMessagesBounded_perCore st c :=
  fun tid tcb msg hTcb _ hMsg => h tid tcb msg ((SystemState.getTcb?_eq_some_iff _ _ _).mp hTcb) hMsg

theorem blockedThreadsPendingMessageConsistent_perCore_of_global {st : SystemState}
    (h : blockedThreadsPendingMessageConsistent st) (c : CoreId) :
    blockedThreadsPendingMessageConsistent_perCore st c :=
  fun tid tcb hTcb _ => h tid tcb ((SystemState.getTcb?_eq_some_iff _ _ _).mp hTcb)

theorem blockedThreadTimeoutConsistent_perCore_of_global {st : SystemState}
    (h : blockedThreadTimeoutConsistent st) (c : CoreId) :
    blockedThreadTimeoutConsistent_perCore st c := by
  intro tid tcb scId hTcb _ hBudget
  obtain ⟨⟨sc, hSc⟩, hBlk⟩ := h tid tcb scId ((SystemState.getTcb?_eq_some_iff _ _ _).mp hTcb) hBudget
  exact ⟨⟨sc, (SystemState.getSchedContext?_eq_some_iff st scId sc).mpr hSc⟩, hBlk⟩

theorem donationChainAcyclic_perCore_of_global {st : SystemState}
    (h : donationChainAcyclic st) (c : CoreId) :
    donationChainAcyclic_perCore st c :=
  fun tid1 tid2 tcb1 tcb2 scId1 scId2 h1 _ h2 hB1 hB2 =>
    h tid1 tid2 tcb1 tcb2 scId1 scId2 ((SystemState.getTcb?_eq_some_iff _ _ _).mp h1) ((SystemState.getTcb?_eq_some_iff _ _ _).mp h2) hB1 hB2

theorem donationOwnerValid_perCore_of_global {st : SystemState}
    (h : donationOwnerValid st) (c : CoreId) :
    donationOwnerValid_perCore st c := by
  intro tid tcb scId owner hTcb _ hBind
  obtain ⟨⟨sc, hSc, hBound⟩, ⟨ownerTcb, hOwner, hUnbound, hReply⟩⟩ :=
    h tid tcb scId owner ((SystemState.getTcb?_eq_some_iff _ _ _).mp hTcb) hBind
  exact ⟨⟨sc, (SystemState.getSchedContext?_eq_some_iff st scId sc).mpr hSc, hBound⟩,
    ⟨ownerTcb, (SystemState.getTcb?_eq_some_iff _ _ _).mpr hOwner, hUnbound, hReply⟩⟩

theorem donationBudgetTransfer_perCore_of_global {st : SystemState}
    (h : donationBudgetTransfer st) (c : CoreId) :
    donationBudgetTransfer_perCore st c :=
  fun tid1 tid2 tcb1 tcb2 scId h1 _ h2 hNe hS1 hS2 =>
    h tid1 tid2 tcb1 tcb2 scId ((SystemState.getTcb?_eq_some_iff _ _ _).mp h1) ((SystemState.getTcb?_eq_some_iff _ _ _).mp h2) hNe hS1 hS2

theorem replyCallerLinkageReciprocal_perCore_of_global {st : SystemState}
    (h : replyCallerLinkageReciprocal st) (c : CoreId) :
    replyCallerLinkageReciprocal_perCore st c := by
  refine ⟨fun tid tcb rid hTcb _ hRep => ?_, fun rid r tid hRep hCaller => ?_⟩
  · obtain ⟨r, hR, hBack⟩ := h.1 tid tcb rid ((SystemState.getTcb?_eq_some_iff _ _ _).mp hTcb) hRep
    exact ⟨r, (SystemState.getReply?_eq_some_iff st rid r).mpr hR, hBack⟩
  · obtain ⟨tcb, hTcb, hFwd, hBlk⟩ :=
      h.2 rid r tid ((SystemState.getReply?_eq_some_iff st rid r).mp hRep) hCaller
    exact ⟨tcb, (SystemState.getTcb?_eq_some_iff _ _ _).mpr hTcb, hFwd, hBlk⟩

theorem blockedOnReplyHasReplyObject_perCore_of_global {st : SystemState}
    (h : blockedOnReplyHasReplyObject st) (c : CoreId) :
    blockedOnReplyHasReplyObject_perCore st c :=
  fun tid tcb ep hTcb _ hIpc => h tid tcb ep ((SystemState.getTcb?_eq_some_iff _ _ _).mp hTcb) hIpc

theorem replyCallerLinkage_perCore_of_global {st : SystemState}
    (h : replyCallerLinkage st) (c : CoreId) :
    replyCallerLinkage_perCore st c :=
  ⟨replyCallerLinkageReciprocal_perCore_of_global h.1 c,
   blockedOnReplyHasReplyObject_perCore_of_global h.2 c⟩

theorem pendingReceiveReplyWellFormed_perCore_of_global {st : SystemState}
    (h : pendingReceiveReplyWellFormed st) (c : CoreId) :
    pendingReceiveReplyWellFormed_perCore st c :=
  ⟨fun tid tcb rid hTcb _ hStash => h.1 tid tcb rid hTcb hStash,
   fun tid₁ tid₂ tcb₁ tcb₂ rid h1 _ h2 hS1 hS2 => h.2.1 tid₁ tid₂ tcb₁ tcb₂ rid h1 h2 hS1 hS2,
   fun tid tcb rid hTcb _ hStash => h.2.2 tid tcb rid hTcb hStash⟩

theorem donationOwnerUnique_perCore_of_global {st : SystemState}
    (h : donationOwnerUnique st) (c : CoreId) :
    donationOwnerUnique_perCore st c :=
  fun tid1 tid2 tcb1 tcb2 scId1 scId2 owner h1 _ h2 hB1 hB2 =>
    h tid1 tid2 tcb1 tcb2 scId1 scId2 owner ((SystemState.getTcb?_eq_some_iff _ _ _).mp h1) ((SystemState.getTcb?_eq_some_iff _ _ _).mp h2) hB1 hB2

-- ============================================================================
-- §3  Recovery bridges: the ∀-core slices jointly recover the global conjunct
-- ============================================================================
--
-- Each proof instantiates the per-core family at the subject thread's own
-- home core (`threadHomeCore tcb`), so no assumption about the core
-- topology is needed — the slices form an exact cover of the thread
-- domain.

theorem allPendingMessagesBounded_of_forall_perCore {st : SystemState}
    (h : ∀ c, allPendingMessagesBounded_perCore st c) :
    allPendingMessagesBounded st :=
  fun tid tcb msg hRaw hMsg =>
    h (threadHomeCore tcb) tid tcb msg ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hRaw) rfl hMsg

theorem blockedThreadsPendingMessageConsistent_of_forall_perCore {st : SystemState}
    (h : ∀ c, blockedThreadsPendingMessageConsistent_perCore st c) :
    blockedThreadsPendingMessageConsistent st :=
  fun tid tcb hRaw =>
    h (threadHomeCore tcb) tid tcb ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hRaw) rfl

theorem blockedThreadTimeoutConsistent_of_forall_perCore {st : SystemState}
    (h : ∀ c, blockedThreadTimeoutConsistent_perCore st c) :
    blockedThreadTimeoutConsistent st := by
  intro tid tcb scId hRaw hBudget
  obtain ⟨⟨sc, hSc⟩, hBlk⟩ :=
    h (threadHomeCore tcb) tid tcb scId ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hRaw) rfl hBudget
  exact ⟨⟨sc, (SystemState.getSchedContext?_eq_some_iff st scId sc).mp hSc⟩, hBlk⟩

theorem donationChainAcyclic_of_forall_perCore {st : SystemState}
    (h : ∀ c, donationChainAcyclic_perCore st c) :
    donationChainAcyclic st :=
  fun tid1 tid2 tcb1 tcb2 scId1 scId2 h1 h2 hB1 hB2 =>
    h (threadHomeCore tcb1) tid1 tid2 tcb1 tcb2 scId1 scId2
      ((SystemState.getTcb?_eq_some_iff _ _ _).mpr h1) rfl ((SystemState.getTcb?_eq_some_iff _ _ _).mpr h2) hB1 hB2

theorem donationOwnerValid_of_forall_perCore {st : SystemState}
    (h : ∀ c, donationOwnerValid_perCore st c) :
    donationOwnerValid st := by
  intro tid tcb scId owner hRaw hBind
  obtain ⟨⟨sc, hSc, hBound⟩, ⟨ownerTcb, hOwner, hUnbound, hReply⟩⟩ :=
    h (threadHomeCore tcb) tid tcb scId owner ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hRaw) rfl hBind
  exact ⟨⟨sc, (SystemState.getSchedContext?_eq_some_iff st scId sc).mp hSc, hBound⟩,
    ⟨ownerTcb, (SystemState.getTcb?_eq_some_iff _ _ _).mp hOwner, hUnbound, hReply⟩⟩

theorem donationBudgetTransfer_of_forall_perCore {st : SystemState}
    (h : ∀ c, donationBudgetTransfer_perCore st c) :
    donationBudgetTransfer st :=
  fun tid1 tid2 tcb1 tcb2 scId h1 h2 hNe hS1 hS2 =>
    h (threadHomeCore tcb1) tid1 tid2 tcb1 tcb2 scId
      ((SystemState.getTcb?_eq_some_iff _ _ _).mpr h1) rfl ((SystemState.getTcb?_eq_some_iff _ _ _).mpr h2) hNe hS1 hS2

theorem replyCallerLinkageReciprocal_of_forall_perCore {st : SystemState}
    (h : ∀ c, replyCallerLinkageReciprocal_perCore st c) :
    replyCallerLinkageReciprocal st := by
  refine ⟨fun tid tcb rid hRaw hRep => ?_, fun rid r tid hRep hCaller => ?_⟩
  · obtain ⟨r, hR, hBack⟩ :=
      (h (threadHomeCore tcb)).1 tid tcb rid ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hRaw) rfl hRep
    exact ⟨r, (SystemState.getReply?_eq_some_iff st rid r).mp hR, hBack⟩
  · obtain ⟨tcb, hTcb, hFwd, hBlk⟩ :=
      (h bootCoreId).2 rid r tid ((SystemState.getReply?_eq_some_iff st rid r).mpr hRep) hCaller
    exact ⟨tcb, (SystemState.getTcb?_eq_some_iff _ _ _).mp hTcb, hFwd, hBlk⟩

theorem blockedOnReplyHasReplyObject_of_forall_perCore {st : SystemState}
    (h : ∀ c, blockedOnReplyHasReplyObject_perCore st c) :
    blockedOnReplyHasReplyObject st :=
  fun tid tcb ep hRaw hIpc =>
    h (threadHomeCore tcb) tid tcb ep ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hRaw) rfl hIpc

theorem replyCallerLinkage_of_forall_perCore {st : SystemState}
    (h : ∀ c, replyCallerLinkage_perCore st c) :
    replyCallerLinkage st :=
  ⟨replyCallerLinkageReciprocal_of_forall_perCore (fun c => (h c).1),
   blockedOnReplyHasReplyObject_of_forall_perCore (fun c => (h c).2)⟩

theorem pendingReceiveReplyWellFormed_of_forall_perCore {st : SystemState}
    (h : ∀ c, pendingReceiveReplyWellFormed_perCore st c) :
    pendingReceiveReplyWellFormed st :=
  ⟨fun tid tcb rid hTcb hStash =>
      (h (threadHomeCore tcb)).1 tid tcb rid hTcb rfl hStash,
   fun tid₁ tid₂ tcb₁ tcb₂ rid h1 h2 hS1 hS2 =>
      (h (threadHomeCore tcb₁)).2.1 tid₁ tid₂ tcb₁ tcb₂ rid h1 rfl h2 hS1 hS2,
   fun tid tcb rid hTcb hStash =>
      (h (threadHomeCore tcb)).2.2 tid tcb rid hTcb rfl hStash⟩

theorem donationOwnerUnique_of_forall_perCore {st : SystemState}
    (h : ∀ c, donationOwnerUnique_perCore st c) :
    donationOwnerUnique st :=
  fun tid1 tid2 tcb1 tcb2 scId1 scId2 owner h1 h2 hB1 hB2 =>
    h (threadHomeCore tcb1) tid1 tid2 tcb1 tcb2 scId1 scId2 owner
      ((SystemState.getTcb?_eq_some_iff _ _ _).mpr h1) rfl ((SystemState.getTcb?_eq_some_iff _ _ _).mpr h2) hB1 hB2

-- ============================================================================
-- §4  Exactness: per-conjunct ∀-core ↔ global equivalences (SM6.D.3–D.6)
-- ============================================================================

-- ============================================================================
-- §5  SM6.D.1: the per-core IPC invariant bundle aggregate
-- ============================================================================

/-- WS-SM SM6.D.1: **the per-core IPC invariant bundle** — core `c`'s view
of `ipcInvariantFull`, one field per conjunct in the same order.

The plan (WS-SM SM6 §3.3) sketched this aggregate over
the fifteen R4-era conjuncts; the bundle grew to twenty during the SM6.D
reply-object hardening (reply↔caller linkage, server-first receive stash,
donation-owner uniqueness, queue-tail blocking, strict link-target
blocking), then lost `passiveServerIdle` at `v0.36.136`, and this per-core
form mirrors the **current** twenty-conjunct
`ipcInvariantFull` — dropping the five newer conjuncts from the per-core
view would re-open on the SMP surface exactly the false-assurance gaps
they closed (a stale reply cap acting on the wrong caller, a stranded
receive stash, a double-spent donation).

Thread-subject conjuncts are restricted to the threads homed on `c`;
shared-object clauses (`ipcInvariant`, `badgeWellFormed`, the embedded
endpoint well-formedness / head-disjointness / backward reply-linkage
clauses) are carried whole in every core's view.  Declared as a `structure` so consumers use named projections
(`h.queueHeadBlockedConsistent`) rather than fragile `.2.2.…` chains —
the AN3-B lesson applied from day one. -/
structure ipcInvariantFull_perCore (st : SystemState) (c : CoreId) : Prop where
  ipcInvariant : ipcInvariant st
  allPendingMessagesBounded : allPendingMessagesBounded_perCore st c
  badgeWellFormed : badgeWellFormed st
  blockedThreadsPendingMessageConsistent : blockedThreadsPendingMessageConsistent_perCore st c
  blockedThreadTimeoutConsistent : blockedThreadTimeoutConsistent_perCore st c
  donationChainAcyclic : donationChainAcyclic_perCore st c
  donationOwnerValid : donationOwnerValid_perCore st c
  donationBudgetTransfer : donationBudgetTransfer_perCore st c
  replyCallerLinkage : replyCallerLinkage_perCore st c
  pendingReceiveReplyWellFormed : pendingReceiveReplyWellFormed_perCore st c
  donationOwnerUnique : donationOwnerUnique_perCore st c
  /-- The binding pair is a shared-object clause, carried whole. -/
  notificationBindingReciprocal : notificationBindingReciprocal st

/-- WS-SM SM6.D.1: the ∀-core SMP aggregate — every core's view of the
IPC invariant bundle holds. -/
def ipcInvariantFull_smp (st : SystemState) : Prop :=
  ∀ c : CoreId, ipcInvariantFull_perCore st c

theorem ipcInvariantFull_smp_at {st : SystemState} (c : CoreId)
    (h : ipcInvariantFull_smp st) : ipcInvariantFull_perCore st c := h c

/-- SM6.D.1 restriction: the global bundle weakens to core `c`'s view. -/
theorem ipcInvariantFull_perCore_of_full {st : SystemState} {c : CoreId}
    (h : ipcInvariantFull st) :
    ipcInvariantFull_perCore st c where
  ipcInvariant := h.ipcInvariant
  allPendingMessagesBounded := allPendingMessagesBounded_perCore_of_global h.allPendingMessagesBounded c
  badgeWellFormed := h.badgeWellFormed
  blockedThreadsPendingMessageConsistent :=
    blockedThreadsPendingMessageConsistent_perCore_of_global h.blockedThreadsPendingMessageConsistent c
  blockedThreadTimeoutConsistent :=
    blockedThreadTimeoutConsistent_perCore_of_global h.blockedThreadTimeoutConsistent c
  donationChainAcyclic := donationChainAcyclic_perCore_of_global h.donationChainAcyclic c
  donationOwnerValid := donationOwnerValid_perCore_of_global h.donationOwnerValid c
  donationBudgetTransfer := donationBudgetTransfer_perCore_of_global h.donationBudgetTransfer c
  replyCallerLinkage := replyCallerLinkage_perCore_of_global h.replyCallerLinkage c
  pendingReceiveReplyWellFormed :=
    pendingReceiveReplyWellFormed_perCore_of_global h.pendingReceiveReplyWellFormed c
  donationOwnerUnique := donationOwnerUnique_perCore_of_global h.donationOwnerUnique c
  notificationBindingReciprocal := h.notificationBindingReciprocal

/-- SM6.D.1 recovery: the ∀-core SMP aggregate recovers the full global
bundle (each restricted conjunct instantiated at its subject's home core). -/
theorem ipcInvariantFull_of_smp {st : SystemState}
    (h : ipcInvariantFull_smp st) : ipcInvariantFull st :=
  ⟨(h bootCoreId).ipcInvariant,
   allPendingMessagesBounded_of_forall_perCore (fun c => (h c).allPendingMessagesBounded),
   (h bootCoreId).badgeWellFormed,
   blockedThreadsPendingMessageConsistent_of_forall_perCore
     (fun c => (h c).blockedThreadsPendingMessageConsistent),
   blockedThreadTimeoutConsistent_of_forall_perCore
     (fun c => (h c).blockedThreadTimeoutConsistent),
   donationChainAcyclic_of_forall_perCore (fun c => (h c).donationChainAcyclic),
   donationOwnerValid_of_forall_perCore (fun c => (h c).donationOwnerValid),
   donationBudgetTransfer_of_forall_perCore (fun c => (h c).donationBudgetTransfer),
   replyCallerLinkage_of_forall_perCore (fun c => (h c).replyCallerLinkage),
   pendingReceiveReplyWellFormed_of_forall_perCore
     (fun c => (h c).pendingReceiveReplyWellFormed),
   donationOwnerUnique_of_forall_perCore (fun c => (h c).donationOwnerUnique),
   (h bootCoreId).notificationBindingReciprocal⟩

/-- SM6.D.1 recovery to the plan's fifteen-conjunct structural core
(`ipcInvariantCore` — the "15 conjuncts post-R4" the plan names). -/
theorem ipcInvariantCore_of_smp {st : SystemState}
    (h : ipcInvariantFull_smp st) : ipcInvariantCore st :=
  (ipcInvariantFull_of_smp h).toCore

/-- SM6.D.1 **exact decomposition**: the ∀-core SMP bundle is equivalent
to the global bundle.  This is the precise sense in which "the 15-conjunct
bundle carries through per-core structurally unchanged" (plan §3.3): nothing
is weakened and nothing is added. -/
theorem ipcInvariantFull_smp_iff_full (st : SystemState) :
    ipcInvariantFull_smp st ↔ ipcInvariantFull st :=
  ⟨ipcInvariantFull_of_smp, fun h _ => ipcInvariantFull_perCore_of_full h⟩

-- ============================================================================
-- §6  Default-state witness: every core's bundle view holds at boot
-- ============================================================================

/-- Local helper: no TCB lookup succeeds on the default state. -/
private theorem default_no_tcb {tid : SeLe4n.ThreadId} {tcb : TCB}
    (h : (default : SystemState).getTcb? tid = some tcb) : False := by
  rw [default_getTcb?_none] at h
  cases h

/-- WS-SM SM6.D: the freshly-booted (empty) system satisfies every core's
bundle view — the boot witness that the per-core bundle is establishable,
not merely preservable. -/
theorem default_ipcInvariantFull_perCore (c : CoreId) :
    ipcInvariantFull_perCore (default : SystemState) c where
  ipcInvariant := fun oid ntfn h => by
    rw [SystemState.default_objects_getElem?] at h; cases h
  allPendingMessagesBounded := fun tid tcb msg hTcb _ _ => absurd hTcb default_no_tcb
  badgeWellFormed :=
    ⟨fun oid ntfn badge h _ => (by rw [SystemState.default_objects_getElem?] at h; cases h),
     fun oid cn slot cap badge h _ _ => (by rw [SystemState.default_objects_getElem?] at h; cases h)⟩
  blockedThreadsPendingMessageConsistent := fun tid tcb hTcb _ => absurd hTcb default_no_tcb
  blockedThreadTimeoutConsistent := fun tid tcb scId hTcb _ _ => absurd hTcb default_no_tcb
  donationChainAcyclic := fun tid1 tid2 tcb1 tcb2 scId1 scId2 h1 _ _ _ _ =>
    default_no_tcb h1
  donationOwnerValid := fun tid tcb scId owner hTcb _ _ => absurd hTcb default_no_tcb
  donationBudgetTransfer := fun tid1 tid2 tcb1 tcb2 scId h1 _ _ _ _ _ =>
    default_no_tcb h1
  replyCallerLinkage :=
    ⟨⟨fun tid tcb rid hTcb _ _ => absurd hTcb default_no_tcb,
      fun rid r tid hRep _ => (by
        rw [SystemState.getReply?_eq_some_iff _ rid r, SystemState.default_objects_getElem?] at hRep
        cases hRep)⟩,
     fun tid tcb ep hTcb _ _ => absurd hTcb default_no_tcb⟩
  pendingReceiveReplyWellFormed :=
    ⟨fun tid tcb rid hTcb _ _ => absurd hTcb default_no_tcb,
     fun tid₁ tid₂ tcb₁ tcb₂ rid h1 _ _ _ _ => absurd h1 default_no_tcb,
     fun tid tcb rid hTcb _ _ => absurd hTcb default_no_tcb⟩
  donationOwnerUnique := fun tid1 tid2 tcb1 tcb2 scId1 scId2 owner h1 _ _ _ _ =>
    absurd h1 default_no_tcb
  notificationBindingReciprocal := .of_objects_none SystemState.default_objects_getElem?

/-- WS-SM SM6.D: the default state satisfies the ∀-core SMP aggregate. -/
theorem default_ipcInvariantFull_smp : ipcInvariantFull_smp (default : SystemState) :=
  fun c => default_ipcInvariantFull_perCore c

end SeLe4n.Kernel
