-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.SchedContext.Operations
import SeLe4n.Kernel.Scheduler.Operations.InitialThreadStart

/-! # An initial thread's scheduling context (WS-SX SX62.1)

seL4-MCS's boot gives its initial thread a scheduling context before making it
runnable: `create_initial_thread` allocates the context from the root server's
memory (`rootserver.sc`) and `configure_sched_context` configures it with the
boot time slice as both budget and period (`refill_new`) and writes the
thread's `tcbSchedContext` and the context's `scTcb`.  The configuration here
allocates the context (an unbound configured object, the root server's memory
being the configuration's), and the boot's start configures and binds it
(`bindInitialContextOnCore`), so a configuration supplies an id, never a
budget.  The same threads run; their time is charged to the context.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.SchedContextOps

/-- **WS-SX SX62.1**: the context the boot gives initial thread `tid`: `sc`
configured as seL4-MCS's boot configures `rootserver.sc` — the boot time slice
`slice` as both budget and period (a round-robin context, `MIN_REFILLS`), the
whole budget in one refill released at `now` (`refill_new`), no badge, not
sporadic — and bound to `tid`. -/
@[inline] def initialContextOf (slice now : UInt64) (tid : SeLe4n.ThreadId)
    (sc : SchedContext) : SchedContext :=
  { configuredSchedContext slice slice 0 0 0 now false sc with
    boundThreadCode := SeLe4n.ThreadId.linkCode (some tid) }

/-- **WS-SX SX62.1**: may the boot bind context `scId` to initial thread
`tid`?  The context is stored and bound to no thread, the thread is stored and
holds no context, and the boot time slice is positive (a context with no
budget would never run its thread). -/
def initialContextBindable (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) : Bool :=
  scId.val != 0 && decide (0 < st.scheduler.configDefaultTimeSlice.toNat) &&
  (match st.getSchedContext? scId with
   | some sc => sc.boundThread.isNone
   | none => false) &&
  (match st.getTcb? tid with
   | some tcb => tcb.schedContextBinding == .unbound
   | none => false)

/-- **WS-SX SX62.1**: configure context `scId` for initial thread `tid` and
bind the two, as `configure_sched_context` does at seL4-MCS's boot: the context
rewritten in its slot (`initialContextOf`), then the thread's binding written.
The slice and the time are read before either write. -/
def bindInitialContextOnCore (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) : SystemState :=
  let slice := st.scheduler.configDefaultTimeSlice
  let now := st.machine.timer
  (st.updateSchedContext scId (initialContextOf slice now tid)).updateTcb tid fun t =>
    { t with scBindingScCode := scId.word, scBindingOwnerCode := 0 }

/-- **WS-SX SX62.1**: start initial thread `tid` on its context `scId`:
configure and bind the context, then the kernel model's start
(`startInitialThreadOnCore`). -/
def startInitialThreadBoundOnCore (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) : SystemState :=
  startInitialThreadOnCore (bindInitialContextOnCore st tid scId) tid

-- ============================================================================
-- The bind's structural witnesses
-- ============================================================================

theorem updateTcb_preserves_objects_invExtK (st : SystemState) (tid : SeLe4n.ThreadId)
    (f : TCB → TCB) (h : st.objects.invExtK) : (st.updateTcb tid f).objects.invExtK := by
  cases hT : st.getTcb? tid with
  | none => rw [SystemState.updateTcb_eq_self_of_none hT]; exact h
  | some t =>
    rw [SystemState.updateTcb_eq_of_some hT]
    exact ObjectStore.invExtK_insert _ _ _ h

theorem updateSchedContext_preserves_objects_invExtK (st : SystemState)
    (scId : SeLe4n.SchedContextId) (f : SchedContext → SchedContext)
    (h : st.objects.invExtK) : (st.updateSchedContext scId f).objects.invExtK := by
  cases hS : st.getSchedContext? scId with
  | none => rw [SystemState.updateSchedContext_eq_self_of_none hS]; exact h
  | some sc =>
    rw [SystemState.updateSchedContext_eq_of_some hS]
    exact ObjectStore.invExtK_insert _ _ _ h

/-- **WS-SX SX62.1**: the bind keeps the object store's invariant. -/
theorem bindInitialContextOnCore_preserves_allTablesInvExtK (st : SystemState)
    (tid : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId) (h : st.allTablesInvExtK) :
    (bindInitialContextOnCore st tid scId).allTablesInvExtK :=
  updateTcb_preserves_objects_invExtK _ _ _ (updateSchedContext_preserves_objects_invExtK _ _ _ h)

theorem bindInitialContextOnCore_preserves_objects_invExt (st : SystemState)
    (tid : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId) (h : st.objects.invExt) :
    (bindInitialContextOnCore st tid scId).objects.invExt :=
  SystemState.updateTcb_preserves_objects_invExt _ _ _
    (SystemState.updateSchedContext_preserves_objects_invExt _ _ _ h)

/-- **WS-SX SX62.1**: the bind moves no bookkeeping: it rewrites a context and
a thread in place, each as its own kind. -/
theorem bindInitialContextOnCore_bookkeepingKept (st : SystemState)
    (tid : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId) (h : st.objects.invExt) :
    SystemState.BookkeepingKept (bindInitialContextOnCore st tid scId) st :=
  (SystemState.BookkeepingKept.updateTcb _ _ _
      (SystemState.updateSchedContext_preserves_objects_invExt _ _ _ h)).trans
    (SystemState.BookkeepingKept.updateSchedContext _ _ _ h)

theorem bindInitialContextOnCore_preserves_bookkeepingAgreesUnbounded (st : SystemState)
    (tid : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId) (h : st.objects.invExt)
    (hA : SystemState.bookkeepingAgreesUnbounded st) :
    SystemState.bookkeepingAgreesUnbounded (bindInitialContextOnCore st tid scId) :=
  hA.of_kept (bindInitialContextOnCore_bookkeepingKept st tid scId h)

-- ============================================================================
-- What the bind writes
-- ============================================================================

/-- The thread record the bind leaves: bound to `scId`. -/
@[inline] def boundToInitialContext (scId : SeLe4n.SchedContextId) (t : TCB) : TCB :=
  { t with scBindingScCode := scId.word, scBindingOwnerCode := 0 }

theorem updateSchedContext_objects_cases (st : SystemState) (scId : SeLe4n.SchedContextId)
    (f : SchedContext → SchedContext) (hInv : st.objects.invExt) (k : SeLe4n.ObjId)
    (o : KernelObject) (h : (st.updateSchedContext scId f).objects[k]? = some o) :
    st.objects[k]? = some o ∨
      ∃ sc, k = scId.toObjId ∧ st.objects[k]? = some (.schedContext sc) ∧ o = .schedContext (f sc) := by
  cases hS : st.getSchedContext? scId with
  | none => rw [SystemState.updateSchedContext_eq_self_of_none hS] at h; exact Or.inl h
  | some sc =>
    rw [SystemState.updateSchedContext_eq_of_some hS] at h
    change (st.objects.insert _ _)[k]? = _ at h
    by_cases hk : k = scId.toObjId
    · subst hk
      rw [ObjectStore.getElem?_insert_self _ _ _ hInv] at h
      cases h
      exact Or.inr ⟨sc, rfl, (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hS, rfl⟩
    · rw [ObjectStore.getElem?_insert_ne _ _ hk hInv] at h; exact Or.inl h

theorem updateTcb_objects_cases (st : SystemState) (tid : SeLe4n.ThreadId)
    (f : TCB → TCB) (hInv : st.objects.invExt) (k : SeLe4n.ObjId)
    (o : KernelObject) (h : (st.updateTcb tid f).objects[k]? = some o) :
    st.objects[k]? = some o ∨
      ∃ t, k = tid.toObjId ∧ st.objects[k]? = some (.tcb t) ∧ o = .tcb (f t) := by
  cases hT : st.getTcb? tid with
  | none => rw [SystemState.updateTcb_eq_self_of_none hT] at h; exact Or.inl h
  | some t =>
    rw [SystemState.updateTcb_eq_of_some hT] at h
    change (st.objects.insert _ _)[k]? = _ at h
    by_cases hk : k = tid.toObjId
    · subst hk
      rw [ObjectStore.getElem?_insert_self _ _ _ hInv] at h
      cases h
      exact Or.inr ⟨t, rfl, (SystemState.getTcb?_eq_some_iff _ _ _).mp hT, rfl⟩
    · rw [ObjectStore.getElem?_insert_ne _ _ hk hInv] at h; exact Or.inl h

/-- **WS-SX SX62.1**: **what the bind can leave at a key** — the pre-state's
object, the thread bound to the context, or the context configured for the
thread. -/
theorem bindInitialContextOnCore_objects_cases (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt) (k : SeLe4n.ObjId)
    (o : KernelObject) (h : (bindInitialContextOnCore st tid scId).objects[k]? = some o) :
    st.objects[k]? = some o ∨
      (∃ t, k = tid.toObjId ∧ st.objects[k]? = some (.tcb t) ∧
        o = .tcb (boundToInitialContext scId t)) ∨
      (∃ sc, k = scId.toObjId ∧ st.objects[k]? = some (.schedContext sc) ∧
        o = .schedContext (initialContextOf st.scheduler.configDefaultTimeSlice st.machine.timer
          tid sc)) := by
  have hInv1 := SystemState.updateSchedContext_preserves_objects_invExt st scId
    (initialContextOf st.scheduler.configDefaultTimeSlice st.machine.timer tid) hInv
  rcases updateTcb_objects_cases _ tid _ hInv1 k o h with h1 | ⟨t, hk, h1, rfl⟩
  · rcases updateSchedContext_objects_cases st scId _ hInv k o h1 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (Or.inr h0)
  · rcases updateSchedContext_objects_cases st scId _ hInv k _ h1 with h0 | ⟨_, _, _, e⟩
    · exact Or.inr (Or.inl ⟨t, hk, h0, rfl⟩)
    · cases e

theorem updateSchedContext_objects_ne_none (st : SystemState) (scId : SeLe4n.SchedContextId)
    (f : SchedContext → SchedContext) (hInv : st.objects.invExt) (k : SeLe4n.ObjId)
    (h : st.objects[k]? ≠ none) : (st.updateSchedContext scId f).objects[k]? ≠ none := by
  cases hS : st.getSchedContext? scId with
  | none => rw [SystemState.updateSchedContext_eq_self_of_none hS]; exact h
  | some sc =>
    rw [SystemState.updateSchedContext_eq_of_some hS]
    change (st.objects.insert _ _)[k]? ≠ none
    rw [ObjectStore.getElem?_insert _ _ _ hInv]
    split
    · exact Option.some_ne_none _
    · exact h

theorem updateTcb_objects_ne_none (st : SystemState) (tid : SeLe4n.ThreadId)
    (f : TCB → TCB) (hInv : st.objects.invExt) (k : SeLe4n.ObjId)
    (h : st.objects[k]? ≠ none) : (st.updateTcb tid f).objects[k]? ≠ none := by
  cases hT : st.getTcb? tid with
  | none => rw [SystemState.updateTcb_eq_self_of_none hT]; exact h
  | some t =>
    rw [SystemState.updateTcb_eq_of_some hT]
    change (st.objects.insert _ _)[k]? ≠ none
    rw [ObjectStore.getElem?_insert _ _ _ hInv]
    split
    · exact Option.some_ne_none _
    · exact h

/-- **WS-SX SX62.1**: the bind removes no object. -/
theorem bindInitialContextOnCore_objects_ne_none (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt) (k : SeLe4n.ObjId)
    (h : st.objects[k]? ≠ none) : (bindInitialContextOnCore st tid scId).objects[k]? ≠ none :=
  updateTcb_objects_ne_none _ _ _
    (SystemState.updateSchedContext_preserves_objects_invExt _ _ _ hInv) k
    (updateSchedContext_objects_ne_none _ _ _ hInv k h)

/-- **WS-SX SX62.1**: an object that is neither a thread nor a context is
where it was. -/
theorem bindInitialContextOnCore_objects_of_other (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (hInv : st.objects.invExt) (k : SeLe4n.ObjId)
    (o : KernelObject) (hT : ∀ t, o ≠ .tcb t) (hS : ∀ sc, o ≠ .schedContext sc)
    (h : st.objects[k]? = some o) : (bindInitialContextOnCore st tid scId).objects[k]? = some o := by
  obtain ⟨o', h'⟩ := Option.ne_none_iff_exists'.mp
    (bindInitialContextOnCore_objects_ne_none st tid scId hInv k (by rw [h]; simp))
  rcases bindInitialContextOnCore_objects_cases st tid scId hInv k o' h' with
    e | ⟨t, -, e, -⟩ | ⟨sc, -, e, -⟩
  · rw [h', ← e, h]
  · rw [h] at e; cases e; exact absurd rfl (hT t)
  · rw [h] at e; cases e; exact absurd rfl (hS sc)

/-- **WS-SX SX62.1** (field frame): the bind writes the object store alone. -/
theorem updateTcb_frame (st : SystemState) (tid : SeLe4n.ThreadId) (g : TCB → TCB) :
    st.updateTcb tid g = { st with objects := (st.updateTcb tid g).objects } := by
  cases hT : st.getTcb? tid with
  | none => rw [SystemState.updateTcb_eq_self_of_none hT]
  | some t => rw [SystemState.updateTcb_eq_of_some hT]

theorem updateSchedContext_frame (st : SystemState) (scId : SeLe4n.SchedContextId)
    (g : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext) :
    st.updateSchedContext scId g =
      { st with objects := (st.updateSchedContext scId g).objects } := by
  cases hS : st.getSchedContext? scId with
  | none => rw [SystemState.updateSchedContext_eq_self_of_none hS]
  | some sc => rw [SystemState.updateSchedContext_eq_of_some hS]

/-- **WS-SX SX62.1**: the bind writes the object store only. -/
theorem bindInitialContextOnCore_frame (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) :
    bindInitialContextOnCore st tid scId =
      { st with objects := (bindInitialContextOnCore st tid scId).objects } := by
  show ((st.updateSchedContext scId (initialContextOf st.scheduler.configDefaultTimeSlice
      st.machine.timer tid)).updateTcb tid fun t =>
        { t with scBindingScCode := scId.word, scBindingOwnerCode := 0 }) =
    { st with objects := ((st.updateSchedContext scId (initialContextOf
      st.scheduler.configDefaultTimeSlice st.machine.timer tid)).updateTcb tid fun t =>
        { t with scBindingScCode := scId.word, scBindingOwnerCode := 0 }).objects }
  rw [updateTcb_frame]
  generalize ((st.updateSchedContext scId _).updateTcb tid _).objects = o
  rw [updateSchedContext_frame st scId]

end SeLe4n.Kernel
