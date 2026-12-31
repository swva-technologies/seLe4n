/-
  seLe4n - A Lean Microkernel
  Copyright (C) 2026 Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.CrossCore.TimeoutTick

/-!
# WS-SX SX69.1 — what the timeout fault's charge writes

The timeout fault arm's first write (`timeoutChargeState`) charges the used-up
context, restarts its consumed time and places it on the executing core's
release queue.  It writes scheduling contexts and the release queues and
nothing else: every object that is no scheduling context is the object it was,
and every core's current slot and run queue are what they were.  This file
states that frame once (`objectsAgreeOffSchedContexts`), so each invariant the
timer entry keeps reads its premises across the charge from it.
-/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

/-- `st'` holds every object of `st` that is no scheduling context, and no
other: the frame of a write to scheduling contexts alone. -/
def objectsAgreeOffSchedContexts (st' st : SystemState) : Prop :=
  ∀ (k : SeLe4n.ObjId) (o : KernelObject), (∀ sc, o ≠ .schedContext sc) →
    (st'.objects[k]? = some o ↔ st.objects[k]? = some o)

namespace objectsAgreeOffSchedContexts

theorem refl (st : SystemState) : objectsAgreeOffSchedContexts st st := fun _ _ _ => Iff.rfl

theorem trans {a b d : SystemState} (h₁ : objectsAgreeOffSchedContexts a b)
    (h₂ : objectsAgreeOffSchedContexts b d) : objectsAgreeOffSchedContexts a d :=
  fun k o ho => (h₁ k o ho).trans (h₂ k o ho)

/-- A release-queue edit writes scheduling contexts alone. -/
theorem of_releaseLinks {st st' : SystemState} (h : st'.objectsAgreeOffReleaseLinks st) :
    objectsAgreeOffSchedContexts st' st :=
  fun _ _ ho => ⟨fun hx => h.symm.get_of_not_sc ho hx, fun hx => h.get_of_not_sc ho hx⟩

/-- A scheduling context rewritten in its slot. -/
theorem rewriteObject_schedContext {st : SystemState} {scId : SchedContextId}
    {sc sc' : SchedContext} (hSc : st.getSchedContext? scId = some sc)
    (hA : st.rewriteAdmissible scId.toObjId (.schedContext sc')) (hInv : st.objects.invExt) :
    objectsAgreeOffSchedContexts (st.rewriteObject scId.toObjId (.schedContext sc') hA) st := by
  intro k o ho
  by_cases e : scId.toObjId = k
  · subst e
    have hx := (SystemState.getSchedContext?_eq_some_iff st scId sc).mp hSc
    rw [SystemState.rewriteObject_objects_self _ _ _ _ hInv, hx]
    exact ⟨fun h => absurd (Option.some.inj h).symm (ho sc'),
      fun h => absurd (Option.some.inj h).symm (ho sc)⟩
  · rw [SystemState.rewriteObject_objects_ne _ _ _ _ _ e hInv]

theorem getTcb? {st st' : SystemState} (h : objectsAgreeOffSchedContexts st' st)
    (t : SeLe4n.ThreadId) : st'.getTcb? t = st.getTcb? t := by
  cases e : st.getTcb? t with
  | some x =>
    exact (SystemState.getTcb?_eq_some_iff _ _ _).mpr
      ((h _ _ (fun _ h => KernelObject.noConfusion h)).mpr ((SystemState.getTcb?_eq_some_iff _ _ _).mp e))
  | none =>
    cases e' : st'.getTcb? t with
    | none => rfl
    | some x =>
      have := (h _ _ (fun _ h => KernelObject.noConfusion h)).mp
        ((SystemState.getTcb?_eq_some_iff _ _ _).mp e')
      rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr this] at e; cases e

theorem getEndpoint? {st st' : SystemState} (h : objectsAgreeOffSchedContexts st' st)
    (e : SeLe4n.ObjId) : st'.getEndpoint? e = st.getEndpoint? e := by
  cases he : st.getEndpoint? e with
  | some x =>
    exact (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr
      ((h _ _ (fun _ h => KernelObject.noConfusion h)).mpr
        ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp he))
  | none =>
    cases he' : st'.getEndpoint? e with
    | none => rfl
    | some x =>
      have := (h _ _ (fun _ h => KernelObject.noConfusion h)).mp
        ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp he')
      rw [(SystemState.getEndpoint?_eq_some_iff _ _ _).mpr this] at he; cases he

/-- The timeout handler's resolution reads threads and endpoints alone. -/
theorem resolveTimeoutHandler {st st' : SystemState} (h : objectsAgreeOffSchedContexts st' st)
    (tid : SeLe4n.ThreadId) :
    _root_.SeLe4n.Kernel.resolveTimeoutHandler st' tid =
      _root_.SeLe4n.Kernel.resolveTimeoutHandler st tid := by
  unfold _root_.SeLe4n.Kernel.resolveTimeoutHandler
  simp only [h.getTcb?, h.getEndpoint?]

end objectsAgreeOffSchedContexts

/-- **The charge writes scheduling contexts alone.** -/
theorem timeoutChargeState_agreeOffSchedContexts (st : SystemState) (c : CoreId)
    (scId : SchedContextId) (hInv : st.objects.invExt) :
    objectsAgreeOffSchedContexts (timeoutChargeState st c scId) st := by
  unfold timeoutChargeState
  split
  · exact .refl _
  · rename_i sc hSc
    exact (objectsAgreeOffSchedContexts.of_releaseLinks (replenishOnCore_agree _ c scId)).trans
      (objectsAgreeOffSchedContexts.rewriteObject_schedContext hSc _ hInv)

/-- ...and no core's current slot. -/
theorem timeoutChargeState_currentOnCore (st : SystemState) (c d : CoreId)
    (scId : SchedContextId) :
    (timeoutChargeState st c scId).scheduler.currentOnCore d = st.scheduler.currentOnCore d := by
  unfold timeoutChargeState
  split
  · rfl
  · rw [replenishOnCore_currentOnCore]; rfl

/-- ...and keeps the object store's invariant. -/
theorem timeoutChargeState_objects_invExt (st : SystemState) (c : CoreId)
    (scId : SchedContextId) (hInv : st.objects.invExt) :
    (timeoutChargeState st c scId).objects.invExt := by
  unfold timeoutChargeState
  split
  · exact hInv
  · exact SystemState.releasePlace_objects_invExt _ _ _
      (SystemState.rewriteObject_preserves_objects_invExt _ _ _ _ hInv)

end SeLe4n.Kernel
