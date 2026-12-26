/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.Invariant.SchedLinkFrame
import SeLe4n.Kernel.IPC.Invariant.FinaliseRetirable
import SeLe4n.Kernel.IPC.Invariant.CancelAllReachability
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.Capability

/-!
# A thread's finalisation keeps every finalised thread finalised

WS-SX SX53.3 part 2: the delete loop's restarts end because each run that
stops has deleted a slot or finalised a thread, and nothing it does undoes a
finalisation.  This module proves the second half for a thread's finalisation
(`finaliseThread`): every thread the zombie loop reads as finalised
(`zombieThreadFinalised`) before it is still finalised after it.

* **A thread quiescent on its links stays so** (`quiescentThreadsKept`).  Each
  step of the finalisation writes the thread it acts on, which is not quiescent
  (each step's own guard says so), and threads some object names, which no
  quiescent thread is (`threadLinksQuiescent.namedByNone`); every other thread
  keeps what quiescence reads (`quiescentKeptOff`).  The yield steps clear a
  yield link and write nothing else quiescence reads, so they keep it outright.
* **No core takes a new hold** (`threadHoldsShrink`): the steps clear a core's
  current thread, FP/SIMD owner and resident, and set none.

Each half is derived per step from the finalisation's step predicates
(`finaliseThread_closed`), with the invariants each step reads carried along
(`finaliseStepInvariant`, the run-queue stage, `schedContextLinkInvariant`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId numCores)

-- ============================================================================
-- §1  What quiescence reads, and the frames over it
-- ============================================================================

/-- **What the finalised test reads of a thread's own record**: whether it is
quiescent on its links, and its id. -/
def _root_.SeLe4n.Model.TCB.quiescentView (t : TCB) : Bool × SeLe4n.ThreadId := (threadLinksQuiescent t, t.tid)

/-- **Some object of `s` names the thread `y`** (`objectNamesThread`). -/
def threadNamedAt (s : SystemState) (y : SeLe4n.ThreadId) : Prop :=
  ∃ (k : SeLe4n.ObjId) (o : KernelObject), s.objects[k]? = some o ∧
    objectNamesThread o y.word = true

/-- **Every thread off `E` keeps what quiescence reads**, and holds a TCB exactly
where it did. -/
def quiescentKeptOff (E : SeLe4n.ThreadId → Prop) (s s' : SystemState) : Prop :=
  ∀ y : SeLe4n.ThreadId, ¬ E y →
    (s'.getTcb? y).map TCB.quiescentView = (s.getTcb? y).map TCB.quiescentView

/-- **Every thread quiescent on its links stays so, under its own id.** -/
def quiescentThreadsKept (s s' : SystemState) : Prop :=
  ∀ (y : SeLe4n.ThreadId) (t : TCB), s.getTcb? y = some t → threadLinksQuiescent t = true →
    ∃ t', s'.getTcb? y = some t' ∧ t'.tid = t.tid ∧ threadLinksQuiescent t' = true

/-- **No core takes a hold on a thread it did not hold**: current, FP/SIMD
owner or resident. -/
def threadHoldsShrink (s s' : SystemState) : Prop :=
  ∀ tid : SeLe4n.ThreadId, threadHeldOnSomeCore s' tid = true → threadHeldOnSomeCore s tid = true

namespace quiescentKeptOff

variable {E : SeLe4n.ThreadId → Prop}

theorem refl (s : SystemState) : quiescentKeptOff E s s := fun _ _ => rfl

theorem trans {a b c : SystemState} (h₁ : quiescentKeptOff E a b) (h₂ : quiescentKeptOff E b c) :
    quiescentKeptOff E a c := fun y hy => (h₂ y hy).trans (h₁ y hy)

/-- A step keeping the view of every thread keeps it off any set. -/
theorem of_proj {a b : SystemState} (h : tcbProjKept TCB.quiescentView b a) :
    quiescentKeptOff E a b := fun y _ => h y

theorem of_objects {a b : SystemState} (h : b.objects = a.objects) : quiescentKeptOff E a b :=
  of_proj (tcbProjKept.of_objects h)

/-- A write of a thread in `E` keeps every other thread. -/
theorem updateTcb (s : SystemState) (w : SeLe4n.ThreadId) (f : TCB → TCB)
    (hInv : s.objects.invExt) (hw : E w) : quiescentKeptOff E s (s.updateTcb w f) := by
  intro y hy
  have hne : w.toObjId ≠ y.toObjId := fun h => by
    rw [SeLe4n.ThreadId.toObjId_injective w y h] at hw; exact hy hw
  rw [SystemState.updateTcb_getTcb?_ne s w f hInv y hne]

end quiescentKeptOff

namespace quiescentThreadsKept

theorem refl (s : SystemState) : quiescentThreadsKept s s := fun _ t h q => ⟨t, h, rfl, q⟩

theorem trans {a b c : SystemState} (h₁ : quiescentThreadsKept a b) (h₂ : quiescentThreadsKept b c) :
    quiescentThreadsKept a c := fun y t h q => by
  obtain ⟨m, hm, im, qm⟩ := h₁ y t h q
  obtain ⟨n, hn, i_n, qn⟩ := h₂ y m hm qm
  exact ⟨n, hn, i_n.trans im, qn⟩

/-- A view kept off no thread keeps every quiescent thread. -/
theorem of_off {a b : SystemState} (h : quiescentKeptOff (fun _ => False) a b) :
    quiescentThreadsKept a b := fun y t ht q => by
  have e := h y id
  rw [ht] at e
  cases hb : b.getTcb? y with
  | none => rw [hb] at e; cases e
  | some t' =>
    rw [hb] at e
    simp only [Option.map_some, Option.some.injEq, TCB.quiescentView, Prod.mk.injEq] at e
    exact ⟨t', rfl, e.2, e.1.trans q⟩

/-- A step keeping every thread off `E` keeps every quiescent thread when no
quiescent thread is in `E`. -/
theorem of_keptOff {a b : SystemState} {E : SeLe4n.ThreadId → Prop}
    (h : quiescentKeptOff E a b)
    (hE : ∀ y t, a.getTcb? y = some t → threadLinksQuiescent t = true → ¬ E y) :
    quiescentThreadsKept a b := fun y t ht q => by
  have e := h y (hE y t ht q)
  rw [ht] at e
  cases hb : b.getTcb? y with
  | none => rw [hb] at e; cases e
  | some t' =>
    rw [hb] at e
    simp only [Option.map_some, Option.some.injEq, TCB.quiescentView, Prod.mk.injEq] at e
    exact ⟨t', rfl, e.2, e.1.trans q⟩

/-- **A step keeping the view off its own thread and the threads some object
names keeps every quiescent thread**, on a reachable state with the binding
pair, when its own thread is not quiescent: no object names a quiescent thread
(`threadLinksQuiescent.namedByNone`). -/
theorem of_named {a b : SystemState} {w : SeLe4n.ThreadId} (hR : ipcReachable a)
    (hBind : schedContextBindingConsistent a)
    (h : quiescentKeptOff (fun y => y = w ∨ threadNamedAt a y) a b)
    (hw : ∀ u, a.getTcb? w = some u → threadLinksQuiescent u = false) :
    quiescentThreadsKept a b := of_keptOff h fun y t ht q => by
  rintro (e | ⟨k, o, hk, hn⟩)
  · subst e; rw [hw t ht] at q; cases q
  · have hT : a.objects[y.toObjId]? = some (.tcb t) := (SystemState.getTcb?_eq_some_iff _ _ _).mp ht
    have e := threadLinksQuiescent.namedByNone hR hBind hT q hk
    exact absurd hn (by rw [show y.word = y.toObjId.word from rfl, e]; decide)

end quiescentThreadsKept

namespace threadHoldsShrink

theorem refl (s : SystemState) : threadHoldsShrink s s := fun _ h => h

theorem trans {a b c : SystemState} (h₁ : threadHoldsShrink a b) (h₂ : threadHoldsShrink b c) :
    threadHoldsShrink a c := fun t h => h₁ t (h₂ t h)

end threadHoldsShrink

namespace threadHoldsShrink

/-- **No core's current thread, FP/SIMD owner or resident is set** but to one it
held before: the holds shrink. -/
theorem of_parts {s s' : SystemState}
    (hC : ∀ c t, s'.scheduler.currentOnCore c = some t → s.scheduler.currentOnCore c = some t)
    (hF : ∀ c t, s'.machine.fpOwnerOnCore c = some t → s.machine.fpOwnerOnCore c = some t)
    (hR : ∀ c t, s'.machine.residentOnCore c = some t → s.machine.residentOnCore c = some t) :
    threadHoldsShrink s s' := fun tid h => by
  unfold threadHeldOnSomeCore threadCurrentOnSomeCore MachineState.fpOwnedOnSomeCore
    MachineState.residentOnSomeCore at h ⊢
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h ⊢
  rcases h with (⟨c, hc, e⟩ | ⟨c, hc, e⟩) | ⟨c, hc, e⟩
  · exact Or.inl (Or.inl ⟨c, hc, hC c tid e⟩)
  · exact Or.inl (Or.inr ⟨c, hc, hF c tid e⟩)
  · exact Or.inr ⟨c, hc, hR c tid e⟩

/-- A step keeping the scheduler's current slots and the machine keeps every
hold. -/
theorem of_eq {s s' : SystemState}
    (hC : ∀ c, s'.scheduler.currentOnCore c = s.scheduler.currentOnCore c)
    (hM : s'.machine = s.machine) : threadHoldsShrink s s' :=
  of_parts (fun c _ h => (hC c) ▸ h) (fun _ _ h => hM ▸ h) (fun _ _ h => hM ▸ h)

/-- **The release lets go of a thread's holds and takes none.** -/
theorem releaseCores (s : SystemState) (t : SeLe4n.ThreadId) :
    threadHoldsShrink s (finaliseThreadReleaseCores s t) := by
  refine of_parts (fun c _ h => by rwa [finaliseThreadReleaseCores_scheduler] at h)
    (fun c u h => ?_) (fun c u h => ?_)
  · unfold finaliseThreadReleaseCores at h; dsimp only at h
    unfold MachineState.releaseThread at h
    rw [MachineState.releaseThreadOnCores_fpOwnerOnCore] at h
    split at h
    · cases h
    · exact h
  · unfold finaliseThreadReleaseCores at h; dsimp only at h
    unfold MachineState.releaseThread at h
    rw [MachineState.releaseThreadOnCores_residentOnCore] at h
    split at h
    · cases h
    · exact h

end threadHoldsShrink

-- ============================================================================
-- §2  The steps that write no quiescent field: the release and the yield
-- ============================================================================

/-- **The release keeps every quiescent thread**: it writes no object. -/
theorem quiescentThreadsKept.releaseCores (s : SystemState) (t : SeLe4n.ThreadId) :
    quiescentThreadsKept s (finaliseThreadReleaseCores s t) :=
  .of_off (.of_objects (finaliseThreadReleaseCores_objects s t))

/-- **A write of the yield fields alone that sets no yield link keeps every
quiescent thread**: every thread keeps every field but its yield link and its
return registers, and its yield link is cleared or kept. -/
theorem quiescentThreadsKept.of_yieldWrites {s s' : SystemState}
    (hA : SystemState.objectsAgreeOffYield s' s) (hU : YieldToCodesUnset s' s) :
    quiescentThreadsKept s s' := fun y t ht q => by
  have e := hA.getTcb?_map TCB.withoutYieldWrites (fun _ => rfl) y
  rw [ht] at e
  cases hb : s'.getTcb? y with
  | none => rw [hb] at e; cases e
  | some t' =>
    rw [hb] at e
    simp only [Option.map_some, Option.some.injEq] at e
    have hq0 : t.yieldToCode = 0 := (threadLinksQuiescent_codes q).2.2.2.2.2.2.2.2.2.2.2.2
    have h0 : t'.yieldToCode = 0 := by
      have hk := hU.zero (k := y.toObjId) (fun h => h) (by
        rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp ht]; exact hq0)
      rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp hb] at hk; exact hk
    refine ⟨t', rfl, (by have k := congrArg TCB.tid e; exact k), ?_⟩
    rw [threadLinksQuiescent_eq_withoutYieldWrites h0, e, ← threadLinksQuiescent_eq_withoutYieldWrites hq0]
    exact q

theorem quiescentThreadsKept.cancelYieldTo (s : SystemState) (t : SeLe4n.ThreadId)
    (hInv : s.objects.invExt) : quiescentThreadsKept s (cancelYieldTo s t) :=
  .of_yieldWrites (SystemState.cancelYieldTo_objectsAgreeOffYield s t hInv)
    (SystemState.cancelYieldTo_yieldToCodesUnset s t hInv)

theorem quiescentThreadsKept.completeYieldFrom (s : SystemState) (c : SeLe4n.SchedContextId)
    (hInv : s.objects.invExt) : quiescentThreadsKept s (completeYieldFrom s c) :=
  .of_yieldWrites (SystemState.completeYieldFrom_objectsAgreeOffYield s c hInv)
    (SystemState.completeYieldFrom_yieldToCodesUnset s c hInv)

theorem threadHoldsShrink.cancelYieldTo (s : SystemState) (t : SeLe4n.ThreadId) :
    threadHoldsShrink s (cancelYieldTo s t) :=
  .of_eq (fun c => by rw [SystemState.cancelYieldTo_scheduler])
    (SystemState.cancelYieldTo_machine s t)

theorem threadHoldsShrink.completeYieldFrom (s : SystemState) (c : SeLe4n.SchedContextId) :
    threadHoldsShrink s (completeYieldFrom s c) :=
  .of_eq (fun _ => by rw [SystemState.completeYieldFrom_scheduler])
    (by rw [SystemState.completeYieldFrom_eq_objects])

-- ============================================================================
-- §3  The steps that write their own thread alone, or run links besides
-- ============================================================================

/-- A thread with its bound-notification code set is not quiescent. -/
theorem threadLinksQuiescent_false_of_boundNotification {u : TCB}
    (h : u.boundNotificationCode ≠ 0) : threadLinksQuiescent u = false := by
  cases q : threadLinksQuiescent u
  · rfl
  · exact absurd (threadLinksQuiescent_codes q).2.2.2.2.2.2.2.2.1 h

/-- A thread with its IPC state word set is not quiescent. -/
theorem threadLinksQuiescent_false_of_ipcStateCode {u : TCB}
    (h : u.ipcStateCode ≠ 0) : threadLinksQuiescent u = false := by
  cases q : threadLinksQuiescent u
  · rfl
  · exact absurd (threadLinksQuiescent_codes q).2.1 h

/-- A thread bound to a scheduling context is not quiescent. -/
theorem threadLinksQuiescent_false_of_scBinding {u : TCB}
    (h : u.scBindingScCode ≠ 0) : threadLinksQuiescent u = false := by
  cases q : threadLinksQuiescent u
  · rfl
  · exact absurd (threadLinksQuiescent_codes q).2.2.2.2.2.2.1 h

/-- A thread not suspended, or holding a message, is not quiescent. -/
theorem threadLinksQuiescent_false_of_active {u : TCB}
    (h : u.threadState ≠ .Inactive ∨ u.pendingMessage.isSome = true) :
    threadLinksQuiescent u = false := by
  cases q : threadLinksQuiescent u
  · rfl
  · obtain ⟨h1, -, h4, -⟩ := threadLinksQuiescent_codes q
    rcases h with h | h
    · exact absurd h1 h
    · rw [h4] at h; cases h

namespace quiescentThreadsKept

/-- **A step keeping the view off its own thread keeps every quiescent thread**
when its own thread is not quiescent. -/
theorem of_self {a b : SystemState} {w : SeLe4n.ThreadId}
    (h : quiescentKeptOff (· = w) a b)
    (hw : ∀ u, a.getTcb? w = some u → threadLinksQuiescent u = false) :
    quiescentThreadsKept a b := fun y t ht q => by
  have hOff : ¬ y = w := fun e => by subst e; rw [hw t ht] at q; cases q
  have e := h y hOff
  rw [ht] at e
  cases hb : b.getTcb? y with
  | none => rw [hb] at e; cases e
  | some t' =>
    rw [hb] at e
    simp only [Option.map_some, Option.some.injEq, TCB.quiescentView, Prod.mk.injEq] at e
    exact ⟨t', rfl, e.2, e.1.trans q⟩

end quiescentThreadsKept

namespace quiescentKeptOff

variable {E : SeLe4n.ThreadId → Prop}

/-- An object update that leaves every TCB a TCB as it is keeps every thread. -/
theorem modifyObject (s : SystemState) (k : SeLe4n.ObjId) {f : KernelObject → KernelObject}
    (hInv : s.objects.invExt) (hT : ∀ t, f (.tcb t) = .tcb t)
    (hN : ∀ o, (∀ t, o ≠ .tcb t) → ∀ t, f o ≠ .tcb t) : quiescentKeptOff E s (s.modifyObject k f) :=
  of_proj (tcbProjKept.modifyObject s k hInv hT hN)

/-- An in-place write of a thread in `E` keeps every other thread. -/
theorem mapTcbInPlace (s : SystemState) (w : SeLe4n.ThreadId) (f : TCB → TCB) (hw : E w) :
    quiescentKeptOff E s (s.mapTcbInPlace w f) := fun y hy => by
  have hne : w.toObjId ≠ y.toObjId := fun h => by
    rw [SeLe4n.ThreadId.toObjId_injective w y h] at hw; exact hy hw
  rw [SystemState.mapTcbInPlace_getTcb?_ne s w f y hne]

/-- A write by code of what quiescence does not read keeps every thread. -/
theorem updateTcbAtCode (s : SystemState) (k : UInt64) (f : TCB → TCB)
    (hf : ∀ u, (f u).quiescentView = u.quiescentView) :
    quiescentKeptOff E s (s.updateTcbAtCode k f) := by
  unfold SystemState.updateTcbAtCode
  split
  · exact refl s
  · exact of_proj (tcbProjKept.mapTcbInPlace s _ hf)

/-- A write by code of a queued thread keeps every thread when the write
keeps what quiescence reads of a queued thread. -/
theorem updateTcbAtCode_queued (s : SystemState) (k : UInt64) (f : TCB → TCB)
    (hq : ∀ x, k ≠ 0 → s.objects[(LinkedQueue.decode k).toObjId]? = some (.tcb x) →
      x.runCoreCode < SeLe4n.Kernel.Concurrency.numCores)
    (hf : ∀ u, u.runCoreCode < SeLe4n.Kernel.Concurrency.numCores →
      (f u).quiescentView = u.quiescentView) :
    quiescentKeptOff E s (s.updateTcbAtCode k f) := by
  unfold SystemState.updateTcbAtCode
  split
  · exact refl s
  · rename_i hk
    intro y _
    by_cases hy : (LinkedQueue.decode k).toObjId = y.toObjId
    · rw [← SeLe4n.ThreadId.toObjId_injective _ _ hy, SystemState.mapTcbInPlace_getTcb?_self,
        Option.map_map]
      cases hu : s.getTcb? (LinkedQueue.decode k) with
      | none => rfl
      | some u =>
        exact congrArg some
          (hf u (hq u hk ((SystemState.getTcb?_eq_some_iff _ _ _).mp hu)))
    · rw [SystemState.mapTcbInPlace_getTcb?_ne _ _ _ _ hy]

/-- A queued thread is not quiescent. -/
theorem _root_.SeLe4n.Kernel.threadLinksQuiescent_false_of_queued {u : TCB}
    (h : u.runCoreCode < SeLe4n.Kernel.Concurrency.numCores) : threadLinksQuiescent u = false := by
  cases q : threadLinksQuiescent u
  · rfl
  · exact absurd (threadLinksQuiescent_codes q).2.2.2.2.2.1 (Nat.ne_of_lt h)

/-- **The run unlink keeps every thread but the one it unlinks**: it writes its
queued neighbours' run links, and a queued thread is not quiescent before or
after. -/
theorem runUnlinkLinks (s : SystemState) (t : SeLe4n.ThreadId) (pv nx : UInt64) (ht : E t)
    (hP : ∀ x, pv ≠ 0 → s.objects[(LinkedQueue.decode pv).toObjId]? = some (.tcb x) →
      x.runCoreCode < SeLe4n.Kernel.Concurrency.numCores)
    (hN : ∀ x, nx ≠ 0 → s.objects[(LinkedQueue.decode nx).toObjId]? = some (.tcb x) →
      x.runCoreCode < SeLe4n.Kernel.Concurrency.numCores) :
    quiescentKeptOff E s (s.runUnlinkLinks t pv nx) := by
  unfold SystemState.runUnlinkLinks
  have hView : ∀ (g : TCB → TCB), (∀ u, (g u).runCoreCode = u.runCoreCode) →
      (∀ u, (g u).tid = u.tid) → ∀ u, u.runCoreCode < SeLe4n.Kernel.Concurrency.numCores →
      (g u).quiescentView = u.quiescentView := fun g hc ht u hu => by
    unfold TCB.quiescentView
    rw [threadLinksQuiescent_false_of_queued hu,
      threadLinksQuiescent_false_of_queued (by rw [hc]; exact hu), ht]
  have k1 := updateTcbAtCode_queued (E := E) s pv (fun y => { y with waitNextWord := nx.toUInt32 })
    hP (hView _ (fun _ => rfl) (fun _ => rfl))
  have k2 := updateTcbAtCode_queued (E := E)
    (s.updateTcbAtCode pv (fun y => { y with waitNextWord := nx.toUInt32 }))
    nx (fun y => { y with waitPrevWord := pv.toUInt32 })
    (fun x hk hx => SystemState.updateTcbAtCode_queued_at (fun y hy => hN y hk hy) hx)
    (hView _ (fun _ => rfl) (fun _ => rfl))
  exact (k1.trans k2).trans (mapTcbInPlace _ t _ ht)

/-- ...and so does the deschedule wherever the thread is placed. -/
theorem descheduleAtPlacement (s : SystemState) (t : SeLe4n.ThreadId) (ht : E t)
    (hRQ : s.runQueueRefined) :
    quiescentKeptOff E s (SeLe4n.Kernel.descheduleAtPlacement s t) := by
  unfold SeLe4n.Kernel.descheduleAtPlacement descheduleAt
  split
  · rename_i c _
    have hO : (removeRunnableOnCore s t c).objects = (s.runRemoveOnCore c t).objects := rfl
    intro y hy
    rw [SystemState.getTcb?_frame hO]
    have hR := SystemState.runRemoveOnCore_objects s c t
    by_cases hq : (s.runLinkOn c t).queued = true
    · rw [ite_eq_left hq] at hR
      rw [SystemState.getTcb?_frame hR]
      have hRc := hRQ c
      have hc : (s.scheduler.runQueueOnCore c).contains t = true := by
        rw [← hRc.contains]; exact hq
      exact runUnlinkLinks s t _ _ ht
        (fun x hk hx => hRc.queued_at (hRc.contains_of_neighbour hc (SystemState.decode_val_ne_zero hk)
          (.inl rfl)) x hx)
        (fun x hk hx => hRc.queued_at (hRc.contains_of_neighbour hc (SystemState.decode_val_ne_zero hk)
          (.inr rfl)) x hx) y hy
    · rw [ite_eq_right hq] at hR
      rw [SystemState.getTcb?_frame hR]
  · exact refl s

end quiescentKeptOff

/-- The holds of a step writing the objects alone. -/
theorem threadHoldsShrink.of_objects_only {s s' : SystemState}
    (hS : s'.scheduler = s.scheduler) (hM : s'.machine = s.machine) : threadHoldsShrink s s' :=
  .of_eq (fun _ => by rw [hS]) hM

/-- **The deschedule clears a core's current slot or keeps it**, and writes no
hold record. -/
theorem threadHoldsShrink.descheduleAtPlacement (s : SystemState) (t : SeLe4n.ThreadId) :
    threadHoldsShrink s (SeLe4n.Kernel.descheduleAtPlacement s t) := by
  unfold SeLe4n.Kernel.descheduleAtPlacement descheduleAt
  split
  · rename_i c _
    refine .of_parts (fun d u h => ?_) (fun _ _ h => by rwa [removeRunnableOnCore_machine_eq] at h)
      (fun _ _ h => by rwa [removeRunnableOnCore_machine_eq] at h)
    unfold removeRunnableOnCore at h
    rw [SystemState.runDescheduleOnCore_currentOnCore] at h
    split at h
    · cases h
    · exact h
  · exact .refl s

/-- **The notification unbind keeps every quiescent thread**: it writes the
thread it unbinds, which is bound and so not quiescent, and a notification. -/
theorem quiescentThreadsKept.unbindStep (s : SystemState) (n : SeLe4n.ObjId) (t : SeLe4n.ThreadId)
    (hInv : s.objects.invExt) (hIn : unbindNotificationInPlace s t = true) :
    quiescentThreadsKept s (storeUnbindNotification s t n) := by
  have h0 : boundNotificationCodeOf s t ≠ 0 := by
    unfold unbindNotificationInPlace at hIn
    simp only [Bool.and_eq_true, bne_iff_ne] at hIn
    exact hIn.1.1.1.1.2
  refine .of_self (w := t) ?_ (fun u hu => threadLinksQuiescent_false_of_boundNotification ?_)
  · unfold storeUnbindNotification
    exact (quiescentKeptOff.updateTcb (E := (· = t)) s t _ hInv rfl).trans
      (quiescentKeptOff.modifyObject _ n (f := mapNotificationObject fun n => { n with boundTCBCode := 0 })
        (SystemState.updateTcb_preserves_objects_invExt _ _ _ hInv) (fun _ => rfl) (fun o ho t' => by
          cases o with
          | tcb w => exact (ho w rfl).elim
          | notification _ => intro hc; cases hc
          | _ => exact ho t'))
  · simp only [boundNotificationCodeOf, hu] at h0; omega

theorem threadHoldsShrink.unbindStep (s : SystemState) (n : SeLe4n.ObjId) (t : SeLe4n.ThreadId) :
    threadHoldsShrink s (storeUnbindNotification s t n) :=
  .of_objects_only (by unfold storeUnbindNotification SystemState.modifyObject; exact
    SystemState.updateTcb_scheduler s t _)
    (by unfold storeUnbindNotification SystemState.modifyObject; exact SystemState.updateTcb_machine s t _)

/-- **The suspend keeps every quiescent thread**: it deschedules and marks the
thread it suspends, which is active or holds a message, and writes its run
neighbours' run links. -/
theorem quiescentThreadsKept.suspendStep (s : SystemState) (t : SeLe4n.ThreadId) (tcb : TCB)
    (hInv : s.objects.invExt) (hT : s.getTcb? t = some tcb)
    (hS : tcb.threadState ≠ .Inactive ∨ tcb.pendingMessage.isSome = true)
    (hRQ : s.runQueueRefined) :
    quiescentThreadsKept s ((descheduleAtPlacement s t).updateTcb t finalisedSuspendMark) := by
  refine .of_self (w := t) ((quiescentKeptOff.descheduleAtPlacement (E := (· = t)) s t rfl hRQ).trans
    (quiescentKeptOff.updateTcb (E := (· = t)) _ t finalisedSuspendMark
      (descheduleAtPlacement_preserves_objects_invExt s t hInv) rfl))
    (fun u hu => ?_)
  rw [hT] at hu; cases hu
  exact threadLinksQuiescent_false_of_active hS

theorem threadHoldsShrink.suspendStep (s : SystemState) (t : SeLe4n.ThreadId) :
    threadHoldsShrink s ((SeLe4n.Kernel.descheduleAtPlacement s t).updateTcb t finalisedSuspendMark) :=
  (threadHoldsShrink.descheduleAtPlacement s t).trans
    (.of_objects_only (SystemState.updateTcb_scheduler _ t _) (SystemState.updateTcb_machine _ t _))

-- ============================================================================
-- §4  The endpoint cancel: the thread and its queue neighbours
-- ============================================================================

/-- The ring side a removal names is the endpoint's ring word: the removal
checked the side has a waiter. -/
theorem headCodeOf_of_queueRemoveInPlace {st : SystemState} {e : SeLe4n.ObjId} {q : Bool}
    {t : SeLe4n.ThreadId} {ep : Endpoint} {tcb : TCB}
    (h : queueRemoveInPlace st e q t ep tcb = true) : ep.headCodeOf q = ep.waitHeadCode := by
  have h0 : ep.headCodeOf q ≠ 0 := by
    simp only [queueRemoveInPlace, Bool.and_eq_true, bne_iff_ne] at h
    exact h.1.2
  unfold Endpoint.headCodeOf at h0 ⊢
  by_cases hr : (ep.receiversWait == q) = true
  · rw [ite_eq_left hr]
  · rw [ite_eq_right hr] at h0; exact absurd rfl h0

/-- **The endpoint-queue removal keeps every thread not waiting on the
endpoint**: the endpoint is no thread, and the ring's rewrite touches only the
ring's members (`removeLinks_get_of_not_waiter`). -/
theorem quiescentKeptOff.storeQueueRemove (s : SystemState) (e : SeLe4n.ObjId) (q : Bool)
    (t : SeLe4n.ThreadId) (ep : Endpoint) (tcb : TCB) (hInv : s.objects.invExt)
    (hW : waitRingsConsistent s) (hE : s.objects[e]? = some (.endpoint ep))
    (hT : s.getTcb? t = some tcb) (hC : endpointBlockedCancellable s e q t ep tcb = true) :
    quiescentKeptOff (fun y => ∃ u, s.getTcb? y = some u ∧ u.ipcState.ringWait? = some e) s
      (SeLe4n.Kernel.storeQueueRemove s e q t ep) := by
  obtain ⟨hB, -, hIP⟩ := endpointBlockedCancellable_parts hC
  obtain ⟨r, hr⟩ := hW.2.2.2.1 e ep hE
  have htq := hr.mem_of_waits ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT)
    (ringWait?_of_blockedOnQueueSide hB)
  have hPop : ∀ (w : UInt64) (o : KernelObject), (∀ u, o ≠ .tcb u) → ∀ u, popEndpoint w o ≠ .tcb u := by
    intro w o ho u
    cases o with
    | tcb x => exact (ho x rfl).elim
    | endpoint _ => intro hc; cases hc
    | _ => exact ho u
  have hEk : ∀ u, s.objects[e]? ≠ some (.tcb u) := fun u h => by rw [hE] at h; cases h
  unfold SeLe4n.Kernel.storeQueueRemove
  rw [headCodeOf_of_queueRemoveInPlace hIP]
  generalize WaitRing.removeHead s.objects ep.waitHeadCode t.word = w
  have hr1 := waitRing.modifyObject_nonTcb (f := popEndpoint w) hr hInv (hPop w) hEk
  refine (quiescentKeptOff.modifyObject (E := fun y => ∃ u, s.getTcb? y = some u ∧
      u.ipcState.ringWait? = some e) s e hInv (fun _ => rfl) (hPop w)).trans fun y hy => ?_
  have e1 := removeLinks_get_of_not_waiter hr1 htq y.toObjId fun u hu hb => hy ⟨u, by
    rw [modifyObject_objects_getElem hInv] at hu
    split at hu
    · rw [hE] at hu; cases hu
    · exact (SystemState.getTcb?_eq_some_iff _ _ _).mpr hu, hb⟩
  unfold SystemState.getTcb?
  show (match (WaitRing.removeLinks (s.modifyObject e (popEndpoint w)).objects ep.waitHeadCode
      t.word)[y.toObjId]? with
    | some (.tcb t) => some t | _ => none).map _ = _
  rw [e1]; rfl

/-- **The endpoint cancel keeps every quiescent thread**: it writes the thread
it cancels and the other members of its ring, every one of them blocked on the
endpoint and so not quiescent. -/
theorem quiescentThreadsKept.endpointCancelStep (s : SystemState) (e : SeLe4n.ObjId) (q : Bool)
    (t : SeLe4n.ThreadId) (ep : Endpoint) (tcb : TCB) (hR : ipcReachable s)
    (hE : s.objects[e]? = some (.endpoint ep)) (hT : s.getTcb? t = some tcb)
    (hC : endpointBlockedCancellable s e q t ep tcb = true) :
    quiescentThreadsKept s (storeEndpointBlockedCancelled s e q t ep) := by
  have hW := ringWait?_of_blockedOnQueueSide (endpointBlockedCancellable_parts hC).1
  refine .of_keptOff (E := fun y => ∃ u, s.getTcb? y = some u ∧
    u.ipcState.ringWait? = some e) ?_ fun y u hu qq ⟨u', hu', hb⟩ => ?_
  · unfold storeEndpointBlockedCancelled
    exact (quiescentKeptOff.storeQueueRemove s e q t ep tcb hR.objects_invExt
      hR.waitRingsConsistent hE hT hC).trans
      (quiescentKeptOff.updateTcb _ t _
        (FinaliseFrame.storeQueueRemove s e q t ep hR.objects_invExt).invExt ⟨tcb, hT, hW⟩)
  · rw [hu] at hu'; cases hu'
    have hq : threadLinksQuiescent u = false := by
      cases hq : threadLinksQuiescent u
      · rfl
      · have h0 := threadLinksQuiescent_ipcState hq
        rw [h0] at hb; cases hb
    rw [hq] at qq; cases qq

-- ============================================================================
-- §5  The notification cancel: the thread and its queue neighbours
-- ============================================================================

/-- A thread not ready in IPC is not quiescent. -/
theorem threadLinksQuiescent_false_of_ipcState {u : TCB} (h : u.ipcState ≠ .ready) :
    threadLinksQuiescent u = false := by
  cases hq : threadLinksQuiescent u
  · rfl
  · exact absurd (threadLinksQuiescent_ipcState hq) h

namespace quiescentKeptOff

variable {E : SeLe4n.ThreadId → Prop}

/-- An in-place rewrite of an object that is no thread keeps every thread. -/
theorem rewriteObject (s : SystemState) (k : SeLe4n.ObjId) (new : KernelObject)
    (h : s.rewriteAdmissible k new) (hInv : s.objects.invExt) (hNew : ∀ u, new ≠ .tcb u) :
    quiescentKeptOff E s (s.rewriteObject k new h) := fun y _ => by
  by_cases hk : k = y.toObjId
  · subst hk
    obtain ⟨old, hOld, hTy, -⟩ := id h
    have e1 : (s.rewriteObject y.toObjId new h).getTcb? y = none := by
      unfold SystemState.getTcb?
      rw [SystemState.rewriteObject_objects_self _ _ _ _ hInv]
      cases new with
      | tcb u => exact absurd rfl (hNew u)
      | _ => rfl
    have e2 : s.getTcb? y = none := by
      unfold SystemState.getTcb?
      rw [hOld]
      cases old with
      | tcb u =>
        cases new with
        | tcb w => exact absurd rfl (hNew w)
        | _ => simp [KernelObject.objectType] at hTy
      | _ => rfl
    rw [e1, e2]
  · rw [SystemState.rewriteObject_getTcb?_ne _ _ _ _ hInv y hk]

end quiescentKeptOff

/-- **The removal from a notification's ring keeps every thread not blocked on
it**: the ring's rewrite touches only the ring's members
(`removeLinks_get_of_not_waiter`), and the notification is no thread. -/
theorem quiescentKeptOff.removeFromNotificationWaitQueue (s : SystemState) (t : SeLe4n.ThreadId)
    (tcb : TCB) (n : SeLe4n.ObjId) (hInv : s.objects.invExt)
    (hW : waitRingsConsistent s) (hT : s.getTcb? t = some tcb)
    (hIpc : tcb.ipcState = .blockedOnNotification n) :
    quiescentKeptOff (fun y => ∃ u, s.getTcb? y = some u ∧ u.ipcState.ringWait? = some n) s
      (SeLe4n.Kernel.removeFromNotificationWaitQueue s t) := by
  unfold SeLe4n.Kernel.removeFromNotificationWaitQueue
  rw [hT]
  dsimp only
  rw [hIpc]
  dsimp only
  split
  · next notif hNo _ =>
    obtain ⟨q, hq⟩ := hW.1 n notif ((SystemState.getNotification?_eq_some_iff _ _ _).mp hNo)
    have htq := hq.mem_of_blocked ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hIpc
    have hL : quiescentKeptOff (fun y => ∃ u, s.getTcb? y = some u ∧
        u.ipcState.ringWait? = some n) s
        { s with objects := WaitRing.removeLinks s.objects notif.waitHeadCode t.word } :=
      fun y hy => by
        have e := removeLinks_get_of_not_waiter hq htq y.toObjId fun u hu hb =>
          hy ⟨u, (SystemState.getTcb?_eq_some_iff _ _ _).mpr hu, hb⟩
        unfold SystemState.getTcb?
        show (match (WaitRing.removeLinks s.objects notif.waitHeadCode t.word)[y.toObjId]? with
          | some (.tcb t) => some t | _ => none).map _ = _
        rw [e]; rfl
    exact hL.trans (quiescentKeptOff.rewriteObject _ _ _ _
      ((WaitRing.LinkRewrite.removeLinks _ _ _).1 hInv) (fun u e => by cases e))
  · next => exact quiescentKeptOff.refl s

/-- **The notification cancel keeps every quiescent thread**: it writes the
thread it cancels and the other members of its ring, every one of them blocked
on the notification and so not quiescent. -/
theorem quiescentThreadsKept.notificationCancelStep (s : SystemState) (n : SeLe4n.ObjId)
    (t : SeLe4n.ThreadId) (tcb : TCB) (hR : ipcReachable s) (hT : s.getTcb? t = some tcb)
    (hIpc : tcb.ipcState = .blockedOnNotification n) :
    quiescentThreadsKept s (Lifecycle.Suspend.cancelIpcBlocking s t tcb) := by
  refine .of_keptOff (E := fun y => ∃ u, s.getTcb? y = some u ∧
    u.ipcState.ringWait? = some n) ?_ fun y u hu q ⟨u', hu', hb⟩ => ?_
  · unfold Lifecycle.Suspend.cancelIpcBlocking
    rw [hIpc]
    dsimp only
    unfold Lifecycle.Suspend.restoreToReadyCancelled Lifecycle.Suspend.restoreToReadyStaging
    exact (quiescentKeptOff.removeFromNotificationWaitQueue s t tcb n hR.objects_invExt
      hR.waitRingsConsistent hT hIpc).trans
      (quiescentKeptOff.updateTcb _ t _
        (removeFromNotificationWaitQueue_preserves_objects_invExt s t hR.objects_invExt)
        ⟨tcb, hT, by rw [hIpc]; rfl⟩)
  · rw [hu] at hu'; cases hu'
    rw [threadLinksQuiescent_false_of_ipcState (fun h => by rw [h] at hb; cases hb)] at q
    cases q

-- ============================================================================
-- §7  The cut: no thread's view moves
-- ============================================================================

/-- A thread holding a context on loan has its binding code set. -/
theorem TCB.scBindingScCode_ne_zero_of_donated {u : TCB} {c : SeLe4n.SchedContextId}
    {o : SeLe4n.ThreadId} (h : u.schedContextBinding = .donated c o) : u.scBindingScCode ≠ 0 := by
  intro e
  unfold TCB.schedContextBinding SchedContextBinding.ofCodes at h
  rw [e] at h
  cases h

/-- **The head cut keeps every thread's view**: it writes a reply, a context and,
when the context's holder holds it on loan, the holder's owner code; the holder
is bound, so not quiescent either side, and keeps its id. -/
theorem quiescentKeptOff.cutCancelledCallerHead {E : SeLe4n.ThreadId → Prop} (s : SystemState)
    (tcb : TCB) (hInv : s.objects.invExt) :
    quiescentKeptOff E s (Lifecycle.Suspend.cutCancelledCallerHead s tcb) :=
  (Lifecycle.Suspend.cutCancelledCallerHead_closed
    (fun s' => s'.objects.invExt ∧ quiescentKeptOff E s s')
    (fun a a1 rid r scId ⟨hI, hP⟩ _ hR hS => by
      have hI1 := storeObject_preserves_objects_invExt a _ _ _ hI hS
      refine ⟨SystemState.updateSchedContext_preserves_objects_invExt _ scId _ hI1, fun y hy => ?_⟩
      rw [SystemState.updateSchedContext_getTcb? _ _ _ hI1,
        storeObject_replyAt_getTcb?_eq a a1 rid r _ hR hI hS]
      exact hP y hy)
    (fun a _ holder ht _ ⟨hI, hP⟩ _ hHt hD => by
      refine ⟨by
        rw [markKeyChangeFrom_objects]
        exact SystemState.updateTcb_preserves_objects_invExt _ _ _ hI, fun y hy => ?_⟩
      rw [markKeyChangeFrom_getTcb?, ← hP y hy]
      by_cases e : holder = y
      · subst e
        rw [SystemState.updateTcb_getTcb?_self _ _ _ hI, hHt]
        have hB := TCB.scBindingScCode_ne_zero_of_donated hD
        simp only [Option.map_some, Option.some.injEq, TCB.quiescentView, Prod.mk.injEq, and_true]
        rw [threadLinksQuiescent_false_of_scBinding hB,
          threadLinksQuiescent_false_of_scBinding (u := { ht with scBindingOwnerCode := 0 }) hB]
      · rw [SystemState.updateTcb_getTcb?_ne _ _ _ hI y
          (fun h => e (SeLe4n.ThreadId.toObjId_injective _ _ h))])
    s tcb ⟨hInv, quiescentKeptOff.refl s⟩).2

/-- **The cut keeps every quiescent thread.** -/
theorem quiescentThreadsKept.cutStep (s : SystemState) (tcb : TCB) (hInv : s.objects.invExt) :
    quiescentThreadsKept s (Lifecycle.Suspend.cutCancelledCallerHead s tcb) :=
  .of_off (quiescentKeptOff.cutCancelledCallerHead s tcb hInv)

/-- **The cut takes no new hold**: it writes no core's current thread, and only
a key hook beside the objects. -/
theorem threadHoldsShrink.cutStep (s : SystemState) (tcb : TCB) :
    threadHoldsShrink s (Lifecycle.Suspend.cutCancelledCallerHead s tcb) := by
  have k := Lifecycle.Suspend.cutCancelledCallerHead_closed
    (fun s' => (∀ c, s'.scheduler.currentOnCore c = s.scheduler.currentOnCore c) ∧
      s'.machine = s.machine)
    (fun a a1 _ _ _ hP _ _ hS => by
      dsimp -failIfUnchanged only at hP ⊢
      rw [SystemState.updateSchedContext_scheduler, storeObject_scheduler_eq a a1 _ _ hS,
        SystemState.updateSchedContext_machine, storeObject_machine_eq _ _ _ _ hS]
      exact hP)
    (fun _ _ _ _ _ hP _ _ _ => by
      dsimp -failIfUnchanged only at hP ⊢
      refine ⟨fun c => ?_, ?_⟩
      · rw [markKeyChangeFrom_currentOnCore, SystemState.updateTcb_scheduler]; exact hP.1 c
      · rw [markKeyChangeFrom_machine, SystemState.updateTcb_machine]; exact hP.2)
    s tcb ⟨fun _ => rfl, rfl⟩
  exact .of_eq k.1 k.2

-- ============================================================================
-- §8  The context release: the bound thread alone
-- ============================================================================

/-- **The bound unbind keeps every thread's view but the thread it unbinds**: it
writes a context, the replenish queue and that thread. -/
theorem quiescentKeptOff.cancelBoundDonationOnCore (s s' : SystemState) (t : SeLe4n.ThreadId)
    (tcb : TCB) (hInv : s.objects.invExt)
    (h : SeLe4n.Kernel.cancelBoundDonationOnCore s t tcb = .ok s') :
    quiescentKeptOff (· = t) s s' := fun y hy => by
  unfold SeLe4n.Kernel.cancelBoundDonationOnCore at h
  split at h
  · rename_i scId _
    injection h with h
    subst h
    have hI1 := SystemState.updateSchedContext_preserves_objects_invExt s scId
      (fun sc => { sc with boundThreadCode := 0, isActive := false }) hInv
    rw [markKeyChangeFrom_getTcb?, SystemState.updateTcb_getTcb?_ne _ _ _
      (SchedContextOps.purgeReplenishment_objects_invExt _ scId hI1) y
      (fun e => hy (SeLe4n.ThreadId.toObjId_injective _ _ e).symm),
      SchedContextOps.purgeReplenishment_getTcb?, SystemState.updateSchedContext_getTcb? _ _ _ hInv]
  · cases h

/-- **The context release keeps every quiescent thread**: the thread it unbinds
is bound to the context, so not quiescent. -/
theorem quiescentThreadsKept.scReleaseStep (s s' : SystemState) (t : SeLe4n.ThreadId) (tcb : TCB)
    (x : SeLe4n.ObjId) (hInv : s.objects.invExt) (hT : s.getTcb? t = some tcb)
    (hB : SeLe4n.SchedContextId.linkIs tcb.scBindingScCode ⟨x.word⟩ = true)
    (h : cancelBoundDonationOnCore s t { tcb with scBindingOwnerCode := 0 } = .ok s') :
    quiescentThreadsKept s s' :=
  .of_self (quiescentKeptOff.cancelBoundDonationOnCore s s' t _ hInv h) (fun u hu => by
    rw [hT] at hu; cases hu
    exact threadLinksQuiescent_false_of_scBinding ((SeLe4n.SchedContextId.linkIs_iff _ _).mp hB).2)

/-- **The context release takes no new hold.** -/
theorem threadHoldsShrink.scReleaseStep (s s' : SystemState) (t : SeLe4n.ThreadId) (tcb : TCB)
    (h : cancelBoundDonationOnCore s t tcb = .ok s') : threadHoldsShrink s s' :=
  .of_eq (fun c => (cancelBoundDonationOnCore_runQueue_current_eq s s' t tcb c h).2)
    (cancelBoundDonationOnCore_machine_eq s s' t tcb h)

-- ============================================================================
-- §9  The reply step: the caller's cancel, the holder's deschedule, the revert
-- ============================================================================

namespace quiescentKeptOff

variable {E : SeLe4n.ThreadId → Prop}

/-- A step keeping every thread's record keeps every view. -/
theorem of_getTcb {a b : SystemState} (h : ∀ y, b.getTcb? y = a.getTcb? y) :
    quiescentKeptOff E a b := fun y _ => by rw [h y]

/-- **A donation pop keeping every thread off `E` keeps every view off `E`**: a
pop materialises and drops no thread (`donationPopFrame`), so a thread it keeps
where it was is all it can be. -/
theorem of_popFrame {a b : SystemState} (hF : donationPopFrame a b)
    (hW : ∀ y : SeLe4n.ThreadId, ¬ E y → ∀ t, a.objects[y.toObjId]? = some (.tcb t) →
      b.objects[y.toObjId]? = some (.tcb t)) : quiescentKeptOff E a b := fun y hy => by
  unfold SystemState.getTcb?
  cases hb : b.objects[y.toObjId]? with
  | some o =>
    cases o with
    | tcb t' =>
      obtain ⟨t, ha, -⟩ := hF.tcbBack _ t' hb
      rw [hW y hy t ha] at hb; cases hb
      rw [ha]
    | _ =>
      cases ha : a.objects[y.toObjId]? with
      | none => rfl
      | some o =>
        cases o with
        | tcb t => rw [hW y hy t ha] at hb; cases hb
        | _ => rfl
  | none =>
    cases ha : a.objects[y.toObjId]? with
    | none => rfl
    | some o =>
      cases o with
      | tcb t => rw [hW y hy t ha] at hb; cases hb
      | _ => rfl

end quiescentKeptOff

/-- The thread a context names as bound is named. -/
theorem threadNamedAt.of_boundThread {s : SystemState} {c : SeLe4n.SchedContextId}
    {sc : SchedContext} {h : SeLe4n.ThreadId} (hSc : s.getSchedContext? c = some sc)
    (hB : sc.boundThread = some h) : threadNamedAt s h := by
  have e : SeLe4n.ThreadId.ofLinkCode sc.boundThreadCode = some h := hB
  rw [SeLe4n.ThreadId.ofLinkCode_eq_some_iff] at e
  exact ⟨c.toObjId, .schedContext sc, (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hSc,
    by simp [objectNamesThread, e]⟩

/-- The holder a cancelled caller's donation names holds the context the frame
heads, so the context names it. -/
theorem threadNamedAt.of_cancelledCallerDonation {s : SystemState} {c : SeLe4n.ThreadId}
    {t : TCB} {scId : SeLe4n.SchedContextId} {h : SeLe4n.ThreadId}
    (hD : Lifecycle.Suspend.cancelledCallerDonation? s c t = some (scId, h)) : threadNamedAt s h := by
  obtain ⟨-, rid, -, -, hH⟩ := Lifecycle.Suspend.cancelledCallerDonation?_eq_some hD
  unfold replyFrameHeadHolder? at hH
  split at hH
  · cases hH
  · split at hH
    · cases hH
    · rename_i holder hB
      cases hH
      cases hSc : s.getSchedContext? scId with
      | none => rw [hSc] at hB; cases hB
      | some sc => rw [hSc] at hB; exact .of_boundThread hSc hB

/-- **The donation return to a cancelled caller keeps every thread's view but
the caller's and the holder's**, the holder named by the context it holds. -/
theorem quiescentKeptOff.returnDonationToCancelledCaller (s : SystemState) (c : SeLe4n.ThreadId)
    (t : TCB) (hInv : s.objects.invExt) :
    quiescentKeptOff (fun y => y = c ∨ threadNamedAt s y) s
      (Lifecycle.Suspend.returnDonationToCancelledCaller s c t) :=
  Lifecycle.Suspend.returnDonationToCancelledCaller_elimPops (quiescentKeptOff.refl s)
    (fun scId holder n s' hD hR => quiescentKeptOff.of_popFrame
      (returnDonatedSchedContext_donationPopFrame hInv hR) (fun y hy u hu =>
        returnDonatedSchedContext_other_tcb_eq s s' holder scId c n hInv hR _ u
          (fun e => hy (Or.inl (SeLe4n.ThreadId.toObjId_injective _ _ e)))
          (fun e => hy (Or.inr (by
            rw [SeLe4n.ThreadId.toObjId_injective _ _ e]
            exact threadNamedAt.of_cancelledCallerDonation hD))) hu))
    (fun scId holder n s' hD hK => by
      have hF := keepDonatedSchedContext_donationPopFrame hInv hK
      refine quiescentKeptOff.of_popFrame hF (fun y hy u hu => ?_)
      obtain ⟨u', hu', -⟩ := hF.tcbFwd _ u hu
      rcases keepDonatedSchedContext_tcb_split hInv hK y u' hu' with ⟨e, -⟩ | ⟨-, e⟩
      · subst e; exact absurd (Or.inr (threadNamedAt.of_cancelledCallerDonation hD)) hy
      · rw [hu] at e; cases e; exact hu')

/-- **The cancel of a reply-blocked caller keeps every thread's view but the
caller's and the threads it names**: the donation return writes the caller and
the holder; the frame cut writes replies; the restore and the consume write the
caller. -/
theorem quiescentKeptOff.cancelReplyArm (s : SystemState) (c : SeLe4n.ThreadId) (t : TCB)
    (hInv : s.objects.invExt) {e : SeLe4n.ObjId}
    (hIpc : t.ipcState = .blockedOnReply e) :
    quiescentKeptOff (fun y => y = c ∨ threadNamedAt s y) s
      (Lifecycle.Suspend.cancelIpcBlocking s c t) := by
  let E : SeLe4n.ThreadId → Prop := fun y => y = c ∨ threadNamedAt s y
  unfold Lifecycle.Suspend.cancelIpcBlocking
  rw [hIpc]
  dsimp only
  generalize hm1 : Lifecycle.Suspend.returnDonationToCancelledCaller s c t = m1
  generalize hm2 : cutThreadReplyFrameOut m1 t = m2
  generalize hm3 : Lifecycle.Suspend.restoreToReadyCancelled m2 c = m3
  generalize hm4 : Lifecycle.Suspend.consumeReplyLink m3 c t = m4
  have i1 : m1.objects.invExt := by
    rw [← hm1]; exact Lifecycle.Suspend.returnDonationToCancelledCaller_preserves_objects_invExt s c t hInv
  have i2 : m2.objects.invExt := by rw [← hm2]; exact cutThreadReplyFrameOut_preserves_objects_invExt m1 t i1
  have i3 : m3.objects.invExt := by
    rw [← hm3]; exact SystemState.updateTcb_preserves_objects_invExt m2 c _ i2
  have k1 : quiescentKeptOff E s m1 := by
    rw [← hm1]; exact quiescentKeptOff.returnDonationToCancelledCaller s c t hInv
  have k2 : quiescentKeptOff E m1 m2 := by
    rw [← hm2]; exact quiescentKeptOff.of_getTcb (cutThreadReplyFrameOut_getTcb?_eq m1 t i1)
  have k3 : quiescentKeptOff E m2 m3 := by
    rw [← hm3]; exact quiescentKeptOff.updateTcb m2 c _ i2 (Or.inl rfl)
  have k4 : quiescentKeptOff E m3 m4 := by
    rw [← hm4]; intro y hy
    rw [consumeReplyLink_getTcb?_ne m3 c t i3 y (fun e => hy (Or.inl e))]
  exact k1.trans (k2.trans (k3.trans k4))

namespace quiescentThreadsKept

/-- **A write of one thread that keeps it quiescent where it was** keeps every
quiescent thread. -/
theorem mapTcbInPlace_mono (s : SystemState) (w : SeLe4n.ThreadId) (f : TCB → TCB)
    (hf : ∀ u, threadLinksQuiescent u = true → threadLinksQuiescent (f u) = true ∧ (f u).tid = u.tid) :
    quiescentThreadsKept s (s.mapTcbInPlace w f) := fun y t ht q => by
  by_cases e : w = y
  · subst e
    rw [SystemState.mapTcbInPlace_getTcb?_self, ht]
    exact ⟨f t, rfl, (hf t q).2, (hf t q).1⟩
  · rw [SystemState.mapTcbInPlace_getTcb?_ne s w f y
      (fun h => e (SeLe4n.ThreadId.toObjId_injective _ _ h))]
    exact ⟨t, ht, rfl, q⟩

/-- **The run unlink keeps every quiescent thread**: its neighbours' run links
are not read, and its own thread's run core, cleared, is clear on a quiescent
thread already. -/
theorem runUnlinkLinks (s : SystemState) (t : SeLe4n.ThreadId) (pv nx : UInt64)
    (hP : ∀ x, pv ≠ 0 → s.objects[(LinkedQueue.decode pv).toObjId]? = some (.tcb x) →
      x.runCoreCode < SeLe4n.Kernel.Concurrency.numCores)
    (hN : ∀ x, nx ≠ 0 → s.objects[(LinkedQueue.decode nx).toObjId]? = some (.tcb x) →
      x.runCoreCode < SeLe4n.Kernel.Concurrency.numCores) :
    quiescentThreadsKept s (s.runUnlinkLinks t pv nx) := by
  have hView : ∀ (g : TCB → TCB), (∀ u, (g u).runCoreCode = u.runCoreCode) →
      (∀ u, (g u).tid = u.tid) → ∀ u, u.runCoreCode < SeLe4n.Kernel.Concurrency.numCores →
      (g u).quiescentView = u.quiescentView := fun g hc ht u hu => by
    unfold TCB.quiescentView
    rw [threadLinksQuiescent_false_of_queued hu,
      threadLinksQuiescent_false_of_queued (by rw [hc]; exact hu), ht]
  unfold SystemState.runUnlinkLinks
  have k1 := quiescentKeptOff.updateTcbAtCode_queued (E := fun _ => False) s pv
    (fun y => { y with waitNextWord := nx.toUInt32 }) hP (hView _ (fun _ => rfl) (fun _ => rfl))
  have k2 := quiescentKeptOff.updateTcbAtCode_queued (E := fun _ => False)
    (s.updateTcbAtCode pv (fun y => { y with waitNextWord := nx.toUInt32 }))
    nx (fun y => { y with waitPrevWord := pv.toUInt32 })
    (fun x hk hx => SystemState.updateTcbAtCode_queued_at (fun y hy => hN y hk hy) hx)
    (hView _ (fun _ => rfl) (fun _ => rfl))
  refine (of_off (k1.trans k2)).trans
    (mapTcbInPlace_mono _ t TCB.detachRun (fun v qv => ⟨?_, rfl⟩))
  obtain ⟨qa, qb, qc, -, -, -, qg, qh, qi, qj, qk, ql, qm⟩ := threadLinksQuiescent_codes qv
  simp [threadLinksQuiescent, TCB.detachRun, TCB.waitNextCode, TCB.waitPrevCode, qa, qb, qc,
    qg, qh, qi, qj, qk, ql, qm]

/-- **The deschedule keeps every quiescent thread**, whichever thread it takes
off: it writes queued neighbours' run links, which are not quiescent, and
clears its own thread's run pair and core, which a quiescent thread has clear. -/
theorem descheduleAtPlacement (s : SystemState) (t : SeLe4n.ThreadId) (hRQ : s.runQueueRefined) :
    quiescentThreadsKept s (SeLe4n.Kernel.descheduleAtPlacement s t) := by
  unfold SeLe4n.Kernel.descheduleAtPlacement descheduleAt
  split
  · rename_i c _
    have hO : (removeRunnableOnCore s t c).objects = (s.runRemoveOnCore c t).objects := rfl
    have hR := SystemState.runRemoveOnCore_objects s c t
    intro y u hu q
    rw [SystemState.getTcb?_frame hO]
    by_cases hq : (s.runLinkOn c t).queued = true
    · rw [ite_eq_left hq] at hR
      rw [SystemState.getTcb?_frame hR]
      have hRc := hRQ c
      have hc : (s.scheduler.runQueueOnCore c).contains t = true := by
        rw [← hRc.contains]; exact hq
      exact runUnlinkLinks s t _ _
        (fun x hk hx => hRc.queued_at (hRc.contains_of_neighbour hc
          (SystemState.decode_val_ne_zero hk) (.inl rfl)) x hx)
        (fun x hk hx => hRc.queued_at (hRc.contains_of_neighbour hc
          (SystemState.decode_val_ne_zero hk) (.inr rfl)) x hx) y u hu q
    · rw [ite_eq_right hq] at hR
      rw [SystemState.getTcb?_frame hR]
      exact ⟨u, hu, rfl, q⟩
  · exact refl s

end quiescentThreadsKept

/-- A thread whose state word is at least `5` is blocked on a reply. -/
theorem TCB.ipcState_of_five_le {u : TCB} (h : 5 ≤ u.ipcStateCode) :
    ∃ e, u.ipcState = .blockedOnReply e := by
  exact ThreadIpcState.ofCodes_of_five_le h

/-- **The reply step keeps every quiescent thread**: the cancel writes the
caller, which is reply-blocked, and threads it names; the replenishment
migration writes contexts; the holder's deschedule keeps every quiescent thread
whatever it writes. -/
theorem quiescentThreadsKept.replyStep (s : SystemState) (x : SeLe4n.ObjId) (r : Reply)
    (c : SeLe4n.ThreadId) (t : TCB) (hR : ipcReachable s) (hBind : schedContextBindingConsistent s)
    (hT : s.getTcb? c = some t) (hAdm : replyCallerFinalisable s x r c t = true) :
    quiescentThreadsKept s
      (cancelIpcBlockingReclaimed c t s) := by
  have h4 : 5 ≤ t.ipcStateCode := by
    unfold replyCallerFinalisable at hAdm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hAdm
    exact hAdm.1.1.1.1.2
  obtain ⟨e, hIpc⟩ := TCB.ipcState_of_five_le h4
  have hInv := hR.objects_invExt
  have i1 := Lifecycle.Suspend.cancelIpcBlocking_preserves_objects_invExt s c t hInv
  have k1 : quiescentThreadsKept s (Lifecycle.Suspend.cancelIpcBlocking s c t) :=
    .of_named (w := c) hR hBind (quiescentKeptOff.cancelReplyArm s c t hInv hIpc)
      (fun u hu => by
        rw [hT] at hu; cases hu
        exact threadLinksQuiescent_false_of_ipcStateCode fun e => by
          rw [e] at h4; exact absurd h4 (by decide))
  have k2 : quiescentThreadsKept (Lifecycle.Suspend.cancelIpcBlocking s c t)
      (cancelIpcBlockingMigrated c t s) :=
    .of_off (quiescentKeptOff.of_getTcb (cancelIpcBlockingMigrated_getTcb? c t s))
  have k3 : quiescentThreadsKept (cancelIpcBlockingMigrated c t s)
      (cancelIpcBlockingReclaimed c t s) := by
    unfold cancelIpcBlockingReclaimed descheduleUnboundHolder
    split
    · exact .refl _
    · exact .descheduleAtPlacement _ _ ((cancelIpcBlockingMigrated_runQueueStage s c t hR.2.2.2.1
        (cancelVictimWaits.of_getTcb hT)).1.links hInv hR.2.2.2.2.2).2
  exact k1.trans (k2.trans k3)

-- ============================================================================
-- §10  No step takes a new hold
-- ============================================================================

namespace threadHoldsShrink

/-- **The endpoint cancel takes no new hold**: it writes objects alone. -/
theorem endpointCancelStep (s : SystemState) (e : SeLe4n.ObjId) (q : Bool) (t : SeLe4n.ThreadId)
    (ep : Endpoint) : threadHoldsShrink s (storeEndpointBlockedCancelled s e q t ep) := by
  have k : (storeEndpointBlockedCancelled s e q t ep).scheduler = s.scheduler ∧
      (storeEndpointBlockedCancelled s e q t ep).machine = s.machine := by
    unfold storeEndpointBlockedCancelled storeQueueRemove
    dsimp only
    refine ⟨?_, ?_⟩ <;>
    · simp only [SystemState.updateTcb_scheduler, SystemState.updateTcb_machine,
        SystemState.modifyObject]
  exact of_objects_only k.1 k.2

/-- **An IPC cancel takes no new hold**: it moves only the reschedule flag beside
the objects. -/
theorem cancelIpcBlocking (s : SystemState) (t : SeLe4n.ThreadId) (tcb : TCB) :
    threadHoldsShrink s (Lifecycle.Suspend.cancelIpcBlocking s t tcb) :=
  .of_eq (fun c => by rw [Lifecycle.Suspend.cancelIpcBlocking_scheduler_eq]; rfl)
    (Lifecycle.Suspend.cancelIpcBlocking_machine_eq s t tcb)

/-- **The reply step takes no new hold**: the cancel moves the reschedule flag,
the migration the release queues, and the holder's deschedule only clears. -/
theorem replyStep (s : SystemState) (c : SeLe4n.ThreadId) (t : TCB) :
    threadHoldsShrink s (cancelIpcBlockingReclaimed c t s) := by
  have k2 : threadHoldsShrink (Lifecycle.Suspend.cancelIpcBlocking s c t)
      (cancelIpcBlockingMigrated c t s) := by
    refine .of_eq (fun c' => cancelIpcBlockingMigrated_currentOnCore c t s c') ?_
    rcases cancelIpcBlockingMigrated_cases c t s with h | ⟨_, _, _, _, h⟩
    · rw [h]
    · rw [h, SchedContextOps.settleReturnedContext_machine]
  have k3 : threadHoldsShrink (cancelIpcBlockingMigrated c t s) (cancelIpcBlockingReclaimed c t s) := by
    unfold cancelIpcBlockingReclaimed descheduleUnboundHolder
    split
    · exact .refl _
    · exact .descheduleAtPlacement _ _
  exact (cancelIpcBlocking s c t).trans (k2.trans k3)

end threadHoldsShrink

-- ============================================================================
-- §11  The thread finalisation keeps every finalised thread finalised
-- ============================================================================

/-- **The finalisation's carried state**: the invariant each step reads
(`finaliseStepInvariant`), the run-queue stage from the start, and the two
halves of the frame from the start. -/
def finaliseKeptCarrier (st s : SystemState) : Prop :=
  (finaliseStepInvariant s ∧ SystemState.RunQueueEntryStage st s ∧ quiescentThreadsKept st s ∧
    threadHoldsShrink st s) ∧ s.objects.invExt ∧ schedContextLinkInvariant s

/-- The reachable state, read off the carried parts. -/
theorem finaliseKeptCarrier.reachable {st s : SystemState} (hInv : st.objects.invExt)
    (hRQ : st.runQueueRefined) (h : finaliseKeptCarrier st s) : ipcReachable s :=
  ⟨h.1.1.1, h.2.1, h.2.2.budgets, h.1.1.2.2.1, h.1.1.2.2.2.1, (h.1.2.1.1.links hInv hRQ).2⟩

/-- **A thread's finalisation keeps every quiescent thread quiescent, under its
own id, and takes no new hold on a core**: derived per step from the ten step
predicates (`finaliseThread_closed`), each step reading the reachable state its
predecessors carried. -/
theorem finaliseThread_keepsFinalised (x : SeLe4n.ObjId) (st : SystemState) (h : ipcReachable st)
    (hW : lentContextHeadsLenderFrame st) (hL : schedContextLinkInvariant st) :
    quiescentThreadsKept st (finaliseThread x st) ∧ threadHoldsShrink st (finaliseThread x st) := by
  have hInv := h.objects_invExt
  have hRQ := h.runQueueRefined
  have k := finaliseThread_closed (finaliseKeptCarrier st)
    (fun n s nt t h hN hB hCode hIn =>
      ⟨⟨(h.1.1.unbind hN hB hCode hIn).1,
        finaliseUnbindStep_runQueueEntryStage st n s nt t h.1.2.1 hN hB hCode hIn,
        h.1.2.2.1.trans (quiescentThreadsKept.unbindStep s n t h.2.1 hIn),
        h.1.2.2.2.trans (threadHoldsShrink.unbindStep s n t)⟩,
       (FinaliseFrame.storeUnbindNotification s t n h.2.1).invExt,
       (SchedLinkFrame.storeUnbindNotification s t n h.2.1).preserves h.2.2⟩)
    (fun s s' t tcb sc x h hT hS hSc hB hOk =>
      ⟨⟨(h.1.1.release hT hS hSc hB hOk).1,
        finaliseScReleaseStep_runQueueEntryStage st s s' t tcb sc x h.1.2.1 hT hS hSc hB hOk,
        h.1.2.2.1.trans (quiescentThreadsKept.scReleaseStep s s' t tcb x h.2.1 hT hS hOk),
        h.1.2.2.2.trans (threadHoldsShrink.scReleaseStep s s' t _ hOk)⟩,
       (FinaliseFrame.cancelBoundDonationOnCore h.2.1 hOk).invExt,
       finaliseScRelease_preserves_schedContextLinkInvariant h.2.1 h.2.2 hT hS hSc hB hOk⟩)
    (fun s n t tcb nt h hT hI hN hC =>
      ⟨⟨(h.1.1.cancel hT hI hN hC).1,
        finaliseNotificationCancelStep_runQueueEntryStage st s n t tcb h.1.2.1
          (h.reachable hInv hRQ).2.2.2.1 hT hI,
        h.1.2.2.1.trans (quiescentThreadsKept.notificationCancelStep s n t tcb
          (h.reachable hInv hRQ) hT hI),
        h.1.2.2.2.trans (threadHoldsShrink.cancelIpcBlocking s t tcb)⟩,
       (FinaliseFrame.notificationCancel s t tcb n h.2.1 hI).invExt,
       (SchedLinkFrame.notificationCancel s t tcb n h.2.1 hI).preserves h.2.2⟩)
    (fun s e q t ep tcb h hT hE hC =>
      ⟨⟨(h.1.1.endpointBlockedCancel hT hE hC).1,
        finaliseEndpointCancelStep_runQueueEntryStage st s e q t ep tcb h.1.2.1
          (h.reachable hInv hRQ).2.2.2.1 hT hE hC,
        h.1.2.2.1.trans (quiescentThreadsKept.endpointCancelStep s e q t ep tcb
          (h.reachable hInv hRQ) ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE) hT hC),
        h.1.2.2.2.trans (threadHoldsShrink.endpointCancelStep s e q t ep)⟩,
       (FinaliseFrame.storeEndpointBlockedCancelled s e q t ep h.2.1).invExt,
       (SchedLinkFrame.storeEndpointBlockedCancelled s e q t ep h.2.1).preserves h.2.2⟩)
    (fun s t tcb h hT hS hI hId =>
      ⟨⟨(h.1.1.suspend hT hS hI hId).1,
        finaliseSuspendStep_runQueueEntryStage st s t tcb h.1.2.1 hT hS hI hId,
        h.1.2.2.1.trans (quiescentThreadsKept.suspendStep s t tcb h.2.1 hT hI
          (h.reachable hInv hRQ).runQueueRefined),
        h.1.2.2.2.trans (threadHoldsShrink.suspendStep s t)⟩,
       (FinaliseFrame.suspend s t h.2.1).invExt, (SchedLinkFrame.suspend s t h.2.1).preserves h.2.2⟩)
    (fun s t h =>
      ⟨⟨(h.1.1.releaseCores t).1, finaliseReleaseStep_runQueueEntryStage st s t h.1.2.1,
        h.1.2.2.1.trans (quiescentThreadsKept.releaseCores s t),
        h.1.2.2.2.trans (threadHoldsShrink.releaseCores s t)⟩,
       (FinaliseFrame.releaseCores s t h.2.1).invExt, (SchedLinkFrame.releaseCores s t).preserves h.2.2⟩)
    (fun s x r c t h hX hC hT hF =>
      ⟨⟨(h.1.1.reply hX hC hT hF).1,
        finaliseReplyStep_runQueueEntryStage st s c t h.1.2.1 (h.reachable hInv hRQ).2.2.2.1 hT,
        h.1.2.2.1.trans (quiescentThreadsKept.replyStep s x r c t (h.reachable hInv hRQ)
          h.2.2.binding hT hF),
        h.1.2.2.2.trans (threadHoldsShrink.replyStep s c t)⟩,
       (FinaliseFrameAny.replyStep s s x r c t (.refl h.2.1) hX hC hT hF).invExt,
       finaliseReplyCancel_preserves_schedContextLinkInvariant h.2.1 h.2.2
         (replyCallerFinalisable_parts hF).2.2.2.2.1.choose_spec⟩)
    ⟨fun s t h =>
      ⟨⟨(h.1.1.yieldStep (cancelYieldTo_preserves_ipcInvariantFull s t h.2.1 h.1.1.1)
          (ReachFieldFrame.cancelYieldTo s t h.2.1) (FinaliseFrame.cancelYieldTo s t h.2.1)
          (SystemState.cancelYieldTo_runQueueStage s t)).1,
        h.1.2.1.trans (SystemState.cancelYieldTo_runQueueStage s t).entry,
        h.1.2.2.1.trans (quiescentThreadsKept.cancelYieldTo s t h.2.1),
        h.1.2.2.2.trans (threadHoldsShrink.cancelYieldTo s t)⟩,
       SystemState.cancelYieldTo_preserves_objects_invExt _ _ h.2.1,
       (SchedLinkFrame.of_objectsAgreeOffYield (SystemState.cancelYieldTo_objectsAgreeOffYield s t h.2.1)
         (SystemState.cancelYieldTo_scheduler s t)).preserves h.2.2⟩,
     fun s c h =>
      ⟨⟨(h.1.1.yieldStep (completeYieldFrom_preserves_ipcInvariantFull s c h.2.1 h.1.1.1)
          (ReachFieldFrame.completeYieldFrom s c h.2.1) (FinaliseFrame.completeYieldFrom s c h.2.1)
          (SystemState.completeYieldFrom_runQueueStage s c)).1,
        h.1.2.1.trans (SystemState.completeYieldFrom_runQueueStage s c).entry,
        h.1.2.2.1.trans (quiescentThreadsKept.completeYieldFrom s c h.2.1),
        h.1.2.2.2.trans (threadHoldsShrink.completeYieldFrom s c)⟩,
       SystemState.completeYieldFrom_preserves_objects_invExt _ _ h.2.1,
       (SchedLinkFrame.of_objectsAgreeOffYield
         (SystemState.completeYieldFrom_objectsAgreeOffYield s c h.2.1)
         (SystemState.completeYieldFrom_scheduler s c)).preserves h.2.2⟩⟩
    (fun s x r c t h hX hC hT hA =>
      ⟨⟨(h.1.1.cut t).1, h.1.2.1.trans (cutCancelledCallerHead_runQueueStage s t).entry,
        h.1.2.2.1.trans (quiescentThreadsKept.cutStep s t h.2.1),
        h.1.2.2.2.trans (threadHoldsShrink.cutStep s t)⟩,
       (FinaliseFrameAny.cutStep s s x r c t (.refl h.2.1) hX hC hT hA).invExt,
       cutCancelledCallerHead_preserves_schedContextLinkInvariant s t h.2.1 h.2.2⟩)
    x st ⟨⟨.of_ipcReachable h hW, ⟨SystemState.RunQueueLinkStage.refl st, fun _ _ _ d => d⟩,
      .refl st, .refl st⟩, hInv, hL⟩
  exact ⟨k.1.2.2.1, k.1.2.2.2⟩

end SeLe4n.Kernel
