-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.WaitRing.Store

/-! # What a wait ring holds of a thread

The shared link pair belongs to a wait ring while the thread waits on one and is
on no run queue, and to a run queue (or to nothing) otherwise.  `TCB.ringHeld`
is the record as the wait rings see it: the pair kept while a ring holds it and
cleared otherwise.  The record views and the queue labels read a thread through
it, so a run write, which writes only pairs no ring holds, changes neither.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- WS-WQ: **the object a thread waits on through the shared wait-queue
links**: the notification it waits on, or the endpoint it sends, calls or
receives on.  Every wait queue is a ring through the same four TCB links
(`waitPrev` / `waitNext` and the run-leader pair), as seL4 MCS threads its
endpoint and notification queues through one `tcbEPNext` / `tcbEPPrev` pair,
so a thread is on at most one ring and this is which. -/
def _root_.SeLe4n.Model.ThreadIpcState.ringWait? : ThreadIpcState → Option SeLe4n.ObjId
  | .blockedOnNotification o => some o
  | .blockedOnSend o => some o
  | .blockedOnReceive o => some o
  | .blockedOnCall o => some o
  | _ => none
/-- WS-WQ WQ3.3: **a thread's record as its wait ring holds it**: the record
itself while the thread waits on a ring and is on no run queue, and otherwise
the record with its shared link pair cleared, the pair being a run queue's (or
nothing's) then.  What the wait rings' readers (the record views, the queue
label facts) read of a thread's pair, so a run write, which writes only queued
threads' pairs and the pair of a thread it takes off or puts on a run queue,
changes none of it. -/
noncomputable def _root_.SeLe4n.Model.TCB.ringHeld (t : TCB) : TCB :=
  { t with
    waitPrevWord :=
      if t.ipcState.ringWait?.isSome ∧ SeLe4n.Kernel.Concurrency.numCores ≤ t.runCoreCode then
        t.waitPrevWord else 0
    waitNextWord :=
      if t.ipcState.ringWait?.isSome ∧ SeLe4n.Kernel.Concurrency.numCores ≤ t.runCoreCode then
        t.waitNextWord else 0 }

theorem _root_.SeLe4n.Model.TCB.ringHeld_of_held {t : TCB} {o : SeLe4n.ObjId}
    (hW : t.ipcState.ringWait? = some o)
    (hU : SeLe4n.Kernel.Concurrency.numCores ≤ t.runCoreCode) : t.ringHeld = t := by
  have hG : t.ipcState.ringWait?.isSome ∧ SeLe4n.Kernel.Concurrency.numCores ≤ t.runCoreCode :=
    ⟨by rw [hW]; rfl, hU⟩
  unfold TCB.ringHeld; rw [ite_eq_left hG, ite_eq_left hG]

theorem _root_.SeLe4n.Model.TCB.ringHeld_of_not_waiting {t : TCB}
    (hW : t.ipcState.ringWait? = none) :
    t.ringHeld = { t with waitPrevWord := 0, waitNextWord := 0 } := by
  have hG : ¬ (t.ipcState.ringWait?.isSome ∧
      SeLe4n.Kernel.Concurrency.numCores ≤ t.runCoreCode) := fun h => by
    rw [hW] at h; exact absurd h.1 (by decide)
  unfold TCB.ringHeld; rw [ite_eq_right hG, ite_eq_right hG]

theorem _root_.SeLe4n.Model.TCB.ringHeld_of_queued {t : TCB}
    (hQ : t.runCoreCode < SeLe4n.Kernel.Concurrency.numCores) :
    t.ringHeld = { t with waitPrevWord := 0, waitNextWord := 0 } := by
  have hG : ¬ (t.ipcState.ringWait?.isSome ∧
      SeLe4n.Kernel.Concurrency.numCores ≤ t.runCoreCode) := fun h =>
    absurd h.2 (Nat.not_le.mpr hQ)
  unfold TCB.ringHeld; rw [ite_eq_right hG, ite_eq_right hG]

@[simp] theorem _root_.SeLe4n.Model.TCB.ringHeld_runLeadPrevCode (t : TCB) :
    t.ringHeld.runLeadPrevCode = t.runLeadPrevCode := rfl

@[simp] theorem _root_.SeLe4n.Model.TCB.ringHeld_runLeadNextCode (t : TCB) :
    t.ringHeld.runLeadNextCode = t.runLeadNextCode := rfl

/-- A cleared pair is held as cleared. -/
theorem _root_.SeLe4n.Model.TCB.ringHeld_codes_of_zero {t : TCB} (hP : t.waitPrevWord = 0)
    (hN : t.waitNextWord = 0) : t.ringHeld.waitPrevCode = 0 ∧ t.ringHeld.waitNextCode = 0 := by
  unfold TCB.ringHeld TCB.waitPrevCode TCB.waitNextCode
  simp only [hP, hN, ite_self]; exact ⟨rfl, rfl⟩

/-- A ring holds `t`'s shared pair: `t` waits on a ring and is on no run queue. -/
abbrev _root_.SeLe4n.Model.TCB.Holds (t : TCB) : Prop :=
  t.ipcState.ringWait?.isSome ∧ SeLe4n.Kernel.Concurrency.numCores ≤ t.runCoreCode

theorem _root_.SeLe4n.Model.TCB.ringHeld_of_holds {t : TCB} (h : t.Holds) : t.ringHeld = t := by
  unfold TCB.ringHeld; rw [ite_eq_left h, ite_eq_left h]

theorem _root_.SeLe4n.Model.TCB.ringHeld_waitNextCode_of_not {t : TCB} (h : ¬ t.Holds) :
    t.ringHeld.waitNextCode = 0 := by
  unfold TCB.ringHeld TCB.waitNextCode; dsimp only; rw [ite_eq_right h]; rfl

theorem _root_.SeLe4n.Model.TCB.ringHeld_waitPrevCode_of_not {t : TCB} (h : ¬ t.Holds) :
    t.ringHeld.waitPrevCode = 0 := by
  unfold TCB.ringHeld TCB.waitPrevCode; dsimp only; rw [ite_eq_right h]; rfl

theorem _root_.SeLe4n.Model.TCB.ringHeld_waitPrevCode_eq {x y : TCB}
    (hI : y.ipcState = x.ipcState) (hC : y.runCoreCode = x.runCoreCode)
    (hP : y.waitPrevCode = x.waitPrevCode) :
    y.ringHeld.waitPrevCode = x.ringHeld.waitPrevCode := by
  unfold TCB.ringHeld TCB.waitPrevCode at *; dsimp only; rw [hI, hC]
  split
  · exact hP
  · rfl

theorem _root_.SeLe4n.Model.TCB.ringHeld_waitNextCode_eq {x y : TCB}
    (hI : y.ipcState = x.ipcState) (hC : y.runCoreCode = x.runCoreCode)
    (hN : y.waitNextCode = x.waitNextCode) :
    y.ringHeld.waitNextCode = x.ringHeld.waitNextCode := by
  unfold TCB.ringHeld TCB.waitNextCode at *; dsimp only; rw [hI, hC]
  split
  · exact hN
  · rfl

/-- The thread `k` names, if any, has its pair held by a ring. -/
def WaitRing.HeldAt (o : ObjectStore) (k : WaitRing.Word) : Prop :=
  ∀ x, o[WaitRing.keyOf k]? = some (.tcb x) → TCB.Holds x

end SeLe4n.Kernel
