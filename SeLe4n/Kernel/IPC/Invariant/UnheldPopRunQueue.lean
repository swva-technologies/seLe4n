/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.Invariant.DonationPreservation
import SeLe4n.Kernel.IPC.Invariant.LookupCongruence
import SeLe4n.Kernel.IPC.Operations.CancelAll
import SeLe4n.Kernel.IPC.Invariant.UnheldContextPop

/-!
# The pop off an unheld context is a run-queue stage

A reply frame whose context no thread holds is popped by storing the context
over itself with a new holder and head, clearing the popped frame's links and
writing the recipient's binding codes.  None of these writes touches a run-queue
link, so the pop, with the settle that closes it, is a run-queue stage.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Model.SystemState

/-- **The unheld pop is a run-queue frame stage off the context it rebinds**:
the context stored over itself with a new holder and head, the head pop, the
recipient's binding codes, and the key-change flags. -/
theorem returnUnheldSchedContext_runQueueFrameStage {st st' : SystemState}
    {scId : SeLe4n.SchedContextId} {owner : SeLe4n.ThreadId} {newOwner? : Option SeLe4n.ThreadId}
    (h : returnUnheldSchedContext st scId owner newOwner? = .ok st') :
    SystemState.RunQueueFrameStage (· = scId) st st' := by
  obtain ⟨sc, head?, ot, s1, s2, s3, hSc, -, -, -, -, hS1, hS2, hL, hS3, hEq⟩ :=
    returnUnheldSchedContext_ok_storeChain st st' scId owner newOwner? h
  have f1 : SystemState.RunQueueFrameStage (· = scId) st s1 := by
    have f := SystemState.RunQueueFrameStage.storeObject hS1 (fun c => by rw [hSc]; rfl)
      (by rw [hSc]; simp [objStateMono, objTcb?])
      (hR := fun c => by rw [hSc]; rfl) (hY := by rw [hSc]; rfl)
    exact f.mono (fun x e => e.trans rfl)
  have f2 := storeDonationHeadPop_runQueueStage hS2
  have hO2 : s2.objects[owner.toObjId]? = some (.tcb ot) := lookupTcb_some_objects s2 owner ot hL
  have f3 : RunQueueStage s2 s3 := RunQueueStage.storeObject_tcb hS3 hO2 (fun _ => rfl)
  rw [hEq]
  exact (f1.trans (f2.toFrame _)).trans ((f3.trans (markKeyChangeFrom_runQueueStage st s3 owner)).toFrame _)

/-- **The sever is a run-queue stage**: the context stored over itself with a
new head, its refills, release and yield links kept, then the head
pop. -/
theorem severUnheldSchedContext_runQueueStage {st st' : SystemState}
    {scId : SeLe4n.SchedContextId} {newOwner? : Option SeLe4n.ThreadId}
    (h : severUnheldSchedContext st scId newOwner? = .ok st') : RunQueueStage st st' := by
  obtain ⟨_, _, _, hSc, -, -, hS1, hS2⟩ := severUnheldSchedContext_ok_storeChain h
  exact (RunQueueStage.storeObject_nonTcb hS1 hSc (fun _ e => by cases e)
    (fun _ e => by cases e)).trans (storeDonationHeadPop_runQueueStage hS2)

/-- **A finalised reply's pop off an unheld context, and its settle, is a
run-queue stage**: the pop a frame stage off the context
(`returnUnheldSchedContext_runQueueFrameStage`), closed by the settle
(`settleReturnedContext_runQueueStage`) on a context whose refills the pop kept,
so well formed. -/
theorem finaliseReplyUnheldPop_runQueueStage (st : SystemState) (r : Reply) (c : SeLe4n.ThreadId) :
    RunQueueStage st (finaliseReplyUnheldPop st r c) := by
  rcases finaliseReplyUnheldPop_cases st r c with e | ⟨_, _, _, _, _, hOk, e⟩ |
      ⟨_, _, _, _, _, _, hOk, e⟩
  · rw [e]; exact .refl _
  · rw [e]
    refine SchedContextOps.settleReturnedContext_runQueueStage
      (returnUnheldSchedContext_runQueueFrameStage hOk) ?_
    intro S hS hInv hSnd _ a ha
    obtain ⟨sc, _, _, hSc, -, -, -, -, -, hSc', -⟩ := returnUnheldSchedContext_objects hInv hOk
    rw [(SystemState.getSchedContext?_eq_some_iff _ _ _).mp ha] at hSc'
    cases hSc'
    exact schedContextWellFormed_of_refillsView rfl
      (hSnd.1 _ sc hS ((SystemState.getSchedContext?_eq_some_iff _ _ _).mpr hSc))
  · rw [e]; exact severUnheldSchedContext_runQueueStage hOk

/-- **The pop at an unheld head is a run-queue stage** (WS-ZA ZA6.34): the
unheld pop a frame stage off the context, closed by the settle on a context
whose refills the pop kept; or the sever, a stage outright. -/
theorem popUnheldReplyHead_runQueueStage {st st' : SystemState} {rid : SeLe4n.ReplyId}
    {target : SeLe4n.ThreadId} {home : Concurrency.CoreId}
    (h : popUnheldReplyHead st rid target home = .ok st') : RunQueueStage st st' := by
  rcases popUnheldReplyHead_objects_frame h with ⟨-, rfl⟩ | ⟨scId, _, st1, -, -, hOk, rfl⟩ |
      ⟨_, _, -, -, hS⟩
  · exact .refl _
  rotate_left
  · exact severUnheldSchedContext_runQueueStage hS
  · refine SchedContextOps.settleReturnedContext_runQueueStage
      (returnUnheldSchedContext_runQueueFrameStage hOk) ?_
    intro S hS hInv hSnd _ a ha
    obtain ⟨sc, _, _, hSc, -, -, -, -, -, hSc', -⟩ := returnUnheldSchedContext_objects hInv hOk
    rw [(SystemState.getSchedContext?_eq_some_iff _ _ _).mp ha] at hSc'
    cases hSc'
    exact schedContextWellFormed_of_refillsView rfl
      (hSnd.1 _ sc hS ((SystemState.getSchedContext?_eq_some_iff _ _ _).mpr hSc))

end SeLe4n.Kernel
