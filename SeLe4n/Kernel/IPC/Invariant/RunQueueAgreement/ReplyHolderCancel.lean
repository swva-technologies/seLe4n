/-
Copyright (c) 2026 seLe4n contributors. All rights reserved.
Released under GPL-3.0-or-later license as described in the file LICENSE.
-/
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.Scheduling
import SeLe4n.Kernel.IPC.Invariant.ReplyHolderCancelHeads

/-!
# A reply holder's cancel keeps the run-queue placement

WS-SX SX4.  A receive that names a busy reply object first cancels the reply's
holder as seL4-MCS `cancelIPC` and the suspend do (`cancelReplyHolder`): the IPC
teardown, which is a run-queue stage, then the `Inactive`
write.  The holder is blocked, so no core runs it and no run queue holds it;
the write touches no placement.  The endpoint heads stay wakeable after it, and
every other thread stays active.
-/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Model.SystemState (RunQueueStage)

/-- The cancel's IPC teardown leaves the holder `.ready` in IPC. -/
theorem cancelIpcKeepingContexts_holder_ready (st : SystemState) (v : SeLe4n.ThreadId) (tcb : TCB)
    (hInv : st.objects.invExt) (hL : lookupTcb st v = some tcb) :
    ∀ t', (Lifecycle.Suspend.cancelIpcKeepingContexts st v tcb).getTcb? v = some t' →
      t'.ipcState = .ready := by
  have hI1 := Lifecycle.Suspend.cutCancelledCallerHead_preserves_objects_invExt st tcb hInv
  have hT : st.getTcb? v = some tcb :=
    (SystemState.getTcb?_eq_some_iff _ _ _).mpr (lookupTcb_some_objects st v tcb hL)
  have hIp := cutCancelledCallerHead_getTcb?_map st tcb TCB.ipcState (fun _ => rfl) hInv v
  rw [hT] at hIp
  obtain ⟨x, hx, hxI⟩ := Option.map_eq_some_iff.mp hIp
  have hR0 : ∀ t', (Lifecycle.Suspend.cancelIpcKeepingContexts st v tcb).objects[v.toObjId]? =
      some (.tcb t') → t'.ipcState = .ready :=
    cancelIpcBlocking_victim_ready_of_ipcState _ v tcb x hI1
      ((SystemState.getTcb?_eq_some_iff _ _ _).mp hx) (lookupTcb_some_not_reserved st v tcb hL) hxI
  intro t' h
  exact hR0 t' ((SystemState.getTcb?_eq_some_iff _ _ _).mp h)

/-- **A reply holder's cancel is a kernel-entry run-queue stage** (WS-SX SX4):
the teardown is a stage, and the `Inactive` write lands on a
thread the pre-state ran nowhere and queued nowhere (it was blocked), which
the teardown placed nowhere either, and which is `.ready` in IPC, so stays
coherent suspended. -/
theorem cancelReplyHolder_runQueueEntryStage (st : SystemState) (holder : SeLe4n.ThreadId)
    (hRings : waitRingsConsistent st) :
    SystemState.RunQueueEntryStage st (cancelReplyHolder st holder) := by
  rcases cancelReplyHolder_cases st holder with e | ⟨tcb, hL, hB, e⟩
  · rw [e]; exact (RunQueueStage.refl st).entry
  rw [e]
  have hT : st.getTcb? holder = some tcb :=
    (SystemState.getTcb?_eq_some_iff _ _ _).mpr (lookupTcb_some_objects st holder tcb hL)
  have hS := cancelIpcKeepingContexts_runQueueStage st holder tcb hRings
    (cancelVictimWaits.of_getTcb hT)
  refine ⟨hS.1.trans (SystemState.RunQueueLinkStage.updateTcb _ holder
    (f := fun t => { t with threadState := .Inactive }) (fun _ _ => rfl)), fun hI hR _ hD => ?_⟩
  obtain ⟨hIM, hRM⟩ := hS.1.links hI hR
  have hDM := hS.2.1 none hI hR hRM hD
  have hP0 : placedCoreOf? st holder = none := by
    refine (placedCoreOf?_none_iff st holder).mpr fun c => ⟨?_, ?_⟩
    · cases hq : st.queuedOn c holder
      · rfl
      · obtain ⟨y, hy, hr⟩ := hD.queuedRunnable c holder hq
        rw [hT] at hy; cases hy; exact absurd hr.1 hB
    · exact currentNowhere_of_blockedIfTcb hD (fun y hy => by rw [hT] at hy; cases hy; exact hB) c
  have hPM := ((cancelIpcKeepingContexts_placedCoreOf? st holder tcb hI holder).trans hP0)
  have hNP := (placedCoreOf?_none_iff _ holder).mp hPM
  exact SystemState.currentDequeuedUniqueExcept_updateTcb_offWrite hIM hDM
    (fun c => (hNP c).2) (fun c => (hNP c).1) (notIdle_of_blocked hD hT hB) (fun _ _ => rfl)
    (fun x hx => Or.inl (cancelIpcKeepingContexts_holder_ready st holder tcb hI hL x hx))

/-- **A thread blocked after a reply holder's cancel was blocked before it**:
the holder itself was, and every other thread keeps its IPC state. -/
theorem cancelReplyHolder_blockedIfTcb_back {st : SystemState} {holder r : SeLe4n.ThreadId}
    (hInv : st.objects.invExt)
    (hB : blockedIfTcb (cancelReplyHolder st holder) r) : blockedIfTcb st r := by
  intro t ht
  by_cases hrv : r = holder
  · rcases cancelReplyHolder_cases st holder with e | ⟨tcb, hL, hNR, -⟩
    · rw [e] at hB; exact hB t ht
    · rw [hrv] at ht
      rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr (lookupTcb_some_objects st holder tcb hL)]
        at ht
      cases ht; exact hNR
  · have e := cancelReplyHolder_ipcStateKeptExcept st holder hInv r hrv
    rw [ht] at e
    cases h' : (cancelReplyHolder st holder).getTcb? r with
    | none => rw [h'] at e; cases e
    | some t' =>
      rw [h'] at e
      have e' : t'.ipcState = t.ipcState := Option.some.inj e
      rw [← e']; exact hB t' h'

/-- **A reply holder's cancel keeps every endpoint head wakeable**: each head
after it is blocked (`cancelReplyHolder_queueHeadBlockedConsistent`), and was
blocked before it (`cancelReplyHolder_blockedIfTcb_back`), so no core ran it,
and the cancel writes no current slot. -/
theorem cancelReplyHolder_endpointHeadsWakeable {st : SystemState} {holder : SeLe4n.ThreadId}
    (hInv : st.objects.invExt) (hD : st.currentDequeuedUnique)
    (F : QueueHeadCancelFacts st) : endpointHeadsWakeable (cancelReplyHolder st holder) := by
  have hQ := cancelReplyHolder_queueHeadBlockedConsistent st holder hInv F
  intro epId ep hE r hr
  have hB : blockedIfTcb (cancelReplyHolder st holder) r := fun tcb hT => by
    have hEo := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE
    have hTo := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
    rcases hr with hr | hr
    · rw [(hQ epId ep r tcb hEo hTo).1 hr]; exact fun h => by cases h
    · rcases (hQ epId ep r tcb hEo hTo).2 hr with h | h <;> rw [h] <;> exact fun h => by cases h
  refine ⟨fun c hc => ?_, hB⟩
  rw [cancelReplyHolder_currentOnCore] at hc
  exact currentNowhere_of_blockedIfTcb hD (cancelReplyHolder_blockedIfTcb_back hInv hB) c hc

/-- **A reply holder's cancel keeps every other thread active**: the teardown
suspends no thread, and the `Inactive` write is the holder's. -/
theorem cancelReplyHolder_activeAt {st : SystemState} {holder t : SeLe4n.ThreadId}
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) (hRings : waitRingsConsistent st)
    (hNe : t ≠ holder) (h : st.activeAt t) : (cancelReplyHolder st holder).activeAt t := by
  rcases cancelReplyHolder_cases st holder with e | ⟨tcb, hL, -, e⟩
  · rw [e]; exact h
  rw [e]
  have hS := cancelIpcKeepingContexts_runQueueStage st holder tcb hRings
    (cancelVictimWaits.of_getTcb
      ((SystemState.getTcb?_eq_some_iff _ _ _).mpr (lookupTcb_some_objects st holder tcb hL)))
  obtain ⟨x, hx, hA⟩ := ((hS.2.2 hInv hR) t).2.2.1 h
  refine ⟨x, ?_, hA⟩
  rw [SystemState.updateTcb_getTcb?_ne _ _ _ (hS.1.links hInv hR).1 t
    (fun h' => hNe (SeLe4n.ThreadId.toObjId_injective _ _ h').symm)]
  exact hx

end SeLe4n.Kernel
