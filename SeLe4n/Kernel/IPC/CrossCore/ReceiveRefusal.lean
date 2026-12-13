/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.EndpointReply
import SeLe4n.Kernel.IPC.Operations.DonationRefusal

/-!
# The per-core receive's refusal, read before it writes

WS-SX SX53.3 (checks-first): the refusal `endpointReceiveDualOnCore` answers,
read off the state it is handed (`dualReceiveRefusal?`).  Every read the
receive makes after one of its own writes asks of an object a write left as it
was: an id's kind, a reply object, a thread's reply link, or (after the
pre-receive cleanup) an endpoint and a thread's IPC state and queue links.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

/-- Agreement off the run-queue links keeps every id's kind. -/
theorem kindsAgree_of_offRunLinks {s' s : SystemState} (h : SystemState.objectsAgreeOffRunLinks s' s) :
    kindsAgree s' s := by
  intro x
  have hx := h x
  cases h1 : s'.objects[x]? with
  | none => rw [h1] at hx; cases h2 : s.objects[x]? <;> simp_all
  | some o' =>
    cases h2 : s.objects[x]? with
    | none => rw [h1, h2] at hx; cases hx
    | some o =>
      rw [h1, h2] at hx
      simp only [Option.map_some, Option.some.injEq] at hx ⊢
      cases o' <;> cases o <;> first | rfl | (simp only [KernelObject.withoutRunLinks] at hx; cases hx)

/-- **A wake keeps every id's kind**: it rewrites the woken thread's TCB and
run-queue links. -/
theorem wakeThread_kindsAgree (st : SystemState) (tid : SeLe4n.ThreadId) (c : CoreId) :
    kindsAgree (wakeThread st tid c).1 st := by
  rw [wakeThread_state_eq_enqueue]
  unfold enqueueRunnableOnCore
  split
  · next tcb h _ =>
    split
    · exact fun _ => rfl
    · intro x
      have k := kindsAgree_of_offRunLinks (SystemState.runEnqueueAdmitted_objectsAgreeOffRunLinks
        (st.rewriteObject tid.toObjId (.tcb (tcb.setIpcState .ready))
          (SystemState.rewriteAdmissible_tcb h _)) (determineTargetCore st tid) tid
        tcb.boostedPriority) x
      refine k.trans ?_
      show ((st.objects.insert tid.toObjId (.tcb (tcb.setIpcState .ready)))[x]?).map _ = _
      rw [ObjectStore.getElem?_insert']
      by_cases hE : tid.toObjId = x
      · subst hE
        simp only [beq_self_eq_true, ↓reduceIte, Option.map_some]
        rw [(SystemState.getTcb?_eq_some_iff st tid tcb).mp h]; rfl
      · simp only [beq_iff_eq, hE, ↓reduceIte]
  · exact fun _ => rfl

/-- The migrated cleanup refuses as the checked cleanup does: the migration
never refuses. -/
theorem cleanupPreReceiveDonationMigrated_refusal (st : SystemState) (receiver : SeLe4n.ThreadId) :
    refusalOf (cleanupPreReceiveDonationMigrated st receiver) =
      cleanupPreReceiveRefusal? st receiver := by
  rw [← cleanupPreReceiveDonationChecked_refusal]
  unfold cleanupPreReceiveDonationMigrated
  cases cleanupPreReceiveDonationChecked st receiver <;> rfl

/-- The replenishment migration keeps what the receive reads: it writes only
release links. -/
theorem preReceiveReturnMigration_receiveReadsKept (st stClean : SystemState)
    (receiver : SeLe4n.ThreadId) :
    receiveReadsKept (preReceiveReturnMigration st stClean receiver) stClean := by
  unfold preReceiveReturnMigration
  split
  · exact receiveReadsKept_of_offReleaseLinks (migrateSchedContextReplenishment_agree _ _ _ _)
  · exact .refl _

/-- **The migrated cleanup keeps what the receive reads.** -/
theorem cleanupPreReceiveDonationMigrated_receiveReadsKept {st st' : SystemState}
    {receiver : SeLe4n.ThreadId}
    (h : cleanupPreReceiveDonationMigrated st receiver = .ok st') : receiveReadsKept st' st := by
  unfold cleanupPreReceiveDonationMigrated at h
  split at h
  · cases h
  · next stClean hC =>
    cases h
    exact (preReceiveReturnMigration_receiveReadsKept _ _ _).trans
      (cleanupPreReceiveDonationChecked_receiveReadsKept hC)

/-- **A thread store refuses exactly when the thread does not look up.** -/
theorem storeTcbIpcStateAndMessage_refusal (st : SystemState) (tid : SeLe4n.ThreadId)
    (s : ThreadIpcState) (m : Option IpcMessage) :
    refusalOf (storeTcbIpcStateAndMessage st tid s m) =
      if (lookupTcb st tid).isSome then none else some .objectNotFound := by
  unfold storeTcbIpcStateAndMessage
  cases h : lookupTcb st tid with
  | none => unfold modifyTcb; rw [h]; rfl
  | some t => rw [modifyTcb_eq_stored _ h]; rfl

/-- A thread store keeps every id's kind. -/
theorem storeTcbIpcStateAndMessage_kindsAgree {st st' : SystemState} {tid : SeLe4n.ThreadId}
    {s : ThreadIpcState} {m : Option IpcMessage}
    (h : storeTcbIpcStateAndMessage st tid s m = .ok st') : kindsAgree st' st := by
  unfold storeTcbIpcStateAndMessage at h
  cases hT : lookupTcb st tid with
  | none => unfold modifyTcb at h; rw [hT] at h; cases h
  | some t =>
    rw [modifyTcb_eq_stored _ hT] at h
    cases h
    exact kindsAgree_storedState (o0 := .tcb t) (lookupTcb_some_objects _ _ _ hT) rfl

end SeLe4n.Kernel
