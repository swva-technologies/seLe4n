/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.ReplyPopWritten
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyRecv

/-!
# The reply-receive's pop, written for every shape

WS-SX SX53.3 (no specification fallback): the pop a reply-receive makes after
its reply leg (`replyRecvPopDonation`, seL4-MCS's `reply_pop` on the
`ReplyRecv` path) as one in-place router (`replyRecvPopWritten`).  It is the
reply's written pop (`replyPopWritten`) save one branch: a donation handed
back from a holder is settled and the holder is not descheduled here, since the
receive leg that follows deschedules it (`popDonationSettledInPlace`).  What the
pop hands back to the receive leg is read off the same objects as a code
(`replyRecvPopReturnedCode`), so the router builds nothing.  It is the
specification's pop wherever the reply's pop refuses nothing
(`replyRecvPopDonation_written`).
-/

namespace SeLe4n.Kernel
open SeLe4n.Model SeLe4n.Kernel.RobinHood SeLe4n.Kernel.Concurrency

/-- **The reply-receive's pop, written**: `replyPopWritten` with the donation
from a holder settled on `home` and its holder left for the receive leg
(`popDonationSettledInPlace`). -/
@[noinline] def replyRecvPopWritten (st : SystemState) (rid : SeLe4n.ReplyId) (c : SeLe4n.ThreadId)
    (home : CoreId) : SystemState :=
  match st.getReply? rid with
  | some rp =>
    match rp.next with
    | some (.head s) =>
      match st.getSchedContext? s with
      | some sc =>
        if (match sc.scReply with
            | some h => h.val == rid.val
            | none => false) then
          match sc.boundThreadCode with
          | 0 =>
            if recipientAcceptableCode st c then
              SchedContextOps.settleReturnedContext (returnUnheldSchedContextInPlace st c s) home s
            else severUnheldSchedContextInPlace st s
          | h@(_ + 1) =>
            if recipientAcceptableCode st c then
              popDonationSettledInPlace st c ⟨h⟩ s home
            else keepDonatedSchedContextInPlace st ⟨h⟩ s
        else st
      | none => st
    | _ => st
  | none => st

/-- **What the reply-receive's pop hands back, as a code**: the holder's id
where the pop returns a donated context from its holder to the answered caller
`c`, 0 otherwise.  Out of line, the state borrowed. -/
@[noinline] def replyRecvPopReturnedCode (st : @& SystemState) (rid : SeLe4n.ReplyId)
    (c : SeLe4n.ThreadId) : Nat :=
  match st.getReply? rid with
  | some rp =>
    match rp.next with
    | some (.head s) =>
      match st.getSchedContext? s with
      | some sc =>
        if (match sc.scReply with
            | some h => h.val == rid.val
            | none => false) then
          match sc.boundThreadCode with
          | 0 => 0
          | h@(_ + 1) => if recipientAcceptableCode st c then h else 0
        else 0
      | none => 0
    | _ => 0
  | none => 0

/-- What the reply-receive's pop hands back, as the specification states it:
the returned context and its holder where the pop returns a donation from a
holder. -/
noncomputable def replyRecvPopReturned? (st : SystemState) (rid : SeLe4n.ReplyId)
    (c : SeLe4n.ThreadId) : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId) :=
  match st.getReply? rid with
  | some rp =>
    match rp.next with
    | some (.head s) =>
      match st.getSchedContext? s with
      | some sc =>
        if (match sc.scReply with
            | some h => h.val == rid.val
            | none => false) then
          match sc.boundThreadCode with
          | 0 => none
          | h@(_ + 1) => if recipientAcceptableCode st c then some (s, ⟨h⟩) else none
        else none
      | none => none
    | _ => none
  | none => none

/-- The code reads the returned holder: nonzero exactly where something is
handed back, and then the holder's id. -/
theorem replyRecvPopReturned?_of_code (st : SystemState) (rid : SeLe4n.ReplyId)
    (c : SeLe4n.ThreadId) :
    (replyRecvPopReturned? st rid c).isSome = (replyRecvPopReturnedCode st rid c != 0) ∧
      ((replyRecvPopReturned? st rid c).map Prod.snd).getD c =
        (if replyRecvPopReturnedCode st rid c = 0 then c
         else ⟨replyRecvPopReturnedCode st rid c⟩) := by
  unfold replyRecvPopReturned? replyRecvPopReturnedCode
  split <;> try (simp; done)
  split <;> try (simp; done)
  split <;> try (simp; done)
  split <;> try (simp; done)
  split <;> try (simp; done)
  split
  · simp
  · cases recipientAcceptableCode st c <;> simp

/-- **The reply-receive's pop is the written pop** wherever the reply's pop
refuses nothing (`replyPopRefusal?`) and the answered caller is a thread. -/
theorem replyRecvPopDonation_written (st : SystemState) (rid : SeLe4n.ReplyId)
    (c : SeLe4n.ThreadId) (hCRes : c.isReserved = false)
    (hOk : replyPopRefusal? st rid c = none) :
    replyRecvPopDonation rid c st =
      .ok (replyRecvPopReturned? st rid c,
        replyRecvPopWritten st rid c (determineTargetCore st c)) := by
  obtain ⟨cv, hCV⟩ := Option.isSome_iff_exists.mp
    ((SeLe4n.ThreadId.toValid?_isSome_iff c).mpr (by simpa using hCRes))
  unfold replyRecvPopWritten replyRecvPopReturned?
  cases hRp : st.getReply? rid with
  | none =>
    have hC : replyFrameHeadContext? st rid = none := by
      unfold replyFrameHeadContext?; rw [hRp]
    unfold replyRecvPopDonation
    rw [replyFrameHeadHolder?_of_no_head _ _ hC]
    dsimp only
    rw [popUnheldReplyHead_of_no_head _ _ _ _ hC]
  | some rp =>
    dsimp only
    obtain ⟨nx, hNx⟩ : ∃ nx, rp.next = nx := ⟨_, rfl⟩
    have hNoCtx : replyFrameHeadContext? st rid = none →
        replyRecvPopDonation rid c st = .ok (none, st) := fun hC => by
      unfold replyRecvPopDonation
      rw [replyFrameHeadHolder?_of_no_head _ _ hC]
      dsimp only
      rw [popUnheldReplyHead_of_no_head _ _ _ _ hC]
    have hNoHead : (∀ s, nx ≠ some (.head s)) →
        replyRecvPopDonation rid c st = .ok (none, st) := by
      intro hn
      apply hNoCtx
      unfold replyFrameHeadContext?; rw [hRp]
      dsimp only
      rw [hNx]
      rcases nx with _ | ⟨_ | _⟩
      · rfl
      · rfl
      · exact absurd rfl (hn _)
    rcases nx with _ | ⟨f | s⟩
    · simp only [hNx]; exact hNoHead (fun _ e => by cases e)
    · simp only [hNx]; exact hNoHead (fun _ e => by cases e)
    simp only [hNx]
    cases hSc : st.getSchedContext? s with
    | none =>
      apply hNoCtx
      unfold replyFrameHeadContext?; rw [hRp]; dsimp only; rw [hNx]; dsimp only; rw [hSc]
    | some sc =>
    dsimp only
    have hCtxNone : (sc.scReply == some rid) = false → replyFrameHeadContext? st rid = none := by
      intro hT
      unfold replyFrameHeadContext?; rw [hRp]; dsimp only; rw [hNx]; dsimp only; rw [hSc]
      dsimp only; rw [if_neg (by simp [hT])]
    cases hS : sc.scReply with
    | none =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hNoCtx (hCtxNone (by rw [hS]; rfl))
    | some hh =>
    by_cases hEq : ¬ hh = rid
    · have hv : (hh.val == rid.val) = false := by
        cases hh; cases rid; simp only [beq_eq_false_iff_ne, ne_eq]
        intro e; exact hEq (by rw [e])
      simp only [hv, Bool.false_eq_true, ↓reduceIte]
      exact hNoCtx (hCtxNone (by rw [hS]; simp [hEq]))
    simp only [Classical.not_not] at hEq
    rw [hEq] at hS
    simp only [hEq, beq_self_eq_true, ↓reduceIte]
    have hSR : sc.scReply = some rid := hS
    have hC : replyFrameHeadContext? st rid = some s := by
      unfold replyFrameHeadContext?; rw [hRp]; dsimp only; rw [hNx]; dsimp only; rw [hSc]
      dsimp only; rw [if_pos (by simp [hS])]
    have hOuter := replyStackOuterCaller?_at_head hRp hNx hSc hSR
    have hHolder : replyFrameHeadHolder? st rid = (sc.boundThread).map (fun h => (s, h)) := by
      unfold replyFrameHeadHolder?; rw [hC]; simp only [hSc, Option.bind_some]
      cases sc.boundThread <;> rfl
    unfold replyPopRefusal? at hOk
    unfold replyRecvPopDonation
    cases hB : sc.boundThreadCode with
    | zero =>
      have hBT : sc.boundThread = none := by
        simp only [SchedContext.boundThread, hB, SeLe4n.ThreadId.ofLinkCode_zero]
      rw [hHolder, hBT] at hOk
      rw [hHolder, hBT]
      simp only [Option.map_none] at hOk ⊢
      rw [hC] at hOk
      dsimp only at hOk
      rw [hOuter] at hOk
      by_cases hK : popOuterRefusalCode st rid rp = 0
      · rw [if_pos hK] at hOk
        dsimp only at hOk
        unfold popUnheldReplyHead
        rw [hC]
        dsimp only
        rw [← recipientAcceptableCode_eq] at hOk ⊢
        by_cases hA : recipientAcceptableCode st c = true
        · rw [if_pos hA] at hOk
          simp only [hA, ↓reduceIte]
          rw [returnUnheld_written c hRp hNx hSc hSR hK hOk]
        · rw [if_neg hA] at hOk
          simp only [hA, Bool.false_eq_true, ↓reduceIte]
          rw [severUnheld_written hRp hNx hSc hSR hK hB]
      · rw [if_neg hK] at hOk; cases hOk
    | succ k =>
      have hBT : sc.boundThread = some ⟨k + 1⟩ := by
        simp only [SchedContext.boundThread, hB, SeLe4n.ThreadId.ofLinkCode]; rfl
      rw [hHolder, hBT] at hOk
      rw [hHolder, hBT]
      simp only [Option.map_some] at hOk ⊢
      obtain ⟨hv, hV⟩ := Option.isSome_iff_exists.mp
        ((SeLe4n.ThreadId.toValid?_isSome_iff (⟨k + 1⟩ : SeLe4n.ThreadId)).mpr
          (by simp [SeLe4n.ThreadId.isReserved]))
      rw [hV] at hOk
      rw [hV, hCV]
      dsimp only at hOk ⊢
      rw [hOuter] at hOk
      by_cases hK : popOuterRefusalCode st rid rp = 0
      · rw [if_pos hK] at hOk
        dsimp only at hOk
        rw [← recipientAcceptableCode_eq] at hOk ⊢
        by_cases hA : recipientAcceptableCode st c = true
        · rw [if_pos hA] at hOk
          simp only [hA, ↓reduceIte]
          rw [returnDonated_written ⟨k + 1⟩ c hRp hNx hSc hSR hK hOk]
          rfl
        · rw [if_neg hA] at hOk
          simp only [hA, Bool.false_eq_true, ↓reduceIte]
          rw [keepDonated_written ⟨k + 1⟩ hRp hNx hSc hSR hK hOk]
      · rw [if_neg hK] at hOk; cases hOk

end SeLe4n.Kernel
