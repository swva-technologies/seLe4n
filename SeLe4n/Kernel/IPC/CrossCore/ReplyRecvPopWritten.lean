/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.ReplyPopDelivered
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyRecv
import SeLe4n.Kernel.IPC.CrossCore.ReplyPopLegRefusal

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

/-- **The reply-receive's pop refuses as the reply's pop does** on a caller that
is a thread: its refusal is `replyPopRefusal?`. -/
theorem replyRecvPopDonation_refusal (st : SystemState) (rid : SeLe4n.ReplyId)
    (c : SeLe4n.ThreadId) (hCRes : c.isReserved = false) :
    refusalOf (replyRecvPopDonation rid c st) = replyPopRefusal? st rid c := by
  obtain ⟨cv, hCV⟩ := Option.isSome_iff_exists.mp
    ((SeLe4n.ThreadId.toValid?_isSome_iff c).mpr (by simpa using hCRes))
  have hcv : cv.val = c := SeLe4n.ThreadId.toValid?_some_val_eq c cv hCV
  have h := applyReplyDonationOnCore_refusal st rid cv (determineTargetCore st c) false bootCoreId
  rw [hcv] at h
  rw [← h]
  unfold replyRecvPopDonation applyReplyDonationOnCore
  cases replyFrameHeadHolder? st rid with
  | none =>
    dsimp only
    rw [hcv]
    cases popUnheldReplyHead st rid c (determineTargetCore st c) <;> rfl
  | some p =>
    obtain ⟨scId, holder⟩ := p
    dsimp only
    cases hV : SeLe4n.ThreadId.toValid? holder with
    | none => rfl
    | some hv =>
      have hvv : hv.val = holder := SeLe4n.ThreadId.toValid?_some_val_eq holder hv hV
      dsimp only
      rw [hCV, hvv]
      dsimp only
      rw [hcv]
      split
      · cases returnDonatedSchedContextResolved st holder scId c <;> rfl
      · cases keepDonatedSchedContextResolved st holder scId <;> rfl

/-- **The reply-receive's pop refusal, read on its entry state**: where the
caller's reply link names the answered reply, the reply's pop refusal read
before the leg (`replyPopRefusalPre?`); nothing otherwise. -/
noncomputable def replyRecvEntryPopRefusal? (st : SystemState) (rid : SeLe4n.ReplyId)
    (c : SeLe4n.ThreadId) : Option KernelError :=
  if answeredReplyObject? st c = some rid then
    (if replyPopRefusalCode st rid c = 0 then none
     else some (popRefusalError (replyPopRefusalCode st rid c)))
  else none

/-- The entry refusal is the reply's pop refusal read on the entry state. -/
theorem replyRecvEntryPopRefusal?_eq (st : SystemState) (rid : SeLe4n.ReplyId)
    (c : SeLe4n.ThreadId) :
    replyRecvEntryPopRefusal? st rid c =
      if answeredReplyObject? st c = some rid then replyPopRefusalPre? st rid c else none := by
  unfold replyRecvEntryPopRefusal?
  rw [← replyPopRefusalCode_eq]
  split
  · split
    · next h => rw [h]; rfl
    · next h => rw [popRefusalOfCode_of_ne_zero h]
  · rfl

/-- What the reply leg reads of its caller where it succeeds: the caller's TCB,
blocked on the reply, a thread, its reply link some reply, the message within
bounds. -/
theorem endpointReplyOnCore_ok_facts {replier c : SeLe4n.ThreadId} {msg : IpcMessage}
    {core : CoreId} {st st1 : SystemState} {x : Option (CoreId × SgiKind)}
    (h : endpointReplyOnCore replier c msg core st = (st1, .ok x)) :
    ∃ ct ep server? r, st.objects[c.toObjId]? = some (.tcb ct) ∧
      ct.ipcState = .blockedOnReply ep server? ∧ ct.replyObject = some r ∧
      c.isReserved = false ∧ ¬ msg.registers.size > maxMessageRegisters := by
  rw [endpointReplyOnCore_eq_checked] at h
  unfold endpointReplyOnCoreChecked at h
  split at h
  · cases h
  next hSz =>
  cases hL : lookupTcb st c with
  | none => rw [hL] at h; cases h
  | some ct =>
    rw [hL] at h
    dsimp only at h
    obtain ⟨hRes, hTc, -, -⟩ := lookupTcb_facts hL
    split at h
    · next ep s hI =>
      split at h
      · cases h
      · next r hR =>
        exact ⟨ct, ep, s, r, (SystemState.getTcb?_eq_some_iff _ _ _).mp hTc, hI, hR, hRes, hSz⟩
    · cases h

/-- **A pop that refuses on the entry state refuses after the leg**: the
reply-receive's pop on the state its leg leaves answers the refusal read on the
entry state (`replyRecvEntryPopRefusal?`). -/
theorem replyRecvPopDonation_leg_refused {replier c : SeLe4n.ThreadId} {msg : IpcMessage}
    {core : CoreId} {st st1 : SystemState} {x : Option (CoreId × SgiKind)}
    {rid : SeLe4n.ReplyId} {e : KernelError}
    (h : endpointReplyOnCore replier c msg core st = (st1, .ok x))
    (hE : replyRecvEntryPopRefusal? st rid c = some e) :
    replyRecvPopDonation rid c st1 = .error e := by
  obtain ⟨ct, ep, server?, r, hT, hIpc, hR, hCRes, hSz⟩ := endpointReplyOnCore_ok_facts h
  have hTc : st.getTcb? c = some ct := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  rw [replyRecvEntryPopRefusal?_eq] at hE
  split at hE
  · next hA =>
    have hRO : ct.replyObject = some rid := by
      simpa [answeredReplyObject?, hTc] using hA
    have hS1 := replyOnCore_eq_storeLegAll st replier c server? ct ep rid msg core hSz hT hIpc
      hRO hCRes (storeLeavesIndexAndTypes_of_getTcb? hTc)
    rw [hS1] at h
    cases h
    obtain ⟨rp, hRp⟩ : ∃ rp, st.getReply? rid = some rp := by
      cases hq : st.getReply? rid with
      | some rp => exact ⟨rp, rfl⟩
      | none =>
        have hC : replyFrameHeadContext? st rid = none := by
          unfold replyFrameHeadContext?; rw [hq]
        unfold replyPopRefusalPre? at hE
        rw [replyFrameHeadHolder?_of_no_head st rid hC, hC] at hE
        cases hE
    obtain ⟨sc, hN⟩ := replyPopRefusalPre?_head hE hRp
    have hK := storeReplyLeg_popReadsKept st c ct rid rp msg server? sc hT
      ((SystemState.getReply?_eq_some_iff _ _ _).mp hRp) hN
    have hRid : ∀ y, st.getReply? rid = some y → ∀ f, y.next ≠ some (.frame f) := by
      intro y hy f; rw [hRp] at hy; cases hy; rw [hN]; simp
    refine except_eq_error_of_refusalOf ?_
    rw [replyRecvPopDonation_refusal _ _ _ hCRes, hK.replyPopRefusal? hRid, hE]
  · cases hE

/-- **Where the entry state reads no pop refusal, the pop after the leg is the
written pop.** -/
theorem replyRecvPopDonation_leg_written {c : SeLe4n.ThreadId} {msg : IpcMessage}
    {st : SystemState} {ct : TCB} {server? : Option SeLe4n.ThreadId} {rid : SeLe4n.ReplyId}
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hCRes : c.isReserved = false) (hPre : replyPopRefusalPre? st rid c = none) :
    replyRecvPopDonation rid c ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c server?) =
      .ok (replyRecvPopReturned? ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c server?) rid c,
        replyRecvPopWritten ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c server?) rid c
          (determineTargetCore ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c server?) c)) :=
  replyRecvPopDonation_written _ rid c hCRes (replyPopRefusal?_leg_none st c ct rid msg server? hT hPre)

/-- A pop that succeeds after the leg read no refusal on the entry state. -/
theorem replyRecvEntryPopRefusal?_none_of_pop {replier c : SeLe4n.ThreadId} {msg : IpcMessage}
    {core : CoreId} {st st1 : SystemState} {x : Option (CoreId × SgiKind)}
    {rid : SeLe4n.ReplyId} {r : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId) × SystemState}
    (h : endpointReplyOnCore replier c msg core st = (st1, .ok x))
    (hP : replyRecvPopDonation rid c st1 = .ok r) :
    replyRecvEntryPopRefusal? st rid c = none := by
  cases hE : replyRecvEntryPopRefusal? st rid c with
  | none => rfl
  | some e => rw [replyRecvPopDonation_leg_refused h hE] at hP; cases hP

/-- A frame that heads no context returns no donation. -/
theorem replyRecvPopReturned?_of_headContext_none {st : SystemState} {rid : SeLe4n.ReplyId}
    (c : SeLe4n.ThreadId) (hH : replyFrameHeadContext? st rid = none) :
    replyRecvPopReturned? st rid c = none := by
  unfold replyFrameHeadContext? at hH
  unfold replyRecvPopReturned?
  cases hq : st.getReply? rid with
  | none => rfl
  | some rp =>
    rw [hq] at hH; dsimp only at hH ⊢
    split
    · next s hN =>
      rw [hN] at hH; dsimp only at hH
      cases hs : st.getSchedContext? s with
      | none => rfl
      | some sc =>
        rw [hs] at hH; dsimp only at hH ⊢
        cases hr : sc.scReply with
        | none => rfl
        | some h =>
          rw [hr] at hH
          by_cases hv : h.val = rid.val
          · have : h = rid := by cases h; cases rid; simp only at hv; rw [hv]
            subst this; simp at hH
          · simp [hv]
    · rfl

/-- The returned donation reads the same on a state that keeps the pop's
reads. -/
theorem ReplyPopReadsKept.replyRecvPopReturned? {s' s : SystemState} {c : SeLe4n.ThreadId}
    {rid : SeLe4n.ReplyId} (h : ReplyPopReadsKept s' s c rid) :
    SeLe4n.Kernel.replyRecvPopReturned? s' rid c = SeLe4n.Kernel.replyRecvPopReturned? s rid c := by
  have hA : recipientAcceptableCode s' c = recipientAcceptableCode s c := by
    rw [recipientAcceptableCode_eq, recipientAcceptableCode_eq, h.donationRecipientAcceptable]
  unfold SeLe4n.Kernel.replyRecvPopReturned?
  cases hx : s.getReply? rid with
  | none => rw [h.reply_none hx]
  | some x =>
    obtain ⟨y, hy, hn, _⟩ := h.reply_some hx
    rw [hy]; dsimp only; rw [hn]
    split
    · next sId _ => rw [h.sc sId, hA]
    · rfl

/-- **The reply-receive's returned donation reads the same before and after the
reply leg**, so the compiled route reads it on the entry state. -/
theorem replyRecvPopReturned?_leg (st : SystemState) (c : SeLe4n.ThreadId) (ct : TCB)
    (rid : SeLe4n.ReplyId) (msg : IpcMessage) (server? : Option SeLe4n.ThreadId)
    (hT : st.objects[c.toObjId]? = some (.tcb ct)) :
    replyRecvPopReturned? ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c server?) rid c =
      replyRecvPopReturned? st rid c := by
  cases hq : st.getReply? rid with
  | none =>
    have h := storeReplyLeg_getReply?_none st c ct rid msg server? hT hq
    unfold replyRecvPopReturned?; rw [h, hq]
  | some rp =>
  have hRo : st.objects[rid.toObjId]? = some (.reply rp) :=
    (SystemState.getReply?_eq_some_iff _ _ _).mp hq
  cases hH : replyFrameHeadContext? st rid with
  | none =>
    rw [replyRecvPopReturned?_of_headContext_none c hH,
      replyRecvPopReturned?_of_headContext_none c
        (storeReplyLeg_headContext_none st c ct rid rp msg server? hT hRo hH)]
  | some sc =>
    obtain ⟨r, _, hR, hN, _, _⟩ := replyFrameHeadContext?_eq_some hH
    have hRp : st.getReply? rid = some rp := (SystemState.getReply?_eq_some_iff _ _ _).mpr hRo
    rw [hRp] at hR; cases hR
    exact (storeReplyLeg_popReadsKept st c ct rid rp msg server? sc hT hRo hN).replyRecvPopReturned?

end SeLe4n.Kernel
