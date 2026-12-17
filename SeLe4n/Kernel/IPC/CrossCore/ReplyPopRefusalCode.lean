/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.ReplyPopLegRefusal
import SeLe4n.Kernel.IPC.Operations.DonationPopInPlace

/-!
# The reply's pop refusal, read off codes

WS-SX SX53.3 (checks-first): `replyPopRefusalPre?` read as a word, every read
a code, so the compiled reply arms test it on their entry state and build
nothing (`replyPopRefusalCode`, `replyPopRefusalCode_eq`).  The word is `0`
where the pop refuses nothing, else `1` (object not found), `2` (invalid
argument 0) or `3` (illegal state): the three answers a pop gives.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- The pop's refusal a word stands for (proof view: compiled arms read
`popRefusalError`). -/
noncomputable def popRefusalOfCode : Nat → Option KernelError
  | 0 => none
  | 1 => some .objectNotFound
  | 2 => some (.invalidArgument 0)
  | _ => some .illegalState

/-- The refusal `replyStackOuterCaller?` answers at a context the answered
reply `rid` (record `rp`) heads, read off the frame below. -/
@[inline] def popOuterRefusalCode (st : SystemState) (rid : SeLe4n.ReplyId) (rp : Reply) : Nat :=
  match rp.prev with
  | none => 0
  | some b =>
    match st.getReply? b with
    | none => 1
    | some bR =>
      if !(match bR.next with
           | some (.frame f) => f.val == rid.val
           | _ => false) then 2
      else if bR.callerCode == 0 then 3
      else 0

/-- **The outer caller at a context the answered reply heads**: the frame
below's refusal, else its caller. -/
theorem replyStackOuterCaller?_at_head {st : SystemState} {rid : SeLe4n.ReplyId} {rp : Reply}
    {s : SeLe4n.SchedContextId} {sc : SchedContext}
    (hRp : st.getReply? rid = some rp) (hN : rp.next = some (.head s))
    (hSc : st.getSchedContext? s = some sc) (hSR : sc.scReply = some rid) :
    replyStackOuterCaller? st s =
      if popOuterRefusalCode st rid rp = 0 then
        .ok (SeLe4n.ThreadId.ofLinkCode (popOuterCode st rp))
      else .error ((popRefusalOfCode (popOuterRefusalCode st rid rp)).getD .illegalState) := by
  unfold replyStackOuterCaller? donationHeadOf? popOuterRefusalCode popOuterCode
  rw [hSc]; dsimp only; rw [hSR]; dsimp only; rw [hRp]; dsimp only
  rw [hN]
  simp only [bne_self_eq_false, Bool.false_eq_true, if_false]
  cases hP : rp.prev with
  | none => rfl
  | some b =>
    dsimp only
    cases hB : st.getReply? b with
    | none => rfl
    | some bR =>
      dsimp only
      have hF : (bR.next != some (.frame rid)) =
          !(match bR.next with
            | some (.frame f) => f.val == rid.val
            | _ => false) := by
        rcases bR.next with _ | (_ | f) <;> simp
        rename_i a
        obtain ⟨a⟩ := a; obtain ⟨r⟩ := rid
        by_cases h : a = r
        · simp [h]
        · have hne : (some (ReplyStackLink.frame ⟨a⟩) : Option ReplyStackLink) ≠
              some (.frame ⟨r⟩) := by simp [h]
          have h1 : (some (ReplyStackLink.frame ⟨a⟩) != some (ReplyStackLink.frame ⟨r⟩)) = true :=
            bne_iff_ne.mpr hne
          have h2 : (a == r) = false := by simpa using h
          rw [h1, h2]; rfl
      rw [hF]
      by_cases hc : (match bR.next with
            | some (.frame f) => f.val == rid.val
            | _ => false) = true
      · simp only [hc, Bool.not_true, Bool.false_eq_true, if_false]
        by_cases h0 : bR.callerCode = 0
        · simp [h0, Reply.caller, popRefusalOfCode]
        · have : (bR.callerCode == 0) = false := by simpa using h0
          simp only [this, Bool.false_eq_true, if_false, if_true, Reply.caller]
          cases h1 : SeLe4n.ThreadId.ofLinkCode bR.callerCode with
          | none => exact absurd ((SeLe4n.ThreadId.ofLinkCode_eq_none_iff _).mp h1) h0
          | some o => rfl
      · simp only [Bool.not_eq_true] at hc
        simp [hc, popRefusalOfCode]

/-- `donationRecipientAcceptable`, read off the recipient's context code. -/
@[inline] def recipientAcceptableCode (st : SystemState) (c : SeLe4n.ThreadId) : Bool :=
  c.isReserved ||
    (match st.getTcb? c with
     | none => true
     | some t => t.scBindingScCode == 0)

theorem recipientAcceptableCode_eq (st : SystemState) (c : SeLe4n.ThreadId) :
    recipientAcceptableCode st c = donationRecipientAcceptable st c := by
  unfold recipientAcceptableCode donationRecipientAcceptable lookupTcb
  cases hr : c.isReserved
  · simp only [Bool.false_or, Bool.false_eq_true, if_false]
    cases st.getTcb? c with
    | none => rfl
    | some t =>
      dsimp only
      have := TCB.schedContextBinding_eq_unbound_iff t
      cases hb : t.schedContextBinding <;> rw [hb] at this
      · rw [this.mp rfl]; rfl
      all_goals
        have h0 : (t.scBindingScCode == 0) = false := by simpa using this
        rw [h0]; rfl
  · rfl

/-- Whether `lookupTcb` finds no thread, read off the store. -/
@[inline] def tcbAbsentCode (st : SystemState) (t : SeLe4n.ThreadId) : Bool :=
  t.isReserved || (st.getTcb? t).isNone

theorem tcbAbsentCode_eq (st : SystemState) (t : SeLe4n.ThreadId) :
    tcbAbsentCode st t = (lookupTcb st t).isNone := by
  unfold tcbAbsentCode lookupTcb
  cases t.isReserved <;> rfl

/-- `outerCallerAcceptableAfterReply`, the outer caller given as its code. -/
@[inline] def afterReplyAcceptableCode (st : SystemState) (c server owner : SeLe4n.ThreadId)
    (o : Nat) : Bool :=
  if o == 0 then true
  else if o == c.val then false
  else outerCallerAcceptableCode st server owner o

theorem afterReplyAcceptableCode_eq (st : SystemState) (c server owner : SeLe4n.ThreadId)
    (o : Nat) :
    afterReplyAcceptableCode st c server owner o =
      outerCallerAcceptableAfterReply st c server owner (SeLe4n.ThreadId.ofLinkCode o) := by
  unfold afterReplyAcceptableCode
  by_cases h0 : o = 0
  · subst h0; rfl
  · have hS : SeLe4n.ThreadId.ofLinkCode o = some ⟨o⟩ := by
      unfold SeLe4n.ThreadId.ofLinkCode; simp [h0]
    rw [hS]
    simp only [outerCallerAcceptableAfterReply, beq_iff_eq, h0, if_false]
    by_cases hc : o = c.val
    · have : (⟨o⟩ : SeLe4n.ThreadId) = c := by cases c; simp_all
      simp [hc]
    · have hne : (⟨o⟩ : SeLe4n.ThreadId) ≠ c := by cases c; simp_all
      simp only [hc, if_false, hne]
      rw [outerCallerAcceptableCode_eq, hS]

/-- `heldPopOuter?`, the outer caller given and answered as its code. -/
@[inline] def heldPopOuterCode (st : SystemState) (holder : SeLe4n.ThreadId) (o : Nat) : Nat :=
  match st.getTcb? holder with
  | some ht => if ht.scBindingScCode == 0 || ht.scBindingOwnerCode == 0 then 0 else o
  | none => o

theorem heldPopOuterCode_eq (st : SystemState) (holder : SeLe4n.ThreadId) (o : Nat) :
    SeLe4n.ThreadId.ofLinkCode (heldPopOuterCode st holder o) =
      heldPopOuter? st holder (SeLe4n.ThreadId.ofLinkCode o) := by
  unfold heldPopOuterCode heldPopOuter? heldPopOwner?
  cases st.getTcb? holder with
  | none => rfl
  | some ht =>
    dsimp only
    have := TCB.schedContextBinding_not_isDonated ht
    cases hd : ht.schedContextBinding.isDonated <;> rw [hd] at this <;>
      simp only [Bool.not_false, Bool.not_true] at this <;> rw [← this] <;> rfl

/-- **The pop's checks after its outer caller**, read off codes: the context
`s` the answered reply heads, its holder's code `h` (`0`: no holder) and the
outer caller's code `o`, answered as `popRefusalOfCode`'s word. -/
@[inline] def replyPopCheckCode (st : SystemState) (c : SeLe4n.ThreadId)
    (s : SeLe4n.SchedContextId) (h o : Nat) : Nat :=
  if h == 0 then
    if recipientAcceptableCode st c then
      if s.val == 0 then 3
      else if !afterReplyAcceptableCode st c c c o then 2
      else if tcbAbsentCode st c then 1
      else 0
    else 0
  else
    if recipientAcceptableCode st c then
      if !afterReplyAcceptableCode st c ⟨h⟩ c o then 2
      else if tcbAbsentCode st c then 1
      else if tcbAbsentCode st ⟨h⟩ then 1
      else 0
    else
      if !afterReplyAcceptableCode st c ⟨h⟩ ⟨h⟩ (heldPopOuterCode st ⟨h⟩ o) then 2
      else
        match st.getTcb? ⟨h⟩ with
        | none => 1
        | some ht => if !SeLe4n.SchedContextId.linkIs ht.scBindingScCode s then 2 else 0

section HeadFacts

variable {st : SystemState} {rid : SeLe4n.ReplyId} {rp : Reply} {s : SeLe4n.SchedContextId}
  {sc : SchedContext}

theorem donationHeadOf?_at_head (hRp : st.getReply? rid = some rp)
    (hN : rp.next = some (.head s)) (hSR : sc.scReply = some rid) :
    donationHeadOf? st s sc = .ok (some (rid, rp)) := by
  unfold donationHeadOf?
  rw [hSR]
  simp only [hRp, hN, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

theorem popPrevPresent_of_outer (hK : popOuterRefusalCode st rid rp = 0) :
    (match rp.prev with
     | some p => (st.getReply? p).isSome
     | none => true) = true := by
  unfold popOuterRefusalCode at hK
  cases hP : rp.prev with
  | none => rfl
  | some b =>
    rw [hP] at hK
    dsimp only at hK ⊢
    cases hB : st.getReply? b with
    | none => rw [hB] at hK; cases hK
    | some _ => rfl

end HeadFacts

section HeadBranches

variable {st : SystemState} {rid : SeLe4n.ReplyId} {rp : Reply} {s : SeLe4n.SchedContextId}
  {sc : SchedContext} {c : SeLe4n.ThreadId} {o : Nat}

/-- The unheld pop's refusal, read off codes. -/
theorem replyPopCheckCode_unheld (hRp : st.getReply? rid = some rp)
    (hN : rp.next = some (.head s)) (hSc : st.getSchedContext? s = some sc)
    (hSR : sc.scReply = some rid) (hK : popOuterRefusalCode st rid rp = 0)
    (hB : sc.boundThreadCode = 0) :
    popRefusalOfCode (replyPopCheckCode st c s 0 o) =
      if donationRecipientAcceptable st c then
        returnUnheldRefusalPre? st c s c (SeLe4n.ThreadId.ofLinkCode o)
      else severUnheldRefusal? st s := by
  have hD := donationHeadOf?_at_head hRp hN hSR
  have hPres : ∀ b, rp.prev = some b → (st.getReply? b).isSome = true := by
    intro b hP; have := popPrevPresent_of_outer hK; rw [hP] at this; exact this
  unfold replyPopCheckCode
  simp only [beq_self_eq_true, if_true, recipientAcceptableCode_eq, afterReplyAcceptableCode_eq,
    tcbAbsentCode_eq]
  cases hA : donationRecipientAcceptable st c
  · simp only [Bool.false_eq_true, if_false]
    unfold severUnheldRefusal?
    rw [hSc]; dsimp only
    simp only [hB, bne_self_eq_false, Bool.false_eq_true, if_false, hD]
    obtain ⟨x, hP⟩ : ∃ x, rp.prev = x := ⟨_, rfl⟩
    simp only [hP]
    rcases x with _ | b
    · rfl
    · simp only [hPres b hP]; rfl
  · simp only [if_true]
    unfold returnUnheldRefusalPre?
    rw [hSc]; dsimp only
    simp only [hB, bne_self_eq_false, Bool.false_eq_true, if_false, hD, hA, Bool.not_true]
    obtain ⟨x, hP⟩ : ∃ x, rp.prev = x := ⟨_, rfl⟩
    simp only [hP]
    rcases x with _ | b
    all_goals (repeat' split) <;> first
      | rfl
      | (exfalso; rename_i heq h; cases heq <;> first | cases h | (rw [hPres _ hP] at h; cases h))

theorem scId?_isEqSome_eq_linkIs (t : TCB) (s : SeLe4n.SchedContextId) :
    t.schedContextBinding.scId?.isEqSome s = SeLe4n.SchedContextId.linkIs t.scBindingScCode s := by
  unfold TCB.schedContextBinding SchedContextBinding.ofCodes SeLe4n.SchedContextId.linkIs
  obtain ⟨sv⟩ := s
  cases t.scBindingScCode with
  | zero => rfl
  | succ k =>
    dsimp only
    split <;>
    · simp only [SchedContextBinding.scId?, Option.isEqSome]
      apply Bool.eq_iff_iff.mpr
      simp

/-- The held pop's refusal (returned or kept), read off codes. -/
theorem replyPopCheckCode_held {h : Nat} (hRp : st.getReply? rid = some rp)
    (hN : rp.next = some (.head s)) (hSc : st.getSchedContext? s = some sc)
    (hSR : sc.scReply = some rid) (hK : popOuterRefusalCode st rid rp = 0)
    (hB : sc.boundThreadCode = h) (h0 : h ≠ 0) :
    popRefusalOfCode (replyPopCheckCode st c s h o) =
      if donationRecipientAcceptable st c then
        returnDonatedRefusalPre? st c ⟨h⟩ s c (SeLe4n.ThreadId.ofLinkCode o)
      else keepDonatedRefusalPre? st c ⟨h⟩ s (SeLe4n.ThreadId.ofLinkCode o) := by
  have hD := donationHeadOf?_at_head hRp hN hSR
  have hPres : ∀ b, rp.prev = some b → (st.getReply? b).isSome = true := by
    intro b hP; have := popPrevPresent_of_outer hK; rw [hP] at this; exact this
  have hBT : sc.boundThread = some ⟨h⟩ := by
    simp only [SchedContext.boundThread, hB]
    unfold SeLe4n.ThreadId.ofLinkCode; simp [h0]
  have hR : (⟨h⟩ : SeLe4n.ThreadId).isReserved = false := by
    simp [SeLe4n.ThreadId.isReserved, h0]
  have hL : lookupTcb st ⟨h⟩ = st.getTcb? ⟨h⟩ := by
    unfold lookupTcb; rw [hR]; rfl
  have hh0 : (h == 0) = false := by simpa using h0
  unfold replyPopCheckCode
  simp only [hh0, Bool.false_eq_true, if_false, recipientAcceptableCode_eq,
    afterReplyAcceptableCode_eq, tcbAbsentCode_eq]
  cases hA : donationRecipientAcceptable st c
  · simp only [Bool.false_eq_true, if_false]
    unfold keepDonatedRefusalPre?
    rw [hSc]; dsimp only
    have hEq : sc.boundThread.isEqSome ⟨h⟩ = true := by rw [hBT]; simp [Option.isEqSome]
    simp only [hEq, Bool.not_true, Bool.false_eq_true, if_false, hD, hL, heldPopOuterCode_eq,
      scId?_isEqSome_eq_linkIs]
    obtain ⟨x, hP⟩ : ∃ x, rp.prev = x := ⟨_, rfl⟩
    obtain ⟨y, hT⟩ : ∃ y, st.getTcb? ⟨h⟩ = y := ⟨_, rfl⟩
    simp only [hP, hT]
    rcases x with _ | b <;> rcases y with _ | ht
    all_goals (repeat' split) <;> first
      | rfl
      | contradiction
      | (simp only [Option.some.injEq, reduceCtorEq] at *; subst_vars; contradiction)
      | (exfalso; rename_i heq h; cases heq <;> first | cases h | (rw [hPres _ hP] at h; cases h))
  · simp only [if_true]
    unfold returnDonatedRefusalPre?
    rw [hSc]; dsimp only
    simp only [hBT, bne_self_eq_false, Bool.false_eq_true, if_false, hD, hA, Bool.not_true]
    obtain ⟨x, hP⟩ : ∃ x, rp.prev = x := ⟨_, rfl⟩
    simp only [hP]
    rcases x with _ | b
    all_goals (repeat' split) <;> first
      | rfl
      | (exfalso; rename_i heq h; cases heq <;> first | cases h | (rw [hPres _ hP] at h; cases h))

end HeadBranches

/-- **The reply's pop refusal, read off codes** on the reply's entry state: the
answered reply `rid` heading a context that names it back, the frame below's
refusal, else the pop's checks (`replyPopCheckCode`).  Every read is a code,
so the test builds nothing. -/
@[noinline] def replyPopRefusalCode (st : SystemState) (rid : SeLe4n.ReplyId)
    (c : SeLe4n.ThreadId) : Nat :=
  match st.getReply? rid with
  | none => 0
  | some rp =>
    match rp.next with
    | some (.head s) =>
      match st.getSchedContext? s with
      | none => 0
      | some sc =>
        if (match sc.scReply with
            | some h => h.val == rid.val
            | none => false) then
          if popOuterRefusalCode st rid rp == 0 then
            replyPopCheckCode st c s sc.boundThreadCode (popOuterCode st rp)
          else popOuterRefusalCode st rid rp
        else 0
    | _ => 0

theorem popRefusalOfCode_ne_zero {k : Nat} (hk : k ≠ 0) :
    popRefusalOfCode k = some ((popRefusalOfCode k).getD .illegalState) := by
  match k, hk with
  | 1, _ => rfl
  | 2, _ => rfl
  | _ + 3, _ => rfl

theorem scReply_test_eq (sc : SchedContext) (rid : SeLe4n.ReplyId) :
    (match sc.scReply with
     | some h => h.val == rid.val
     | none => false) = (sc.scReply == some rid) := by
  cases sc.scReply with
  | none => rfl
  | some h =>
    obtain ⟨a⟩ := h; obtain ⟨b⟩ := rid
    apply Bool.eq_iff_iff.mpr
    simp

/-- **The code is the refusal**: `replyPopRefusalCode` stands for
`replyPopRefusalPre?` on every state. -/
theorem replyPopRefusalCode_eq (st : SystemState) (rid : SeLe4n.ReplyId) (c : SeLe4n.ThreadId) :
    popRefusalOfCode (replyPopRefusalCode st rid c) = replyPopRefusalPre? st rid c := by
  -- every shape whose answered reply heads no context naming it back pops nothing
  have hNone : replyFrameHeadContext? st rid = none → replyPopRefusalPre? st rid c = none := by
    intro hC
    unfold replyPopRefusalPre?
    rw [replyFrameHeadHolder?_of_no_head st rid hC, hC]
  unfold replyPopRefusalCode
  cases hRp : st.getReply? rid with
  | none =>
    refine (hNone ?_).symm
    unfold replyFrameHeadContext?; rw [hRp]
  | some rp =>
    dsimp only
    cases hN : rp.next with
    | none => refine (hNone ?_).symm; unfold replyFrameHeadContext?; rw [hRp]; dsimp only; rw [hN]
    | some l =>
      cases l with
      | frame f =>
        refine (hNone ?_).symm; unfold replyFrameHeadContext?; rw [hRp]; dsimp only; rw [hN]
      | head s =>
        dsimp only
        cases hSc : st.getSchedContext? s with
        | none =>
          refine (hNone ?_).symm; unfold replyFrameHeadContext?; rw [hRp]; dsimp only
          rw [hN]; dsimp only; rw [hSc]
        | some sc =>
          dsimp only
          rw [scReply_test_eq]
          by_cases hSR : sc.scReply = some rid
          · have hT : (sc.scReply == some rid) = true := by rw [hSR]; simp
            rw [if_pos hT]
            have hC : replyFrameHeadContext? st rid = some s := by
              unfold replyFrameHeadContext?; rw [hRp]; dsimp only; rw [hN]; dsimp only
              rw [hSc]; dsimp only; rw [if_pos hT]
            have hH : replyFrameHeadHolder? st rid =
                (SeLe4n.ThreadId.ofLinkCode sc.boundThreadCode).map (fun t => (s, t)) := by
              unfold replyFrameHeadHolder?; rw [hC]; dsimp only; rw [hSc]
              show (match SeLe4n.ThreadId.ofLinkCode sc.boundThreadCode with
                | none => none | some holder => some (s, holder)) = _
              cases SeLe4n.ThreadId.ofLinkCode sc.boundThreadCode <;> rfl
            unfold replyPopRefusalPre?
            rw [hH, hC]
            have hO := replyStackOuterCaller?_at_head hRp hN hSc hSR
            by_cases hB : sc.boundThreadCode = 0
            · simp only [hB, SeLe4n.ThreadId.ofLinkCode_zero, Option.map_none, hO]
              by_cases hK : popOuterRefusalCode st rid rp = 0
              · simp only [hK, beq_self_eq_true, if_true]
                exact replyPopCheckCode_unheld hRp hN hSc hSR hK hB
              · have hK' : (popOuterRefusalCode st rid rp == 0) = false := by simpa using hK
                simp only [hK', Bool.false_eq_true, if_false, hK]
                exact popRefusalOfCode_ne_zero hK
            · have hS : SeLe4n.ThreadId.ofLinkCode sc.boundThreadCode =
                  some ⟨sc.boundThreadCode⟩ := by
                unfold SeLe4n.ThreadId.ofLinkCode; simp [hB]
              have hV : (SeLe4n.ThreadId.toValid? ⟨sc.boundThreadCode⟩).isSome := by
                rw [SeLe4n.ThreadId.toValid?_isSome_iff]; simp [SeLe4n.ThreadId.isReserved, hB]
              obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hV
              simp only [hS, Option.map_some, hv, hO]
              by_cases hK : popOuterRefusalCode st rid rp = 0
              · simp only [hK, beq_self_eq_true, if_true]
                exact replyPopCheckCode_held hRp hN hSc hSR hK rfl hB
              · have hK' : (popOuterRefusalCode st rid rp == 0) = false := by simpa using hK
                simp only [hK', Bool.false_eq_true, if_false, hK]
                exact popRefusalOfCode_ne_zero hK
          · have hF : (sc.scReply == some rid) = false := by simpa using hSR
            rw [hF]
            refine (hNone ?_).symm; unfold replyFrameHeadContext?; rw [hRp]; dsimp only
            rw [hN]; dsimp only; rw [hSc]; dsimp only; rw [if_neg (by simp [hF])]

-- Its own compiled copy is never run (every caller inlines it), so it
-- extracts no boot-time constants into the image.
set_option compiler.extract_closed false in
/-- The refusal a nonzero word stands for, as the compiled arms answer it. -/
@[inline] def popRefusalError : Nat → KernelError
  | 1 => .objectNotFound
  | 2 => .invalidArgument 0
  | _ => .illegalState

theorem popRefusalOfCode_of_ne_zero {k : Nat} (hk : k ≠ 0) :
    popRefusalOfCode k = some (popRefusalError k) := by
  match k, hk with
  | 1, _ => rfl
  | 2, _ => rfl
  | _ + 3, _ => rfl

/-- A pop that refuses read a reply object at the answered reply. -/
theorem replyPopRefusalCode_reply {st : SystemState} {rid : SeLe4n.ReplyId} {c : SeLe4n.ThreadId}
    (hK : replyPopRefusalCode st rid c ≠ 0) : ∃ rp, st.getReply? rid = some rp := by
  unfold replyPopRefusalCode at hK
  cases hRp : st.getReply? rid with
  | none => rw [hRp] at hK; exact absurd rfl hK
  | some rp => exact ⟨rp, rfl⟩

/-- **The checked reply transfer refuses on its entry state when its pop
would**, on both of its branches (the faulted caller's answer and the
message's delivery), for a caller blocked on reply holding its reply object. -/
theorem replyTransferOnCoreChecked_popRefused (ctx : LabelingContext)
    (replier c : SeLe4n.ThreadId) (mi : MessageInfo) (regs : Array SeLe4n.RegValue)
    (msg : IpcMessage) (grant : Bool) (core : Concurrency.CoreId) (st : SystemState) (keep : Bool)
    (ct : TCB) (ep : SeLe4n.ObjId) (server? : Option SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hT : st.getTcb? c = some ct) (hIpc : ct.ipcState = .blockedOnReply ep server?)
    (hRO : ct.replyObject = some rid) (hCRes : c.isReserved = false)
    (hSV : ∀ x, server? = some x → x.isReserved = false)
    (hFlow : securityFlowsTo (ctx.threadLabelOf replier) (ctx.threadLabelOf c) = true)
    (hSz : ¬ msg.registers.size > maxMessageRegisters)
    (hK : replyPopRefusalCode st rid c ≠ 0) :
    replyTransferOnCoreChecked ctx replier c mi regs msg grant core st keep =
      .error (popRefusalError (replyPopRefusalCode st rid c)) := by
  have hE : replyPopRefusalPre? st rid c = some (popRefusalError (replyPopRefusalCode st rid c)) := by
    rw [← replyPopRefusalCode_eq, popRefusalOfCode_of_ne_zero hK]
  obtain ⟨rp, hRp⟩ := replyPopRefusalCode_reply hK
  have hTo : st.objects[c.toObjId]? = some (.tcb ct) := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
  have hRo : st.objects[rid.toObjId]? = some (.reply rp) :=
    (SystemState.getReply?_eq_some_iff _ _ _).mp hRp
  have hLC := storeLeavesIndexAndTypes_of_getTcb? hT
  have hCV : (SeLe4n.ThreadId.toValid? c).isSome := by
    rw [SeLe4n.ThreadId.toValid?_isSome_iff]; simpa using hCRes
  obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp hCV
  have hSV' : ∀ x, server? = some x → (SeLe4n.ThreadId.toValid? x).isSome := by
    intro x hx; rw [SeLe4n.ThreadId.toValid?_isSome_iff]; simpa using hSV x hx
  have hD : ∀ m : IpcMessage, ¬ m.registers.size > maxMessageRegisters →
      endpointReplyCrossCoreDispatch replier c m core st keep =
        (st, .error (popRefusalError (replyPopRefusalCode st rid c))) := fun m hm =>
    endpointReplyCrossCoreDispatch_popRefused st replier c server? ct ep rid rp m core keep _ cv hm
      hTo hIpc hRO hCRes hLC hRo hcv hSV' hE
  unfold replyTransferOnCoreChecked
  split
  · next hF =>
    unfold faultReplyOnCore
    rw [hT]
    cases hPF : ct.pendingFault with
    | none => simp [threadHasPendingFault, hT, hPF] at hF
    | some tf =>
      dsimp only
      rw [hD IpcMessage.empty (by simp [IpcMessage.empty, maxMessageRegisters]), hPF]
  · unfold endpointReplyCrossCoreDispatchChecked
    rw [if_pos hFlow, hD msg hSz]

end SeLe4n.Kernel
