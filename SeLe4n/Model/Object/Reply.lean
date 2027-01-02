-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Prelude
import SeLe4n.Model.Object.Types

/-! # Reply object — WS-SM SM6.D

First-class Reply kernel object backing the `Call` / `Reply` IPC rendezvous,
mirroring `SchedContext`.  A `Reply` records the linkage between a blocked
caller and the authority to reply to it:

- `caller`: back-link to the TCB currently `blockedOnReply` on this object.
  Replying delivers to this thread and then **consumes** the linkage
  (`caller := none`), giving reply capabilities their single-use semantics.
- `prev` / `next`: the MCS reply stack, **doubly linked** exactly as seL4's
  `replyPrev` / `replyNext` (`src/object/reply.c`).  `prev` names the frame
  below this one — the enclosing (outer) call's reply; `next` names the frame
  above it, or, on the head frame alone, the scheduling context whose stack
  this is (`ReplyStackLink.head`).  The context is therefore recorded **at the
  head only**: a frame below the head does not know which context it carries,
  which is what makes taking a frame out of the *middle* of a stack an `O(1)`
  operation on three objects (seL4's `reply_remove_tcb`) rather than a walk
  over every frame below it.  Written by the donation push, rewritten by the
  pop and by the middle-frame cut (WS-OD; a sever until WS-HP HP6.3); the
  stack they form is constrained by
  `donationChainWellFormed` (`SeLe4n/Kernel/IPC/Invariant/Defs.lean`), whose
  head is `SchedContext.scReply`.
- `lock`: per-object reader-writer lock state (SM3 per-object lock discipline),
  defaulting to `unheld` for a freshly-allocated object.
-/

namespace SeLe4n.Kernel

/-- WS-SM SM6.D: first-class Reply kernel object.  See the module docstring. -/
structure Reply where
  replyId   : SeLe4n.ReplyId
  /-- WS-ZA ZA4.7: the blocked caller, as a scalar link word
  (`SeLe4n.ThreadId.linkCode`: the thread's id itself, `0` for none, seL4's
  `replyTCB`); read through the derived view `Reply.caller`, so linking a caller
  builds no cell. -/
  callerCode : UInt32                          := 0
  /-- seL4's `replyPrev` as one word: the id of the frame below this one, `0`
  for none; read through the view `Reply.prev`. -/
  prevCode  : UInt32                          := 0
  /-- seL4's `replyNext`, split by its `isHead` bit into two words: the id of
  the frame above (`nextFrameCode`) or of the scheduling context this frame
  heads (`headOfCode`), the other word `0`; both `0` for none.  Read through
  the view `Reply.next` (`ReplyStackLink.ofCodes`). -/
  nextFrameCode : UInt32                      := 0
  headOfCode : UInt32                         := 0
  /-- **The receiver that stashed this reply last**, as a scalar code
  (`SeLe4n.ThreadId.linkCode`: the thread's id itself, `0` for none) —
  seL4-MCS's `reply->replyTCB` while a receiver is `BlockedOnReceive` with this
  reply named (`receiveIPC`).  Every stash writes it; a stash cleared on the
  receiver's side leaves it as it is, so it is cleared lazily, and every reader
  checks the named receiver's own stash before trusting it
  (`SystemState.replyStashedAt`).  What makes that check exact is
  `pendingReceiveReplyWellFormed`'s third clause: every stash is recorded here.
  A carved Reply starts at `0`. -/
  stasherCode : UInt32                         := 0

namespace Reply

/-- The blocked caller this reply answers, read from its code.  Reducible, so a
record update that leaves the code alone reads the old caller by `rfl`.
Written as `callerCode := SeLe4n.ThreadId.linkCode c`. -/
@[reducible, inline] def caller (r : Reply) : Option SeLe4n.ThreadId :=
  SeLe4n.ThreadId.ofLinkCode r.callerCode

@[simp] theorem caller_mk (rid : SeLe4n.ReplyId) (c p n h s : UInt32) :
    (Reply.mk rid c p n h s).caller = SeLe4n.ThreadId.ofLinkCode c :=
  rfl

/-- The frame below this one, read from its word.  Reducible, so a record
update that leaves the word alone reads the old link by `rfl`.  Written as
`prevCode := p.word` (`0` for none). -/
@[reducible, inline] def prev (r : Reply) : Option SeLe4n.ReplyId :=
  SeLe4n.ReplyId.ofLinkCode r.prevCode

/-- The frame above this one, or the context this frame heads, read from its
two words.  Reducible, as `prev`.  Written as `nextFrameCode` and `headOfCode`
(`ReplyStackLink.frameCode`, `ReplyStackLink.headCode`). -/
@[reducible, inline] def next (r : Reply) : Option ReplyStackLink :=
  ReplyStackLink.ofCodes r.nextFrameCode r.headOfCode

/-- The frame-below link decoded from the word, folded back to its view: a
writer that reads the word before its writes decodes it where it is matched. -/
theorem ofLinkCode_prevCode (r : Reply) : SeLe4n.ReplyId.ofLinkCode r.prevCode = r.prev := rfl

/-- The stack link decoded from the two words, folded back to its view
(`ofLinkCode_prevCode`'s twin). -/
theorem ofCodes_nextCodes (r : Reply) :
    ReplyStackLink.ofCodes r.nextFrameCode r.headOfCode = r.next := rfl

/-- Default Reply: the given id, no caller, no stack links, lock unheld.  Used by
the carve (`untypedRetypeObject`) when creating a new Reply object. -/
def empty (rid : SeLe4n.ReplyId) : Reply := { replyId := rid }

/-- Default instance uses the sentinel id and an empty linkage. -/
noncomputable instance : Inhabited Reply where
  default := empty SeLe4n.ReplyId.sentinel

/-- Manual `BEq` mirroring `BEq SchedContext`: dispatches to constituent `BEq`
instances so `BEq KernelObject`'s `.reply` arm has a comparator. -/
noncomputable instance : BEq Reply where
  beq a b :=
    a.replyId == b.replyId && a.caller == b.caller &&
    a.prev == b.prev && a.next == b.next && a.stasherCode == b.stasherCode

/-- WS-OD (`v0.35.4`): **a Reply is on a stack iff it carries a stack link**,
and **an unlinked Reply is off every stack** — the object-local half of the
reply-stack discipline, seL4's `reply_unlink` invariant (`replyTCB == NULL ⟹
replyPrev == replyNext == 0`, `src/object/reply.c`).

Every stack link is put in place by a push that has just linked the frame to a
blocked caller, and no operation leaves a link behind once the caller is gone.
The pop at the head clears the popped frame's two links in its own store
(`storeDonationHeadClear`), *before* the caller link is consumed; a frame cut out
of the middle loses both of its own links in the very record that clears its
caller (`Reply.consumed`, which is not the head arm), while the neighbour above
it is repaired first by `cutReplyFrameOut`.  Either way a Reply whose
`caller` is `none` carries no link, and conversely a Reply that carries a link
has a caller still blocked on it.  That is what makes
`Reply.isFree` — no caller, no links — the exact `O(1)` test for "this object may
be linked to a new caller or retyped": a linked frame always has a live caller,
which `linkReply`'s single-use barrier already refuses, and a frame whose caller
is gone has already been taken off its stack.

What this predicate deliberately does **not** say is anything about *which*
stack: `prev = some _ ∧ next = none` is not refused here — whether any reachable
state holds it is `donationChainWellFormed`'s question, not this predicate's —
and a frame below the head never names its context at all.  Both halves of the stack relation that read
the store — a `prev` link is reciprocated by the frame it names, a `.head` link by
the context it names — are `donationChainWellFormed`'s, beside the data they
read; `donationChainWellFormed.replyWellFormed` is the bridge. -/
def wellFormed (r : Reply) : Prop :=
  r.caller = none → r.prev = none ∧ r.next = none

/-- WS-OD (`v0.35.4`): **the Reply may be linked to a caller or retyped** — no
blocked caller and no stack link in either direction.  The one spelling of that
question: `linkReply`, `replyStashValid`, the retype guard and the boot check all
read it, so a fourth guard cannot decide it differently
(PR audit of WS-OD: the stash admission checked `caller` alone while the link
checked the stack too, and a server's `Recv` stashed a Reply its next `Call`
could not link). -/
@[inline] def isFree (r : Reply) : Bool :=
  r.caller.isNone && r.prev.isNone && r.next.isNone

/-- `isFree` is the decidable form of "no caller and no links". -/
theorem isFree_iff (r : Reply) :
    r.isFree = true ↔ r.caller = none ∧ r.prev = none ∧ r.next = none := by
  simp only [isFree, Bool.and_eq_true, Option.isNone_iff_eq_none]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- A Reply on no stack (no links) is free exactly when it has no caller. -/
theorem isFree_of_unlinked (r : Reply) (hPrev : r.prev = none) (hNext : r.next = none) :
    r.isFree = r.caller.isNone := by
  simp [isFree, hPrev, hNext]

/-- WS-OD (`v0.35.4`): **the record a consumed Reply becomes** — seL4's
`reply_remove` applied at the moment the caller link is consumed.  The caller is
cleared always.  The stack links are cleared too **unless this frame heads a
stack**: a head is taken off its stack by the donation pop, which runs in the
same transition right after the reply leg (plan §3.3 — the leg consumes the
caller first, the pop reads the head afterwards and validates it by this very
link), so clearing a head here would make the pop refuse the frame it is about
to pop.  On the removal paths the splice has already reconnected the cut frame's
neighbours and cleared both of its links, so this record writes the same two
fields again; a frame that is not a head and still carries links when it is
consumed would be one no removal ran on.  Nothing will ever pop it, so its
consumption is where it leaves the structure.

**The frame below is REPAIRED rather than left stale, since WS-HP HP6.3
(`v0.35.45`).**  The removal writes `below.next := some (.frame above)` in the same
step that writes `above.prev := some below`, so the pair either side of the cut
reciprocates and the frames below stay on the context's stack
(`removeCallerReplyFrame_breaks_chain`).  That is what this record's own
caller does, not what this function does — see the precondition below.

The stack relation is stated **both ways**
(`donationChainWellFormed.prevLinkReciprocal` and `.nextLinkReciprocal` — every
link is answered by the frame it names), and still no reader trusts a link on its
own: the removal's below-side resolution refuses a `prev` that does not resolve,
one naming the frame above, and a frame below whose own `next` does not link back,
and degenerates to `severAtCut` there; every walk and every pop validator follows
`prev` and checks the answer; and `replyFrameOnLiveStack` asks one-step
reciprocity rather than presence.

**Precondition, and who discharges it** (WS-RM, `v0.35.6`).  The frame **above**
is the other direction, and it is *not* safe to ignore: if some frame still
links **down** to this one (`above.prev = some rid`), clearing this frame's
`next` falsifies `prevLinkReciprocal` at that frame, and the pop that later
walks to it refuses (fail-closed, `.invalidArgument`) rather than returning the
context.  So a removal path must take the frame above off this one *before*
consuming.  Which value it writes into that frame's `prev` is the
`cancelledMiddleCallerPolicy` decision, and since WS-ZA ZA6.33 it is seL4's:
`none` (`severAtCut`), which is what `reply_remove` writes there --
`REPLY_PTR(next_ptr)->replyPrev = call_stack_new(0, false)`.  The chain BREAKS at
the cut: the frame above stops linking down, the frame below stops linking up, and
the frames below the cut leave the context's stack.  From WS-HP HP6.8 (`v0.35.45`)
to `v0.36.196` this kernel wrote this frame's own `prev` instead
(`spliceOutTheCut`), keeping the frames below on the stack; that divergence from
seL4 is retired (`middleRemoval_atCallDepthThree_severs`, measured at reply-stack
depth three and four in `tests/SmpIpcSuite.lean`).

**Both paths do.**  The cancellation path runs `cutThreadReplyFrameOut`
immediately before `consumeReplyLink`, and the reply path runs
`removeCallerReplyFrame` — the cut and the consume as one step, called by
`endpointReplyOnCore` and by both single-core spines.  Until WS-RM the reply path
did not: it relied on the answered frame being the head, which every reply of the
nested Call pattern satisfies but which a *delegated* reply capability answering
its caller out of order does not.  New code on a reply path calls
`removeCallerReplyFrame` rather than reaching for the consume; a Tier 3 negative
refuses the bare spelling in either spine, and
`SeLe4n/Testing/ReplyStackWriteCensus.lean` fails the build for a new write site
that names no chain result. -/
noncomputable def consumed (r : Reply) : Reply :=
  match r.next with
  | some (.head _) => { r with callerCode := 0 }
  | _ => { r with callerCode := 0, prevCode := 0, nextFrameCode := 0, headOfCode := 0 }

@[simp] theorem consumed_caller (r : Reply) : r.consumed.caller = none := by
  unfold consumed; split <;> rfl

@[simp] theorem consumed_replyId (r : Reply) : r.consumed.replyId = r.replyId := by
  unfold consumed; split <;> rfl

@[simp] theorem consumed_stasherCode (r : Reply) : r.consumed.stasherCode = r.stasherCode := by
  unfold consumed; split <;> rfl

/-- Whether the reply is free once consumed (`consumedIsFree_eq`), read off its
links without building the consumed record: only a stack head keeps them.
WS-ZA ZA4.7. -/
@[inline] def consumedIsFree (r : Reply) : Bool :=
  match r.next with
  | some (.head _) => false
  | _ => true

theorem consumedIsFree_eq (r : Reply) : r.consumedIsFree = r.consumed.isFree := by
  unfold consumedIsFree consumed isFree
  split <;> simp_all [caller, SeLe4n.ThreadId.ofLinkCode]

/-- A head keeps its links across consumption — the pop that follows clears them. -/
theorem consumed_of_head (r : Reply) (sc : SeLe4n.SchedContextId)
    (h : r.next = some (.head sc)) : r.consumed = { r with callerCode := 0 } := by
  unfold consumed; rw [h]

/-- A frame that is not a head leaves the structure when it is consumed. -/
theorem consumed_of_not_head (r : Reply) (h : ∀ sc, r.next ≠ some (.head sc)) :
    r.consumed = { r with callerCode := 0, prevCode := 0, nextFrameCode := 0, headOfCode := 0 } := by
  unfold consumed
  cases hn : r.next with
  | none => rfl
  | some l =>
    cases l with
    | frame _ => rfl
    | head sc => exact absurd hn (h sc)

/-- On a Reply carrying no links, consumption is the caller clear alone — which
is every Reply the tree consumed before WS-OD, and every Reply the reply path
consumes below the first cut-off part. -/
theorem consumed_of_unlinked (r : Reply) (hPrev : r.prev = none) (hNext : r.next = none) :
    r.consumed = { r with callerCode := 0 } := by
  have h1 := (SeLe4n.ReplyId.ofLinkCode_eq_none_iff _).mp hPrev
  obtain ⟨h2, h3⟩ := (ReplyStackLink.ofCodes_eq_none_iff _ _).mp hNext
  unfold consumed; rw [hNext]
  cases r; simp_all

/-- A head's consumption: its caller cleared, in the record's cell.  Out of
line, so the compiler sees one record written and nothing matched on it. -/
@[noinline] def callerClearedForConsume (r : Reply) : Reply := { r with callerCode := 0 }

/-- Consumption off a head: the caller and the links cleared, in the record's
cell. -/
@[noinline] def clearedForConsume (r : Reply) : Reply :=
  { r with callerCode := 0, prevCode := 0, nextFrameCode := 0, headOfCode := 0 }

/-- WS-ZA ZA6.33: the compiled `consumed`: whether the links go is read before
the record is written, then the caller cleared and, off a head, the links, in
the record's own cell.  The specification's head arm rebuilds the record
beside the one it matched on, so a head was copied on every reply that pops a
donation.  Proven equal (`consumed_eq_impl`). -/
def consumedImpl (r : Reply) : Reply :=
  if r.consumedIsFree then clearedForConsume r else callerClearedForConsume r

@[csimp] theorem consumed_eq_impl : @consumed = @consumedImpl := by
  funext r
  unfold consumed consumedImpl consumedIsFree clearedForConsume callerClearedForConsume
  cases r.next with
  | none => rfl
  | some l => cases l <;> rfl

/-- A consumed Reply that is not a head is well formed and free. -/
theorem consumed_isFree_of_not_head (r : Reply) (h : ∀ sc, r.next ≠ some (.head sc)) :
    r.consumed.isFree = true := by
  rw [consumed_of_not_head r h]; rfl

/-- A consumed Reply is well formed exactly when it is not a linked head — the
head case is the one the pop closes in the same transition. -/
theorem consumed_wellFormed_of_not_head (r : Reply) (h : ∀ sc, r.next ≠ some (.head sc)) :
    r.consumed.wellFormed := by
  rw [consumed_of_not_head r h]; intro _; exact ⟨rfl, rfl⟩

/-- WS-OD OD2.3: an inert Reply — the shape `KernelObject.wellFormed`'s `.reply`
arm and `bootSafeReplyCheck` both admit — is well-formed. -/
theorem empty_wellFormed (rid : SeLe4n.ReplyId) : (empty rid).wellFormed :=
  fun _ => ⟨rfl, rfl⟩

/-- An inert Reply is free. -/
@[simp] theorem empty_isFree (rid : SeLe4n.ReplyId) : (empty rid).isFree = true := rfl

set_option compiler.extract_closed false in
/-- WS-OD OD2.3: well-formedness is decidable, so a Boolean checker can mirror
it without a second reading of the property. -/
noncomputable instance (r : Reply) : Decidable r.wellFormed := by
  unfold wellFormed; infer_instance

/-- **The frame above a removed frame, when nothing below is spliced into its
place**: its `prev` — which named the removed frame `rid` — is cleared, and so is
its `next` where that names `rid` too.

The second clause is reached only from a frame and the frame above it naming each
other both ways (a two-frame cycle).  No operation builds one, and on a state the
chain invariant holds of it is the only shape in which the frame above still names
the removed frame after its `prev` is cleared; clearing that link as well is what
lets the removal leave no frame naming a frame that no longer names it back
(`donationChainWellFormed.nextLinkReciprocal`).  On every other frame this is
`{ a with prev := none }`, the sever's write (`unlinkedFrom_of_next_ne`). -/
@[inline] def unlinkedFrom (a : Reply) (rid : SeLe4n.ReplyId) : Reply :=
  match a.next with
  | some (.frame x) => if x == rid then { a with prevCode := 0, nextFrameCode := 0, headOfCode := 0 } else { a with prevCode := 0 }
  | _ => { a with prevCode := 0 }

theorem unlinkedFrom_of_next_ne {a : Reply} {rid : SeLe4n.ReplyId}
    (h : a.next ≠ some (.frame rid)) : a.unlinkedFrom rid = { a with prevCode := 0 } := by
  unfold unlinkedFrom
  split
  · next x hx =>
    have hne : x ≠ rid := fun e => h (by rw [hx, e])
    simp [hne]
  · rfl

theorem unlinkedFrom_of_next_eq {a : Reply} {rid : SeLe4n.ReplyId}
    (h : a.next = some (.frame rid)) :
    a.unlinkedFrom rid = { a with prevCode := 0, nextFrameCode := 0, headOfCode := 0 } := by
  unfold unlinkedFrom
  rw [h]
  simp

/-- The record as a stack-link rewrite: `prev` cleared, `next` kept or — where it
named `rid` — cleared, word by word. -/
theorem unlinkedFrom_eq (a : Reply) (rid : SeLe4n.ReplyId) :
    a.unlinkedFrom rid =
      { a with prevCode := 0
               nextFrameCode := if a.next = some (.frame rid) then 0 else a.nextFrameCode
               headOfCode := if a.next = some (.frame rid) then 0 else a.headOfCode } := by
  by_cases h : a.next = some (.frame rid)
  · rw [unlinkedFrom_of_next_eq h, ite_eq_left h, ite_eq_left h]
  · rw [unlinkedFrom_of_next_ne h, ite_eq_right h, ite_eq_right h]

/-- `unlinkedFrom` as it runs: whether `next` is the frame link to `rid` read off
the two words, and both `next` words masked by that answer, so every path
rewrites the record in its own cell rather than building one
(`unlinkedFrom_eq_word`). -/
@[inline] def unlinkedFromWord (a : Reply) (rid : SeLe4n.ReplyId) : Reply :=
  let keep := (a.headOfCode == 0 && a.nextFrameCode != 0 && a.nextFrameCode == rid.word).toUInt32 - 1
  { a with prevCode := 0, nextFrameCode := a.nextFrameCode &&& keep,
           headOfCode := a.headOfCode &&& keep }

private theorem and_keepMask_false (x : UInt32) : x &&& ((false).toUInt32 - 1) = x := by
  apply UInt32.toBitVec_inj.mp; simp [Bool.toUInt32]

private theorem and_keepMask_true (x : UInt32) : x &&& ((true).toUInt32 - 1) = 0 := by
  apply UInt32.toBitVec_inj.mp; simp [Bool.toUInt32]

theorem next_eq_frame_iff_words (a : Reply) (rid : SeLe4n.ReplyId) :
    a.next = some (.frame rid) ↔
      (a.headOfCode == 0 && a.nextFrameCode != 0 && a.nextFrameCode == rid.word) = true := by
  obtain ⟨w⟩ := rid
  simp only [Reply.next, ReplyStackLink.ofCodes]
  by_cases hh : a.headOfCode = 0
  · by_cases hf : a.nextFrameCode = 0
    · simp [hh, hf]
    · have hb : (a.nextFrameCode != 0) = true := by simpa [bne] using hf
      simp only [hh, hf, hb, ↓reduceIte, Option.some.injEq, ReplyStackLink.frame.injEq,
        SeLe4n.ReplyId.mk.injEq, beq_self_eq_true, Bool.true_and, beq_iff_eq]
  · simp [hh]

@[csimp] theorem unlinkedFrom_eq_word : @unlinkedFrom = @unlinkedFromWord := by
  funext a rid
  rw [unlinkedFrom_eq]
  unfold unlinkedFromWord
  cases hb : (a.headOfCode == 0 && a.nextFrameCode != 0 && a.nextFrameCode == rid.word)
  · have hn : ¬ a.next = some (.frame rid) := fun h => by
      rw [(next_eq_frame_iff_words a rid).mp h] at hb; cases hb
    simp only [hn, ↓reduceIte, and_keepMask_false]
  · simp only [(next_eq_frame_iff_words a rid).mpr hb, ↓reduceIte, and_keepMask_true]

@[simp] theorem unlinkedFrom_caller (a : Reply) (rid : SeLe4n.ReplyId) :
    (a.unlinkedFrom rid).caller = a.caller := by
  rw [unlinkedFrom_eq]

@[simp] theorem unlinkedFrom_callerCode (a : Reply) (rid : SeLe4n.ReplyId) :
    (a.unlinkedFrom rid).callerCode = a.callerCode := by
  rw [unlinkedFrom_eq]

@[simp] theorem unlinkedFrom_stasherCode (a : Reply) (rid : SeLe4n.ReplyId) :
    (a.unlinkedFrom rid).stasherCode = a.stasherCode := by
  rw [unlinkedFrom_eq]

@[simp] theorem unlinkedFrom_replyId (a : Reply) (rid : SeLe4n.ReplyId) :
    (a.unlinkedFrom rid).replyId = a.replyId := by
  rw [unlinkedFrom_eq]

@[simp] theorem unlinkedFrom_prev (a : Reply) (rid : SeLe4n.ReplyId) :
    (a.unlinkedFrom rid).prev = none := by
  rw [unlinkedFrom_eq]; rfl

/-- Its `next` is the old one, or cleared from a `.frame` link: never a new
`.head`. -/
theorem unlinkedFrom_next (a : Reply) (rid : SeLe4n.ReplyId) :
    (a.unlinkedFrom rid).next = a.next ∨
      (a.next = some (.frame rid) ∧ (a.unlinkedFrom rid).next = none) := by
  by_cases h : a.next = some (.frame rid)
  · exact Or.inr ⟨h, by rw [unlinkedFrom_of_next_eq h]; rfl⟩
  · exact Or.inl (by rw [unlinkedFrom_of_next_ne h])

/-- Clearing both links over it is clearing both links over the original. -/
@[simp] theorem unlinkedFrom_clear (a : Reply) (rid : SeLe4n.ReplyId) :
    { a.unlinkedFrom rid with prevCode := 0, nextFrameCode := 0, headOfCode := 0 } = { a with prevCode := 0, nextFrameCode := 0, headOfCode := 0 } := by
  rw [unlinkedFrom_eq]

end Reply
end SeLe4n.Kernel
