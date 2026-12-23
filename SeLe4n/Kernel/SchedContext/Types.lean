-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Prelude
import SeLe4n.TimeWord
import SeLe4n.Kernel.Concurrency.Types

/-! # SchedContext Types — WS-Z Phase Z1

First-class scheduling context types for CBS (Constant Bandwidth Server)
scheduling. A `SchedContext` is a kernel object containing CPU budget, period,
and replenishment parameters. Threads are bound to SchedContexts via capabilities.

## Key types:
- `Budget`: CPU time allocation in ticks (saturating decrement)
- `Period`: Replenishment period in ticks (must be > 0)
- `Bandwidth`: Computed budget/period pair for admission control
- `ReplenishmentEntry`: Single CBS replenishment event
- `SchedContext`: The first-class scheduling context object
- `SchedContextBinding`: Thread ↔ SchedContext relationship enum
-/

namespace SeLe4n.Kernel

-- ============================================================================
-- Z1-B: Budget typed wrapper
-- ============================================================================

/-- CPU time budget in ticks, a machine word. Represents the amount of CPU time
a scheduling context is allowed to consume per period. The compiled kernel
computes on the word; `val` is the proof view. -/
structure Budget where
  word : UInt64
deriving DecidableEq, Repr

namespace Budget

/-- The budget as a number. -/
def val (b : Budget) : Nat := b.word.toNat

@[simp] theorem val_mk (w : UInt64) : (Budget.mk w).val = w.toNat := rfl

theorem val_lt (b : Budget) : b.val < 2 ^ 64 := b.word.toNat_lt

theorem word_eq_zero_iff (b : Budget) : b.word = 0 ↔ b.val = 0 := by
  rw [← UInt64.toNat_inj]; rfl

@[inline] def zero : Budget := ⟨0⟩
@[inline] def isZero (b : Budget) : Bool := b.word == 0
@[inline] def isPositive (b : Budget) : Bool := 0 < b.word

-- AE3-H/SC-06: `Budget.refill` deleted — had inverted semantics (capped down
-- to ceiling instead of refilling up). Unused by CBS engine; `applyRefill`
-- in Budget.lean handles actual replenishment.

end Budget

instance : BEq Budget where
  beq a b := a.word == b.word

-- ============================================================================
-- Z1-C: Period typed wrapper
-- ============================================================================

/-- Replenishment period in ticks, a machine word. Must be > 0 for
well-formedness.  The CBS algorithm replenishes a SchedContext's budget every
`period` ticks.  The compiled kernel computes on the word; `val` is the proof
view. -/
structure Period where
  word : UInt64
deriving DecidableEq, Repr

namespace Period

/-- The period as a number. -/
def val (p : Period) : Nat := p.word.toNat

@[simp] theorem val_mk (w : UInt64) : (Period.mk w).val = w.toNat := rfl

/-- Default period: 10000 ticks. -/
@[inline] def default : Period := ⟨10000⟩
@[inline] def isPositive (p : Period) : Bool := 0 < p.word

end Period

/-- **Times and amounts read as numbers**: every order, equality, sum,
difference and minimum of words, as one set of rewrites for `omega`. -/
theorem timeNat :
    (∀ a b : UInt64, a ≤ b ↔ a.toNat ≤ b.toNat) ∧ (∀ a b : UInt64, a < b ↔ a.toNat < b.toNat) ∧
    (∀ a b : UInt64, a = b ↔ a.toNat = b.toNat) ∧
    (∀ a b : UInt64, (timeAdd a b).toNat = min (a.toNat + b.toNat) (2 ^ 64 - 1)) ∧
    (∀ a b : UInt64, (timeSub a b).toNat = a.toNat - b.toNat) ∧
    (∀ a b : UInt64, (timeMin a b).toNat = min a.toNat b.toNat) ∧
    (∀ b : Budget, b.val = b.word.toNat) ∧ (∀ p : Period, p.val = p.word.toNat) :=
  ⟨fun _ _ => UInt64.le_iff_toNat_le, fun _ _ => UInt64.lt_iff_toNat_lt,
    fun _ _ => UInt64.toNat_inj.symm, timeAdd_toNat, timeSub_toNat, timeMin_toNat,
    fun _ => rfl, fun _ => rfl⟩

instance : BEq Period where
  beq a b := a.word == b.word

-- ============================================================================
-- Z1-D: Bandwidth computed type
-- ============================================================================

/-- Computed bandwidth pair for admission control.
Utilization = budget/period. Integer arithmetic only (per-mille). -/
structure Bandwidth where
  budget : Nat
  period : Nat
deriving DecidableEq, Repr

namespace Bandwidth

/-- Utilization in per-mille (parts per thousand).

AK2-E (S-M03): Uses CEILING-ROUND division to guarantee over-admission is
impossible. For any positive `period`, `(budget * 1000 + period - 1) / period`
equals `⌈budget * 1000 / period⌉`. Each context's utilization is now upper-
bounded, not lower-bounded, so the admission sum also upper-bounds the true
bandwidth. Admission acceptance (`sum ≤ 1000`) therefore strictly implies the
real bandwidth fraction is ≤ 1, eliminating the prior aggregate 6.4% over-
admission window on 64-context deployments. -/
@[inline] def utilization (bw : Bandwidth) : Nat :=
  if bw.period > 0 then (bw.budget * 1000 + bw.period - 1) / bw.period else 0

end Bandwidth

instance : BEq Bandwidth where
  beq a b := a.budget == b.budget && a.period == b.period

/-- **The least budget, and least period, a configure admits**, in ticks:
seL4-MCS's `MIN_BUDGET`, the `rangeErrorMin` of every configure refusal of a
budget or a period (`decodeSchedControl_ConfigureFlags`). -/
def configureMinBudget : UInt64 := 1

/-- **The greatest budget, and greatest period, a configure admits**, in ticks:
seL4-MCS's `MAX_PERIOD_US`, `getMaxUsToTicks() / 8` (`sporadic.h`), which in
ticks is the word's greatest value over eight.  A budget or period above it is
refused `seL4_RangeError` with `MIN_BUDGET` and `MAX_PERIOD`
(`decodeSchedControl_ConfigureFlags`), as one below the least is; so every
budget and period a context holds is below `2 ^ 61` (WS-SX SX1.3). -/
def configureMaxPeriod : UInt64 := 0x1FFFFFFFFFFFFFFF

-- ============================================================================
-- Z1-E: ReplenishmentEntry structure
-- ============================================================================

/-- Maximum number of replenishment entries per SchedContext.
seL4 uses MIN_REFILLS=2, MAX_REFILLS varies. We use 8 as a balance
between precision and proof complexity. -/
def maxReplenishments : Nat := 8

/-- `maxReplenishments`, as the word the kernel compares.  It takes a defaulted
unit argument, as the constants' words below do: an inline function leaves only
its literal at each use, where a constant would also be a global the kernel image
initialises at boot. -/
@[inline] def maxRefillsWord (_ : Unit := ()) : UInt64 := 8

theorem maxRefillsWord_toNat : maxRefillsWord.toNat = maxReplenishments := rfl

/-- seL4-MCS's `MIN_REFILLS`: the refills every configure gives a context
beyond its extra ones (`invokeSchedControl_ConfigureFlags` is handed
`extra_refills + MIN_REFILLS`). -/
def configureMinRefills : Nat := 2

/-- `configureMinRefills`, as the word the kernel compares. -/
@[inline] def minRefillsWord (_ : Unit := ()) : UInt64 := 2

theorem minRefillsWord_toNat : minRefillsWord.toNat = configureMinRefills := rfl

/-- Core `c`'s index, as the word a context's `releaseCoreCode` holds. -/
@[inline] def coreWord (c : SeLe4n.Kernel.Concurrency.CoreId) : UInt64 := UInt64.ofNat c.val

theorem coreWord_toNat (c : SeLe4n.Kernel.Concurrency.CoreId) : (coreWord c).toNat = c.val := by
  have h : c.val < 4 := c.isLt
  unfold coreWord
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem eq_coreWord_iff {w : UInt64} {c : SeLe4n.Kernel.Concurrency.CoreId} :
    w = coreWord c ↔ w.toNat = c.val := by
  rw [← UInt64.toNat_inj, coreWord_toNat]

theorem coreWord_inj {c d : SeLe4n.Kernel.Concurrency.CoreId} : coreWord c = coreWord d ↔ c = d := by
  rw [eq_coreWord_iff, coreWord_toNat]; exact Fin.val_inj

/-- The word a context's `releaseCoreCode` holds on no core's release queue: one
past the last core. -/
@[inline] def noReleaseCoreWord (_ : Unit := ()) : UInt64 := UInt64.ofNat SeLe4n.Kernel.Concurrency.numCores

theorem noReleaseCoreWord_toNat :
    noReleaseCoreWord.toNat = SeLe4n.Kernel.Concurrency.numCores := rfl

/-- A core's word is below the no-core word. -/
theorem coreWord_lt_none (c : SeLe4n.Kernel.Concurrency.CoreId) :
    coreWord c < noReleaseCoreWord := by
  rw [UInt64.lt_iff_toNat_lt, coreWord_toNat, noReleaseCoreWord_toNat]; exact c.isLt

@[simp] theorem noReleaseCoreWord_le_coreWord (c : SeLe4n.Kernel.Concurrency.CoreId) :
    noReleaseCoreWord ≤ coreWord c ↔ False :=
  iff_false_intro (UInt64.not_le.mpr (coreWord_lt_none c))

@[simp] theorem noReleaseCoreWord_eq_coreWord (c : SeLe4n.Kernel.Concurrency.CoreId) :
    noReleaseCoreWord = coreWord c ↔ False :=
  iff_false_intro fun h => absurd (coreWord_lt_none c) (h ▸ UInt64.lt_irrefl _)

/-- **The most extra refills a configure admits**: seL4-MCS's
`refill_absolute_max(cap) - MIN_REFILLS`, the `rangeErrorMax` of
`decodeSchedControl_ConfigureFlags`'s extra-refills refusal.  A context here
holds `maxReplenishments` refills, so this is that less `MIN_REFILLS`. -/
def configureMaxExtraRefills : UInt64 := UInt64.ofNat (maxReplenishments - configureMinRefills)

/-- A single CBS replenishment event. When `eligibleAt ≤ currentTime`,
the `amount` is added back to the SchedContext's `budgetRemaining`. -/
structure ReplenishmentEntry where
  amount : Budget
  eligibleAt : UInt64
deriving DecidableEq, Repr

namespace ReplenishmentEntry

end ReplenishmentEntry

instance : BEq ReplenishmentEntry where
  beq a b := a.amount == b.amount && a.eligibleAt == b.eligibleAt

-- ============================================================================
-- Z1-F: SchedContext structure (core)
-- ============================================================================

/-- WS-OD (`v0.35.4`): **the upward link of a reply-stack frame** — seL4's
`replyNext`, a `call_stack_t` whose `isHead` bit says whether the pointer names
the frame pushed above this one or the scheduling context whose stack this frame
heads.  A sum type rather than two fields, so "head", "has a frame above" and
"off every stack" (`none`) are three states of one value and no object can claim
two of them at once.

Only the head carries the context.  That is the whole point of the encoding: a
frame taken out of the middle of a stack repairs its two neighbours and nothing
else (`cutReplyFrameOut` above the cut, `Reply.consumed` at the frame
itself), where a per-frame context field would have to be
cleared on every frame below the cut — an `O(depth)` walk, or, left undone, a
frame that names a context forever and can never be retyped or linked again. -/
inductive ReplyStackLink where
  /-- The frame pushed **above** this one on the same stack. -/
  | frame (above : SeLe4n.ReplyId)
  /-- This frame **heads** the stack of the named scheduling context. -/
  | head (sc : SeLe4n.SchedContextId)
deriving DecidableEq

namespace ReplyStackLink

/-- The reply id a `.frame` link names, if it is one. -/
@[inline] def frame? : ReplyStackLink → Option SeLe4n.ReplyId
  | .frame above => some above
  | .head _ => none

/-- The scheduling context a `.head` link names, if it is one. -/
@[inline] def head? : ReplyStackLink → Option SeLe4n.SchedContextId
  | .frame _ => none
  | .head sc => some sc

@[simp] theorem frame?_frame (above : SeLe4n.ReplyId) :
    (ReplyStackLink.frame above).frame? = some above := rfl
@[simp] theorem frame?_head (sc : SeLe4n.SchedContextId) :
    (ReplyStackLink.head sc).frame? = none := rfl
@[simp] theorem head?_frame (above : SeLe4n.ReplyId) :
    (ReplyStackLink.frame above).head? = none := rfl
@[simp] theorem head?_head (sc : SeLe4n.SchedContextId) :
    (ReplyStackLink.head sc).head? = some sc := rfl

/-- A stack link as two words, seL4's `call_stack_t` split by its `isHead`
bit: `frameCode` is the id of the frame above (`0` unless a `.frame` link) and
`headCode` the id of the context this frame heads (`0` unless a `.head` link),
so no link is both words `0`. -/
@[inline] def frameCode : Option ReplyStackLink → UInt64
  | some (.frame r) => r.word
  | _ => 0

/-- The head word of a stack link (`frameCode`'s twin). -/
@[inline] def headCode : Option ReplyStackLink → UInt64
  | some (.head sc) => sc.word
  | _ => 0

/-- The link two words stand for: a `.head` link when the head word is not `0`,
else a `.frame` link when the frame word is not `0`, else none. -/
@[inline] def ofCodes (f h : UInt64) : Option ReplyStackLink :=
  if h = 0 then (if f = 0 then none else some (.frame ⟨f⟩)) else some (.head ⟨h⟩)

@[simp] theorem ofCodes_zero : ofCodes 0 0 = none := rfl
@[simp] theorem frameCode_none : frameCode none = 0 := rfl
@[simp] theorem frameCode_frame (r : SeLe4n.ReplyId) : frameCode (some (.frame r)) = r.word := rfl
@[simp] theorem frameCode_head (sc : SeLe4n.SchedContextId) : frameCode (some (.head sc)) = 0 := rfl
@[simp] theorem headCode_none : headCode none = 0 := rfl
@[simp] theorem headCode_frame (r : SeLe4n.ReplyId) : headCode (some (.frame r)) = 0 := rfl
@[simp] theorem headCode_head (sc : SeLe4n.SchedContextId) : headCode (some (.head sc)) = sc.word := rfl

@[simp] theorem ofCodes_frame (r : SeLe4n.ReplyId) (h : r.word ≠ 0) :
    ofCodes r.word 0 = some (.frame r) := by
  simp [ofCodes, h]

@[simp] theorem ofCodes_head (f : UInt64) (sc : SeLe4n.SchedContextId) (h : sc.word ≠ 0) :
    ofCodes f sc.word = some (.head sc) := by
  simp [ofCodes, h]

/-- A link reads as heading `sc` exactly when its head word is `sc`'s and not
`0`: the word test a compiled reader makes instead of building the link. -/
theorem ofCodes_eq_head_iff (f h : UInt64) (sc : SeLe4n.SchedContextId) :
    ofCodes f h = some (.head sc) ↔ h = sc.word ∧ h ≠ 0 := by
  unfold ofCodes
  by_cases hh : h = 0
  · subst hh
    by_cases hf : f = 0 <;> simp [hf]
  · simp only [hh, if_false, Option.some.injEq, ReplyStackLink.head.injEq, ne_eq, not_false_eq_true,
      and_true]
    constructor
    · intro e; rw [← e]
    · intro e; cases sc; cases e; rfl

/-- A link reads as the frame `r` exactly when its head word is `0` and its
frame word is `r`'s and not `0` (`ofCodes_eq_head_iff`'s twin). -/
theorem ofCodes_eq_frame_iff (f h : UInt64) (r : SeLe4n.ReplyId) :
    ofCodes f h = some (.frame r) ↔ h = 0 ∧ f = r.word ∧ f ≠ 0 := by
  unfold ofCodes
  by_cases hh : h = 0
  · subst hh
    by_cases hf : f = 0
    · simp [hf]
    · simp only [if_true, hf, if_false, Option.some.injEq, ReplyStackLink.frame.injEq, true_and,
        ne_eq, not_false_eq_true, and_true]
      constructor
      · intro e; rw [← e]
      · intro e; cases r; cases e; rfl
  · simp [hh]

@[simp] theorem ofCodes_eq_none_iff (f h : UInt64) : ofCodes f h = none ↔ f = 0 ∧ h = 0 := by
  unfold ofCodes
  by_cases hh : h = 0 <;> by_cases hf : f = 0 <;> simp [hh, hf]

/-- A context a link reads as heading is never the reserved id: the view reads a
head only off a nonzero word, so a head read off a stored link can be written
back as the same word (`ofCodes_head`). -/
theorem word_ne_zero_of_ofCodes_head {f h : UInt64} {sc : SeLe4n.SchedContextId}
    (e : ofCodes f h = some (.head sc)) : sc.word ≠ 0 := by
  unfold ofCodes at e
  by_cases hh : h = 0
  · rw [if_pos hh] at e; split at e <;> cases e
  · rw [if_neg hh] at e; cases e; exact hh

end ReplyStackLink

/-- First-class scheduling context object for CBS scheduling.

- `budget`: configured CBS budget — the amount replenished each period.
- `budgetRemaining`: current remaining ticks — decremented each tick,
  refilled up to `budget` on replenishment.
- `period`: replenishment period in ticks.
- `badge`: the word a timeout fault on this context carries (seL4-MCS's
  `scBadge`), set by a configure.
- `sporadic`: whether the context's refills are sporadic (seL4-MCS's
  `scSporadic`, bit 0 of a configure's flags word).
- `periodStart`: absolute tick at which the current period started.
- `replenishments`: pending replenishment events (bounded list).
- `boundThread`: the thread currently bound to this SchedContext (at most one).
- `scReply`: the head of this SchedContext's MCS reply stack — the innermost
  Reply object through which the context has been donated (seL4-MCS's
  `sc->scReply`).  `none` when the context has not been donated through any
  Call.  See `donationChainWellFormed`.
- `isActive`: whether this SchedContext is actively scheduling a thread. -/
structure SchedContext where
  scId : SeLe4n.SchedContextId
  budget : Budget
  period : Period
  /-- WS-SX SX6.4: seL4-MCS's `scBadge`, the configure's badge word.  A
      scheduling context carries no priority, deadline or domain: those are the
      thread's (`TCB.priority`, `TCB.domain`), as in seL4-MCS. -/
  badge : UInt64 := 0
  /-- WS-SX SX6.4: seL4-MCS's `scSporadic`, bit 0
      (`seL4_SchedContext_Sporadic`) of the configure's flags word. -/
  sporadic : Bool := false
  /-- seL4-MCS's `scRefillMax`: the most refills the context holds, its head
      among them, read through `SchedContext.refillLimit`.  A configure sets it
      to `extra_refills + MIN_REFILLS` (`MIN_REFILLS` for a round-robin
      context, whose budget equals its period), as
      `invokeSchedControl_ConfigureFlags` hands `refill_new` /
      `refill_update` their `max_refills`; the refill capacity the object
      holds, `maxReplenishments`, bounds it.  A context never configured
      holds the capacity. -/
  refillMax : UInt64 := maxRefillsWord
  budgetRemaining : Budget
  periodStart : UInt64 := 0
  /-- WS-ZA ZA5.2: the pending replenishments, read through
      `SchedContext.replenishments` and written through
      `SchedContext.withReplenishments`.  The first entry is held in the
      context's own fields (`refillHeadPresent`, `refillHeadAmount`,
      `refillHeadEligibleAt`), so the refill a configure installs is written
      in the context's slot; a list held whole was two fresh cells on a
      context with no refill yet. -/
  refillHeadPresent : Bool := false
  refillHeadAmount : UInt64 := 0
  refillHeadEligibleAt : UInt64 := 0
  /-- WS-ZA ZA6.3: the replenishments after the first, as seL4-MCS keeps its
      refills in the scheduling context's own storage (`sc_refills`): a count
      and `maxReplenishments - 1` slots of the context's own fields, read
      through `SchedContext.refillTail`.  A refill scheduled behind the first
      writes a slot in place; a list was a fresh cell and a fresh entry. -/
  refillTailCount : UInt64 := 0
  refillSlot1Amount : UInt64 := 0
  refillSlot1EligibleAt : UInt64 := 0
  refillSlot2Amount : UInt64 := 0
  refillSlot2EligibleAt : UInt64 := 0
  refillSlot3Amount : UInt64 := 0
  refillSlot3EligibleAt : UInt64 := 0
  refillSlot4Amount : UInt64 := 0
  refillSlot4EligibleAt : UInt64 := 0
  refillSlot5Amount : UInt64 := 0
  refillSlot5EligibleAt : UInt64 := 0
  refillSlot6Amount : UInt64 := 0
  refillSlot6EligibleAt : UInt64 := 0
  refillSlot7Amount : UInt64 := 0
  refillSlot7EligibleAt : UInt64 := 0
  /-- WS-ZA ZA5.2: the thread this context is bound to, as its code
      (`SeLe4n.ThreadId.optCode`; `0` is none), read through
      `SchedContext.boundThread`.  A bound thread written as `some t` was a heap
      cell on every bind and donation. -/
  boundThreadCode : UInt64 := 0
  /-- WS-OD OD2.1: the head of this SchedContext's MCS reply stack — seL4-MCS's
      `sc->scReply`.  A `Call` that donates this context pushes the donor's
      Reply object here (`Reply.next = some (.head scId)`, `Reply.prev` = the
      previous head, whose own `next` becomes `.frame` of the pushed Reply since
      `v0.35.4`), and the donation return pops it; the stack is what makes
      donation *transitive*, so a passive server can itself Call and pass the
      context on.  `Reply.wellFormed`'s docstring has named this field since
      SM6.D — it is built rather than designed around, and building it is also
      what keeps the call footprint inside `maxLockSetSize`: the push reads the
      previous head off an object the footprint already write-locks, instead of
      re-deriving it from the owner's TCB and the outer reply.

      The chain this field heads is constrained by `donationChainWellFormed`
      (`SeLe4n/Kernel/IPC/Invariant/Defs.lean`) and erased by
      `projectKernelObject`, in the same class as `boundThread`.  Held as one
      word, seL4's pointer: the head reply's id, `0` for none; read through
      `SchedContext.scReply`, so a donation push or pop writes a word and
      builds nothing. -/
  scReplyCode : UInt64 := 0
  isActive : Bool := false
  /-- WS-ZA ZA6.3: the context's place in a core's release queue, which links
      through the scheduling contexts as seL4-MCS's links through the TCBs
      (`tcbSchedNext` in the release queue): the next context's id
      (`SeLe4n.SchedContextId.linkCode`; `0` is none, never queued), the core whose queue
      holds it as a word (core `c`'s index `c.val`, and `numCores`, one past
      the last core, on none: core 0 is a core), and the time its
      queued refill is released.  The queue is singly linked: an insert walks
      from the head to its sorted place anyway, and a removal walks the same
      way to the predecessor.  The queue's head is the core's
      (`SchedulerState.releaseHeadCode`); the links agree with the abstract
      queue (`SystemState.releaseQueueRefined`). -/
  releaseNextCode : UInt64 := 0
  releaseCoreCode : UInt64 := noReleaseCoreWord
  releaseAt : UInt64 := 0
  /-- WS-ZA ZA6.5: the time this context has been charged for since it was
      last read, seL4-MCS's `sc->scConsumed`.  Every charge adds the time run
      (`SchedContext.chargeBudget`, as seL4's `chargeBudget` adds its
      `consumed`), and the read takes it back (`SchedContext.updateConsumed`,
      seL4's `schedContext_updateConsumed`).  A number held in the context's
      own slot, as the refills are, so a charge allocates nothing.  Outside the
      refill view (`SchedContext.refillView`): no refill invariant reads it. -/
  consumed : UInt64 := 0
  /-- WS-ZA ZA6.6: **the thread that has yielded to this context**, seL4-MCS's
      `sc->scYieldFrom`: the thread's id itself, `0` for none (as seL4's
      `NULL`; id `0` is the reserved sentinel).  The thread names the context back
      (`TCB.yieldToCode`, `tcb->tcbYieldTo`); the two ends agree kernel-wide
      (`SystemState.yieldLinksAgree`).  A plain number in the context's own
      slot, as `boundThreadCode` holds a binding.  Outside the refill view. -/
  yieldFromCode : UInt64 := 0
  /-- **The notification this context is bound to** (seL4-MCS's
      `scNotification`), as the notification's id itself, `0` for none (as
      seL4's `NULL`; the reserved id names no object and a bind refuses it),
      read through `SchedContext.notification`.  The notification names the
      context back (`Notification.schedContextCode`, seL4-MCS's
      `ntfnSchedContext`).  A plain number in the context's own slot, as
      `yieldFromCode` holds the yield link.  Outside the refill view. -/
  notificationCode : UInt64 := 0
deriving Repr

/-- WS-ZA ZA5.2: the thread this context is bound to, read from its code.
Reducible, so a record update that leaves the code alone reads the old value by
`rfl`.  Written as `boundThreadCode := SeLe4n.ThreadId.linkCode t`. -/
@[reducible, inline] def SchedContext.boundThread (sc : SchedContext) :
    Option SeLe4n.ThreadId :=
  SeLe4n.ThreadId.ofLinkCode sc.boundThreadCode

/-- The head of this context's reply stack, read from its word.  Reducible, so
a record update that leaves the word alone reads the old head by `rfl`.  Written
as `scReplyCode := r.word` (`0` for none). -/
@[reducible, inline] def SchedContext.scReply (sc : SchedContext) :
    Option SeLe4n.ReplyId :=
  SeLe4n.ReplyId.ofLinkCode sc.scReplyCode

/-- The notification this context is bound to, read from its code.  Reducible,
so a record update that leaves the code alone reads the old value by `rfl`.
Written as `notificationCode := n.word` (`0` for none). -/
@[reducible, inline] def SchedContext.notification (sc : SchedContext) :
    Option SeLe4n.ObjId :=
  SeLe4n.ObjId.ofLinkCode sc.notificationCode

/-- WS-ZA ZA6.5: the context with `t` more consumed time (seL4-MCS's
`sc->scConsumed += consumed` in `chargeBudget`).  One field written, so a
context held once is written in place. -/
@[inline] def SchedContext.addConsumed (sc : SchedContext) (t : UInt64) : SchedContext :=
  { sc with consumed := timeAdd sc.consumed t }

/-- WS-ZA ZA6.5: the context after a read of its consumed time (seL4-MCS's
`schedContext_updateConsumed`): the read returns the whole count, a word, in the
one message register it has, and the count restarts at 0.  seL4 keeps back what
one read cannot return (`getMaxTicksToUs()`, its conversion to microseconds);
this kernel's time is in ticks, so one register always holds the count. -/
@[inline] def SchedContext.updateConsumed (sc : SchedContext) : SchedContext :=
  { sc with consumed := 0 }

/-- WS-ZA ZA6.3: how many replenishments the context holds after its first. -/
def refillTailCapacity : Nat := maxReplenishments - 1

/-- `refillTailCapacity`, as the word the kernel compares. -/
@[inline] def refillTailCapacityWord (_ : Unit := ()) : UInt64 := 7

theorem refillTailCapacityWord_toNat : refillTailCapacityWord.toNat = refillTailCapacity := rfl

/-- **The most refills the context may hold**, its head among them: its
`refillMax` (seL4-MCS's `scRefillMax`, which `refill_full` compares
`refill_size` against), held between `MIN_REFILLS` and the refill capacity the
object holds.  Every configure writes a `refillMax` in that range (the decode
refuses `extra_refills` beyond `configureMaxExtraRefills`, and a round-robin
configure writes `MIN_REFILLS`), so on every configured context this is its
`refillMax`; the bound makes the capacity a fact of the definition rather than of
the callers. -/
@[inline] def SchedContext.refillLimit (sc : SchedContext) : UInt64 :=
  timeMin (if sc.refillMax ≤ minRefillsWord then minRefillsWord else sc.refillMax) maxRefillsWord

theorem SchedContext.refillLimit_toNat (sc : SchedContext) :
    sc.refillLimit.toNat =
      min (max sc.refillMax.toNat configureMinRefills) maxReplenishments := by
  unfold SchedContext.refillLimit
  rw [timeMin_toNat, maxRefillsWord_toNat]
  split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le, minRefillsWord_toNat] at h
  · rw [minRefillsWord_toNat]; omega
  · omega

theorem SchedContext.refillLimit_le (sc : SchedContext) :
    sc.refillLimit.toNat ≤ maxReplenishments := by
  rw [sc.refillLimit_toNat]; exact Nat.min_le_right _ _

theorem SchedContext.minRefills_le_refillLimit (sc : SchedContext) :
    configureMinRefills ≤ sc.refillLimit.toNat := by
  rw [sc.refillLimit_toNat]; unfold configureMinRefills maxReplenishments; omega

/-- WS-ZA ZA6.3: the `i`-th replenishment after the first (`0`-based), read
from its slot; past the last slot, an empty entry. -/
@[inline] def SchedContext.tailSlot (sc : SchedContext) : Nat → ReplenishmentEntry
  | 0 => { amount := ⟨sc.refillSlot1Amount⟩, eligibleAt := sc.refillSlot1EligibleAt }
  | 1 => { amount := ⟨sc.refillSlot2Amount⟩, eligibleAt := sc.refillSlot2EligibleAt }
  | 2 => { amount := ⟨sc.refillSlot3Amount⟩, eligibleAt := sc.refillSlot3EligibleAt }
  | 3 => { amount := ⟨sc.refillSlot4Amount⟩, eligibleAt := sc.refillSlot4EligibleAt }
  | 4 => { amount := ⟨sc.refillSlot5Amount⟩, eligibleAt := sc.refillSlot5EligibleAt }
  | 5 => { amount := ⟨sc.refillSlot6Amount⟩, eligibleAt := sc.refillSlot6EligibleAt }
  | 6 => { amount := ⟨sc.refillSlot7Amount⟩, eligibleAt := sc.refillSlot7EligibleAt }
  | _ => { amount := ⟨0⟩, eligibleAt := 0 }

/-- WS-ZA ZA6.3: the context with its `i`-th replenishment after the first
written into its slot; past the last slot, the context as it is.  Each arm is
one record update, so a context held once is written in place. -/
@[inline] def SchedContext.setTailSlot (sc : SchedContext) (i : Nat) (e : ReplenishmentEntry) :
    SchedContext :=
  match i with
  | 0 => { sc with refillSlot1Amount := e.amount.word, refillSlot1EligibleAt := e.eligibleAt }
  | 1 => { sc with refillSlot2Amount := e.amount.word, refillSlot2EligibleAt := e.eligibleAt }
  | 2 => { sc with refillSlot3Amount := e.amount.word, refillSlot3EligibleAt := e.eligibleAt }
  | 3 => { sc with refillSlot4Amount := e.amount.word, refillSlot4EligibleAt := e.eligibleAt }
  | 4 => { sc with refillSlot5Amount := e.amount.word, refillSlot5EligibleAt := e.eligibleAt }
  | 5 => { sc with refillSlot6Amount := e.amount.word, refillSlot6EligibleAt := e.eligibleAt }
  | 6 => { sc with refillSlot7Amount := e.amount.word, refillSlot7EligibleAt := e.eligibleAt }
  | _ => sc

/-- WS-ZA ZA6.3: the replenishments after the first, read from the slots. -/
def SchedContext.refillTail (sc : SchedContext) : List ReplenishmentEntry :=
  (List.range (min sc.refillTailCount.toNat refillTailCapacity)).map sc.tailSlot

/-- WS-ZA ZA5.2: the context's pending replenishments, its first entry read
from its fields and the rest from its slots (ZA6.3).  A record update that
leaves the refill fields alone reads the old list (`replenishments_mk_self`). -/
@[inline] def SchedContext.replenishments (sc : SchedContext) :
    List ReplenishmentEntry :=
  if sc.refillHeadPresent then
    { amount := ⟨sc.refillHeadAmount⟩, eligibleAt := sc.refillHeadEligibleAt } :: sc.refillTail
  else []

/-- WS-ZA ZA5.2: a record update that leaves the refill fields reads the old
list. -/
@[simp] theorem SchedContext.replenishments_mk_self (sc : SchedContext)
    (scId : SeLe4n.SchedContextId) (budget : Budget) (period : Period)
    (badge : UInt64) (sporadic : Bool) (refillMax : UInt64)
    (budgetRemaining : Budget) (periodStart : UInt64) (boundThreadCode : UInt64)
    (scReplyCode : UInt64)
    (isActive : Bool) (releaseNextCode : UInt64)
    (releaseCoreCode : UInt64) (releaseAt : UInt64) (consumed : UInt64) (yieldFromCode : UInt64)
    (notificationCode : UInt64) :
    (SchedContext.mk scId budget period badge sporadic refillMax budgetRemaining periodStart sc.refillHeadPresent sc.refillHeadAmount sc.refillHeadEligibleAt sc.refillTailCount sc.refillSlot1Amount sc.refillSlot1EligibleAt sc.refillSlot2Amount sc.refillSlot2EligibleAt sc.refillSlot3Amount sc.refillSlot3EligibleAt sc.refillSlot4Amount sc.refillSlot4EligibleAt sc.refillSlot5Amount sc.refillSlot5EligibleAt sc.refillSlot6Amount sc.refillSlot6EligibleAt sc.refillSlot7Amount sc.refillSlot7EligibleAt boundThreadCode scReplyCode isActive releaseNextCode releaseCoreCode releaseAt consumed yieldFromCode notificationCode).replenishments = sc.replenishments := rfl

/-- WS-ZA ZA6.3: a context with a first entry reads it first. -/
@[simp] theorem SchedContext.replenishments_of_present {sc : SchedContext}
    (h : sc.refillHeadPresent = true) :
    sc.replenishments =
      { amount := ⟨sc.refillHeadAmount⟩, eligibleAt := sc.refillHeadEligibleAt } :: sc.refillTail := by
  simp [SchedContext.replenishments, h]

/-- WS-ZA ZA6.3: a context with no first entry holds none. -/
@[simp] theorem SchedContext.replenishments_of_not_present {sc : SchedContext}
    (h : sc.refillHeadPresent = false) : sc.replenishments = [] := by
  simp [SchedContext.replenishments, h]

/-- WS-ZA ZA6.3: a context with no replenishment after its first holds none. -/
@[simp] theorem SchedContext.refillTail_of_count_zero {sc : SchedContext}
    (h : sc.refillTailCount = 0) : sc.refillTail = [] := by
  simp [SchedContext.refillTail, h]

/-- WS-ZA ZA6.3: the slots from `i` on written with `l`, one slot each. -/
def SchedContext.writeTail (sc : SchedContext) : Nat → List ReplenishmentEntry → SchedContext
  | _, [] => sc
  | i, e :: l => (sc.setTailSlot i e).writeTail (i + 1) l

/-- WS-ZA ZA5.2: the context with `rs` as its pending replenishments, the first
entry written into its fields and the rest into its slots (ZA6.3). -/
@[inline] def SchedContext.withReplenishments (sc : SchedContext)
    (rs : List ReplenishmentEntry) : SchedContext :=
  { sc.writeTail 0 rs.tail with
    refillHeadPresent := !rs.isEmpty
    refillHeadAmount := match rs with | e :: _ => e.amount.word | [] => sc.refillHeadAmount
    refillHeadEligibleAt := match rs with | e :: _ => e.eligibleAt | [] => sc.refillHeadEligibleAt
    refillTailCount := UInt64.ofNat rs.tail.length }

@[simp] theorem SchedContext.setTailSlot_scId (sc : SchedContext) (i : Nat) (e : ReplenishmentEntry) :
    (sc.setTailSlot i e).scId = sc.scId := by
  unfold SchedContext.setTailSlot; split <;> rfl

@[simp] theorem SchedContext.setTailSlot_budget (sc : SchedContext) (i : Nat) (e : ReplenishmentEntry) :
    (sc.setTailSlot i e).budget = sc.budget := by
  unfold SchedContext.setTailSlot; split <;> rfl

@[simp] theorem SchedContext.setTailSlot_period (sc : SchedContext) (i : Nat) (e : ReplenishmentEntry) :
    (sc.setTailSlot i e).period = sc.period := by
  unfold SchedContext.setTailSlot; split <;> rfl

@[simp] theorem SchedContext.setTailSlot_badge (sc : SchedContext) (i : Nat) (e : ReplenishmentEntry) :
    (sc.setTailSlot i e).badge = sc.badge := by
  unfold SchedContext.setTailSlot; split <;> rfl

@[simp] theorem SchedContext.setTailSlot_sporadic (sc : SchedContext) (i : Nat) (e : ReplenishmentEntry) :
    (sc.setTailSlot i e).sporadic = sc.sporadic := by
  unfold SchedContext.setTailSlot; split <;> rfl

@[simp] theorem SchedContext.setTailSlot_budgetRemaining (sc : SchedContext) (i : Nat) (e : ReplenishmentEntry) :
    (sc.setTailSlot i e).budgetRemaining = sc.budgetRemaining := by
  unfold SchedContext.setTailSlot; split <;> rfl

@[simp] theorem SchedContext.setTailSlot_periodStart (sc : SchedContext) (i : Nat) (e : ReplenishmentEntry) :
    (sc.setTailSlot i e).periodStart = sc.periodStart := by
  unfold SchedContext.setTailSlot; split <;> rfl

@[simp] theorem SchedContext.setTailSlot_boundThreadCode (sc : SchedContext) (i : Nat) (e : ReplenishmentEntry) :
    (sc.setTailSlot i e).boundThreadCode = sc.boundThreadCode := by
  unfold SchedContext.setTailSlot; split <;> rfl

@[simp] theorem SchedContext.setTailSlot_scReplyCode (sc : SchedContext) (i : Nat) (e : ReplenishmentEntry) :
    (sc.setTailSlot i e).scReplyCode = sc.scReplyCode := by
  unfold SchedContext.setTailSlot; split <;> rfl

@[simp] theorem SchedContext.setTailSlot_scReply (sc : SchedContext) (i : Nat) (e : ReplenishmentEntry) :
    (sc.setTailSlot i e).scReply = sc.scReply := by
  simp only [SchedContext.scReply, SchedContext.setTailSlot_scReplyCode]

@[simp] theorem SchedContext.setTailSlot_isActive (sc : SchedContext) (i : Nat) (e : ReplenishmentEntry) :
    (sc.setTailSlot i e).isActive = sc.isActive := by
  unfold SchedContext.setTailSlot; split <;> rfl

@[simp] theorem SchedContext.setTailSlot_releaseNextCode (sc : SchedContext) (i : Nat) (e : ReplenishmentEntry) :
    (sc.setTailSlot i e).releaseNextCode = sc.releaseNextCode := by
  unfold SchedContext.setTailSlot; split <;> rfl

@[simp] theorem SchedContext.setTailSlot_releaseCoreCode (sc : SchedContext) (i : Nat) (e : ReplenishmentEntry) :
    (sc.setTailSlot i e).releaseCoreCode = sc.releaseCoreCode := by
  unfold SchedContext.setTailSlot; split <;> rfl

@[simp] theorem SchedContext.setTailSlot_releaseAt (sc : SchedContext) (i : Nat) (e : ReplenishmentEntry) :
    (sc.setTailSlot i e).releaseAt = sc.releaseAt := by
  unfold SchedContext.setTailSlot; split <;> rfl

@[simp] theorem SchedContext.setTailSlot_refillHeadPresent (sc : SchedContext) (i : Nat) (e : ReplenishmentEntry) :
    (sc.setTailSlot i e).refillHeadPresent = sc.refillHeadPresent := by
  unfold SchedContext.setTailSlot; split <;> rfl

@[simp] theorem SchedContext.setTailSlot_refillHeadAmount (sc : SchedContext) (i : Nat) (e : ReplenishmentEntry) :
    (sc.setTailSlot i e).refillHeadAmount = sc.refillHeadAmount := by
  unfold SchedContext.setTailSlot; split <;> rfl

@[simp] theorem SchedContext.setTailSlot_refillHeadEligibleAt (sc : SchedContext) (i : Nat) (e : ReplenishmentEntry) :
    (sc.setTailSlot i e).refillHeadEligibleAt = sc.refillHeadEligibleAt := by
  unfold SchedContext.setTailSlot; split <;> rfl

@[simp] theorem SchedContext.setTailSlot_refillTailCount (sc : SchedContext) (i : Nat) (e : ReplenishmentEntry) :
    (sc.setTailSlot i e).refillTailCount = sc.refillTailCount := by
  unfold SchedContext.setTailSlot; split <;> rfl

@[simp] theorem SchedContext.writeTail_scId (sc : SchedContext) (i : Nat) (l : List ReplenishmentEntry) :
    (sc.writeTail i l).scId = sc.scId := by
  induction l generalizing sc i with
  | nil => rfl
  | cons e l ih => simp only [SchedContext.writeTail, ih, SchedContext.setTailSlot_scId]

@[simp] theorem SchedContext.writeTail_budget (sc : SchedContext) (i : Nat) (l : List ReplenishmentEntry) :
    (sc.writeTail i l).budget = sc.budget := by
  induction l generalizing sc i with
  | nil => rfl
  | cons e l ih => simp only [SchedContext.writeTail, ih, SchedContext.setTailSlot_budget]

@[simp] theorem SchedContext.writeTail_period (sc : SchedContext) (i : Nat) (l : List ReplenishmentEntry) :
    (sc.writeTail i l).period = sc.period := by
  induction l generalizing sc i with
  | nil => rfl
  | cons e l ih => simp only [SchedContext.writeTail, ih, SchedContext.setTailSlot_period]

@[simp] theorem SchedContext.writeTail_badge (sc : SchedContext) (i : Nat) (l : List ReplenishmentEntry) :
    (sc.writeTail i l).badge = sc.badge := by
  induction l generalizing sc i with
  | nil => rfl
  | cons e l ih => simp only [SchedContext.writeTail, ih, SchedContext.setTailSlot_badge]

@[simp] theorem SchedContext.writeTail_sporadic (sc : SchedContext) (i : Nat) (l : List ReplenishmentEntry) :
    (sc.writeTail i l).sporadic = sc.sporadic := by
  induction l generalizing sc i with
  | nil => rfl
  | cons e l ih => simp only [SchedContext.writeTail, ih, SchedContext.setTailSlot_sporadic]

@[simp] theorem SchedContext.writeTail_budgetRemaining (sc : SchedContext) (i : Nat) (l : List ReplenishmentEntry) :
    (sc.writeTail i l).budgetRemaining = sc.budgetRemaining := by
  induction l generalizing sc i with
  | nil => rfl
  | cons e l ih => simp only [SchedContext.writeTail, ih, SchedContext.setTailSlot_budgetRemaining]

@[simp] theorem SchedContext.writeTail_periodStart (sc : SchedContext) (i : Nat) (l : List ReplenishmentEntry) :
    (sc.writeTail i l).periodStart = sc.periodStart := by
  induction l generalizing sc i with
  | nil => rfl
  | cons e l ih => simp only [SchedContext.writeTail, ih, SchedContext.setTailSlot_periodStart]

@[simp] theorem SchedContext.writeTail_boundThreadCode (sc : SchedContext) (i : Nat) (l : List ReplenishmentEntry) :
    (sc.writeTail i l).boundThreadCode = sc.boundThreadCode := by
  induction l generalizing sc i with
  | nil => rfl
  | cons e l ih => simp only [SchedContext.writeTail, ih, SchedContext.setTailSlot_boundThreadCode]

@[simp] theorem SchedContext.writeTail_scReplyCode (sc : SchedContext) (i : Nat) (l : List ReplenishmentEntry) :
    (sc.writeTail i l).scReplyCode = sc.scReplyCode := by
  induction l generalizing sc i with
  | nil => rfl
  | cons e l ih => simp only [SchedContext.writeTail, ih, SchedContext.setTailSlot_scReplyCode]

@[simp] theorem SchedContext.writeTail_scReply (sc : SchedContext) (i : Nat) (l : List ReplenishmentEntry) :
    (sc.writeTail i l).scReply = sc.scReply := by
  simp only [SchedContext.scReply, SchedContext.writeTail_scReplyCode]

@[simp] theorem SchedContext.writeTail_isActive (sc : SchedContext) (i : Nat) (l : List ReplenishmentEntry) :
    (sc.writeTail i l).isActive = sc.isActive := by
  induction l generalizing sc i with
  | nil => rfl
  | cons e l ih => simp only [SchedContext.writeTail, ih, SchedContext.setTailSlot_isActive]

@[simp] theorem SchedContext.writeTail_releaseNextCode (sc : SchedContext) (i : Nat) (l : List ReplenishmentEntry) :
    (sc.writeTail i l).releaseNextCode = sc.releaseNextCode := by
  induction l generalizing sc i with
  | nil => rfl
  | cons e l ih => simp only [SchedContext.writeTail, ih, SchedContext.setTailSlot_releaseNextCode]

@[simp] theorem SchedContext.writeTail_releaseCoreCode (sc : SchedContext) (i : Nat) (l : List ReplenishmentEntry) :
    (sc.writeTail i l).releaseCoreCode = sc.releaseCoreCode := by
  induction l generalizing sc i with
  | nil => rfl
  | cons e l ih => simp only [SchedContext.writeTail, ih, SchedContext.setTailSlot_releaseCoreCode]

@[simp] theorem SchedContext.writeTail_releaseAt (sc : SchedContext) (i : Nat) (l : List ReplenishmentEntry) :
    (sc.writeTail i l).releaseAt = sc.releaseAt := by
  induction l generalizing sc i with
  | nil => rfl
  | cons e l ih => simp only [SchedContext.writeTail, ih, SchedContext.setTailSlot_releaseAt]

@[simp] theorem SchedContext.writeTail_refillHeadPresent (sc : SchedContext) (i : Nat) (l : List ReplenishmentEntry) :
    (sc.writeTail i l).refillHeadPresent = sc.refillHeadPresent := by
  induction l generalizing sc i with
  | nil => rfl
  | cons e l ih => simp only [SchedContext.writeTail, ih, SchedContext.setTailSlot_refillHeadPresent]

@[simp] theorem SchedContext.writeTail_refillHeadAmount (sc : SchedContext) (i : Nat) (l : List ReplenishmentEntry) :
    (sc.writeTail i l).refillHeadAmount = sc.refillHeadAmount := by
  induction l generalizing sc i with
  | nil => rfl
  | cons e l ih => simp only [SchedContext.writeTail, ih, SchedContext.setTailSlot_refillHeadAmount]

@[simp] theorem SchedContext.writeTail_refillHeadEligibleAt (sc : SchedContext) (i : Nat) (l : List ReplenishmentEntry) :
    (sc.writeTail i l).refillHeadEligibleAt = sc.refillHeadEligibleAt := by
  induction l generalizing sc i with
  | nil => rfl
  | cons e l ih => simp only [SchedContext.writeTail, ih, SchedContext.setTailSlot_refillHeadEligibleAt]

@[simp] theorem SchedContext.writeTail_refillTailCount (sc : SchedContext) (i : Nat) (l : List ReplenishmentEntry) :
    (sc.writeTail i l).refillTailCount = sc.refillTailCount := by
  induction l generalizing sc i with
  | nil => rfl
  | cons e l ih => simp only [SchedContext.writeTail, ih, SchedContext.setTailSlot_refillTailCount]

@[simp] theorem SchedContext.withReplenishments_scId (sc : SchedContext)
    (rs : List ReplenishmentEntry) : (sc.withReplenishments rs).scId = sc.scId := by
  simp [SchedContext.withReplenishments]

@[simp] theorem SchedContext.withReplenishments_budget (sc : SchedContext)
    (rs : List ReplenishmentEntry) : (sc.withReplenishments rs).budget = sc.budget := by
  simp [SchedContext.withReplenishments]

@[simp] theorem SchedContext.withReplenishments_period (sc : SchedContext)
    (rs : List ReplenishmentEntry) : (sc.withReplenishments rs).period = sc.period := by
  simp [SchedContext.withReplenishments]

@[simp] theorem SchedContext.withReplenishments_badge (sc : SchedContext)
    (rs : List ReplenishmentEntry) : (sc.withReplenishments rs).badge = sc.badge := by
  simp [SchedContext.withReplenishments]

@[simp] theorem SchedContext.withReplenishments_sporadic (sc : SchedContext)
    (rs : List ReplenishmentEntry) : (sc.withReplenishments rs).sporadic = sc.sporadic := by
  simp [SchedContext.withReplenishments]

@[simp] theorem SchedContext.withReplenishments_budgetRemaining (sc : SchedContext)
    (rs : List ReplenishmentEntry) : (sc.withReplenishments rs).budgetRemaining = sc.budgetRemaining := by
  simp [SchedContext.withReplenishments]

@[simp] theorem SchedContext.withReplenishments_periodStart (sc : SchedContext)
    (rs : List ReplenishmentEntry) : (sc.withReplenishments rs).periodStart = sc.periodStart := by
  simp [SchedContext.withReplenishments]

@[simp] theorem SchedContext.withReplenishments_boundThreadCode (sc : SchedContext)
    (rs : List ReplenishmentEntry) : (sc.withReplenishments rs).boundThreadCode = sc.boundThreadCode := by
  simp [SchedContext.withReplenishments]

@[simp] theorem SchedContext.withReplenishments_scReplyCode (sc : SchedContext)
    (rs : List ReplenishmentEntry) : (sc.withReplenishments rs).scReplyCode = sc.scReplyCode := by
  simp [SchedContext.withReplenishments]

@[simp] theorem SchedContext.withReplenishments_scReply (sc : SchedContext)
    (rs : List ReplenishmentEntry) : (sc.withReplenishments rs).scReply = sc.scReply := by
  simp only [SchedContext.scReply, SchedContext.withReplenishments_scReplyCode]

@[simp] theorem SchedContext.withReplenishments_isActive (sc : SchedContext)
    (rs : List ReplenishmentEntry) : (sc.withReplenishments rs).isActive = sc.isActive := by
  simp [SchedContext.withReplenishments]

@[simp] theorem SchedContext.withReplenishments_releaseNextCode (sc : SchedContext)
    (rs : List ReplenishmentEntry) : (sc.withReplenishments rs).releaseNextCode = sc.releaseNextCode := by
  simp [SchedContext.withReplenishments]

@[simp] theorem SchedContext.withReplenishments_releaseCoreCode (sc : SchedContext)
    (rs : List ReplenishmentEntry) : (sc.withReplenishments rs).releaseCoreCode = sc.releaseCoreCode := by
  simp [SchedContext.withReplenishments]

@[simp] theorem SchedContext.withReplenishments_releaseAt (sc : SchedContext)
    (rs : List ReplenishmentEntry) : (sc.withReplenishments rs).releaseAt = sc.releaseAt := by
  simp [SchedContext.withReplenishments]

/-- WS-ZA ZA6.3: a slot written reads back; every other slot reads as before. -/
theorem SchedContext.tailSlot_setTailSlot (sc : SchedContext) (i j : Nat) (e : ReplenishmentEntry)
    (hi : i < refillTailCapacity) :
    (sc.setTailSlot i e).tailSlot j = if j = i then e else sc.tailSlot j := by
  rcases e with ⟨⟨a⟩, t⟩
  have hi' : i < 7 := hi
  match i, hi' with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [SchedContext.setTailSlot, SchedContext.tailSlot]
    | _ + 7 => simp [SchedContext.tailSlot]

/-- WS-ZA ZA6.3: writing the slots from `i` on leaves the slots before `i`. -/
theorem SchedContext.writeTail_tailSlot_lt (sc : SchedContext) (i j : Nat)
    (l : List ReplenishmentEntry) (hj : j < i) (hl : i + l.length ≤ refillTailCapacity) :
    (sc.writeTail i l).tailSlot j = sc.tailSlot j := by
  induction l generalizing sc i with
  | nil => rfl
  | cons e l ih =>
    simp only [List.length_cons] at hl
    simp only [SchedContext.writeTail]
    rw [ih _ (i + 1) (by omega) (by omega),
      SchedContext.tailSlot_setTailSlot _ _ _ _ (by omega), if_neg (by omega)]

/-- WS-ZA ZA6.3: writing the slots from `i` on with `l` puts `l`'s `k`-th entry
in slot `i + k`. -/
theorem SchedContext.writeTail_tailSlot (sc : SchedContext) (i : Nat)
    (l : List ReplenishmentEntry) (hl : i + l.length ≤ refillTailCapacity) (k : Nat)
    (hk : k < l.length) :
    (sc.writeTail i l).tailSlot (i + k) = l[k] := by
  induction l generalizing sc i k with
  | nil => simp at hk
  | cons e l ih =>
    simp only [List.length_cons] at hl hk
    simp only [SchedContext.writeTail]
    cases k with
    | zero =>
      rw [SchedContext.writeTail_tailSlot_lt _ _ _ _ (by omega) (by omega),
        SchedContext.tailSlot_setTailSlot _ _ _ _ (by omega), if_pos (by omega)]
      rfl
    | succ k =>
      rw [show i + (k + 1) = (i + 1) + k by omega, ih _ (i + 1) (by omega) k (by omega)]
      rfl

/-- WS-ZA ZA6.3: the slots read through a record update of the other fields. -/
theorem SchedContext.tailSlot_of_slots_eq {sc sc' : SchedContext}
    (h1 : sc'.refillSlot1Amount = sc.refillSlot1Amount ∧ sc'.refillSlot1EligibleAt = sc.refillSlot1EligibleAt)
    (h2 : sc'.refillSlot2Amount = sc.refillSlot2Amount ∧ sc'.refillSlot2EligibleAt = sc.refillSlot2EligibleAt)
    (h3 : sc'.refillSlot3Amount = sc.refillSlot3Amount ∧ sc'.refillSlot3EligibleAt = sc.refillSlot3EligibleAt)
    (h4 : sc'.refillSlot4Amount = sc.refillSlot4Amount ∧ sc'.refillSlot4EligibleAt = sc.refillSlot4EligibleAt)
    (h5 : sc'.refillSlot5Amount = sc.refillSlot5Amount ∧ sc'.refillSlot5EligibleAt = sc.refillSlot5EligibleAt)
    (h6 : sc'.refillSlot6Amount = sc.refillSlot6Amount ∧ sc'.refillSlot6EligibleAt = sc.refillSlot6EligibleAt)
    (h7 : sc'.refillSlot7Amount = sc.refillSlot7Amount ∧ sc'.refillSlot7EligibleAt = sc.refillSlot7EligibleAt)
    (j : Nat) : sc'.tailSlot j = sc.tailSlot j := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 =>
    simp only [SchedContext.tailSlot, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2,
      h6.1, h6.2, h7.1, h7.2]

/-- WS-ZA ZA6.3: a slot rewritten with what it holds is the context. -/
theorem SchedContext.setTailSlot_self (sc : SchedContext) (i : Nat) (hi : i < refillTailCapacity) :
    sc.setTailSlot i (sc.tailSlot i) = sc := by
  have hi' : i < 7 := hi
  match i, hi' with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl

/-- WS-ZA ZA6.3: writing two lists is writing their join. -/
theorem SchedContext.writeTail_append (sc : SchedContext) (i : Nat)
    (l₁ l₂ : List ReplenishmentEntry) :
    sc.writeTail i (l₁ ++ l₂) = (sc.writeTail i l₁).writeTail (i + l₁.length) l₂ := by
  induction l₁ generalizing sc i with
  | nil => rfl
  | cons e l ih =>
    simp only [List.cons_append, SchedContext.writeTail, List.length_cons, ih]
    rw [Nat.add_assoc, Nat.add_comm 1]

/-- WS-ZA ZA6.3: the slots rewritten with what they hold are the context. -/
theorem SchedContext.writeTail_range'_self (sc : SchedContext) (i k : Nat)
    (h : i + k ≤ refillTailCapacity) :
    sc.writeTail i ((List.range' i k).map sc.tailSlot) = sc := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [List.range'_succ, List.map_cons, SchedContext.writeTail]
    rw [SchedContext.setTailSlot_self _ _ (by omega)]
    exact ih (i + 1) (by omega)

/-- WS-ZA ZA6.3: the replenishments after the first, rewritten into the slots,
are the context, when they fit. -/
theorem SchedContext.writeTail_refillTail (sc : SchedContext) :
    sc.writeTail 0 sc.refillTail = sc := by
  unfold SchedContext.refillTail
  rw [List.range_eq_range']
  exact SchedContext.writeTail_range'_self sc 0 _ (by omega)

/-- WS-ZA ZA5.2: the replenishments written read back, when they fit the
context's storage (ZA6.3: the first entry and `refillTailCapacity` slots), as
every writer's do (`truncateReplenishments_length_le`). -/
@[simp] theorem SchedContext.withReplenishments_replenishments (sc : SchedContext)
    (rs : List ReplenishmentEntry) (h : rs.length ≤ maxReplenishments) :
    (sc.withReplenishments rs).replenishments = rs := by
  cases rs with
  | nil => rfl
  | cons e rest =>
    rcases e with ⟨⟨a⟩, t⟩
    have hl : rest.length ≤ refillTailCapacity := by
      simp only [List.length_cons] at h; unfold refillTailCapacity; omega
    simp only [SchedContext.replenishments, SchedContext.withReplenishments, List.isEmpty_cons,
      Bool.not_false, if_true, List.cons.injEq, true_and, List.tail_cons]
    have hCount : (UInt64.ofNat rest.length).toNat = rest.length := by
      unfold refillTailCapacity maxReplenishments at hl
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    unfold SchedContext.refillTail
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, hCount]; omega
    · intro k hk _
      simp only [List.getElem_map, List.getElem_range]
      have hk' : k < rest.length := by
        simp only [List.length_map, List.length_range, hCount] at hk; omega
      have := SchedContext.writeTail_tailSlot sc 0 rest (by omega) k hk'
      rw [Nat.zero_add] at this
      rw [← this]
      exact SchedContext.tailSlot_of_slots_eq ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
        ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ k

/-- WS-ZA ZA6.3: the context's replenishments never exceed its storage. -/
theorem SchedContext.replenishments_length_le (sc : SchedContext) :
    sc.replenishments.length ≤ maxReplenishments := by
  unfold SchedContext.replenishments SchedContext.refillTail
  split
  · simp only [List.length_cons, List.length_map, List.length_range]
    unfold refillTailCapacity maxReplenishments; omega
  · simp

/-- WS-ZA ZA6.3: a filter of the context's replenishments fits its storage. -/
@[simp] theorem SchedContext.length_filter_replenishments_le (sc : SchedContext)
    (p : ReplenishmentEntry → Bool) :
    (sc.replenishments.filter p).length ≤ maxReplenishments :=
  Nat.le_trans (List.length_filter_le _ _) sc.replenishments_length_le

/-- WS-ZA ZA6.3: the replenishments after the first number `refillTailCount`,
up to the slots. -/
theorem SchedContext.refillTail_length (sc : SchedContext) :
    sc.refillTail.length = min sc.refillTailCount.toNat refillTailCapacity := by
  simp [SchedContext.refillTail]

-- ============================================================================
-- Z1-G: SchedContext.wellFormed predicate
-- ============================================================================

namespace SchedContext

/-- Structural well-formedness: period > 0, budget ≤ period,
budgetRemaining ≤ budget, bounded replenishment list. -/
def wellFormed (sc : SchedContext) : Prop :=
  sc.period.isPositive ∧
  sc.budget.val ≤ sc.period.val ∧
  sc.budgetRemaining.val ≤ sc.budget.val ∧
  sc.replenishments.length ≤ maxReplenishments

-- ============================================================================
-- Z1-H: SchedContext.bandwidth accessor
-- ============================================================================

/-- Compute the bandwidth pair for admission control. -/
@[inline] def bandwidth (sc : SchedContext) : Bandwidth :=
  { budget := sc.budget.val, period := sc.period.val }

/-- Utilization in per-mille (parts per thousand). -/
@[inline] def utilizationPerMille (sc : SchedContext) : Nat :=
  sc.bandwidth.utilization

-- ============================================================================
-- Z1-M: SchedContext.default and empty constructors
-- ============================================================================

/-- Default SchedContext with zero budget, default period, no bound thread.
Used by the carve (`untypedRetypeObject`) when creating a new SchedContext object. -/
def empty (scId : SeLe4n.SchedContextId) : SchedContext :=
  { scId := scId
    budget := Budget.zero
    period := Period.default
    budgetRemaining := Budget.zero }

/-- Default instance uses sentinel ID and zero budget. -/
instance : Inhabited SchedContext where
  default := empty ⟨0⟩

end SchedContext

-- ============================================================================
-- Z1-I: SchedContextBinding enum
-- ============================================================================

/-- Models the thread ↔ SchedContext relationship.

- `unbound`: Thread uses legacy TCB scheduling fields (priority/deadline/timeSlice).
- `bound`: Thread is bound to a SchedContext for CBS scheduling.
- `donated`: Thread temporarily holds a SchedContext lent during IPC Call.
  The `originalOwner` is the client thread that donated the SchedContext. -/
inductive SchedContextBinding where
  | unbound
  | bound (scId : SeLe4n.SchedContextId)
  | donated (scId : SeLe4n.SchedContextId) (originalOwner : SeLe4n.ThreadId)
deriving Repr, DecidableEq

namespace SchedContextBinding

/-- `v0.35.4`: is this binding a donation?  The one-word form of the question
`schedContextUnbind` asks (a donated holder is not unbound in place), so the
transition and every proof about it read one predicate. -/
@[inline] def isDonated : SchedContextBinding → Bool
  | .donated _ _ => true
  | _ => false

@[simp] theorem isDonated_unbound : isDonated .unbound = false := rfl
@[simp] theorem isDonated_bound (scId : SeLe4n.SchedContextId) :
    isDonated (.bound scId) = false := rfl
@[simp] theorem isDonated_donated (scId : SeLe4n.SchedContextId) (owner : SeLe4n.ThreadId) :
    isDonated (.donated scId owner) = true := rfl

/-- Extract the SchedContextId if bound or donated, `none` if unbound. -/
@[inline] def scId? : SchedContextBinding → Option SeLe4n.SchedContextId
  | .unbound => none
  | .bound scId => some scId
  | .donated scId _ => some scId

/-- The SchedContext this binding **owns**, `none` when the thread owns none.

This is the counterpart to `scId?`, and the difference is the whole of
seL4-MCS's donation semantics: `scId?` is the reservation a thread **runs on**
(`.bound` *or* `.donated`), while `ownScId?` is the one it **owns** (`.bound`
alone).  The two govern different halves of a thread's scheduling parameters:

* **Reservation-owned** — budget and period — come from `scId?` at every
  binding.  A donee is charged to the donor's reservation; that is what a
  donation *is*.
* **Thread-owned** — priority, deadline and domain — are the thread's own
  `TCB` fields at every binding.  A donee keeps its own scheduling band and its
  own domain, and rises to the client's band only through priority
  inheritance.  In seL4 these live on the TCB (`tcb->tcbPriority`,
  `tcb->tcbDomain`) and the scheduling context carries budget and period;
  `schedContext_donate` moves the reservation and touches neither.  WS-SX SX6.4:
  the context carries no priority, deadline or domain field at all, so there
  is no mirror to keep.

Reading the donor's SchedContext for a donee's thread-owned parameters is an
authority crossing in both directions, and both were live before WS-OD
(v0.35.3): `.tcbSetPriority` / `.tcbSetMCPriority` on a passive server rewrote
the **client's** reservation, and `schedContextConfigure` on the client's
reservation rewrote the **server's** own priority and domain.  Neither syscall's
authority says anything about the other principal.

Every reader and writer of a thread-owned parameter classifies through this
function rather than matching the binding itself, so a binding constructor added
later (WS-CB's hierarchical servers) must be classified here before it compiles
— the enumeration-standing-in-for-a-derivation shape `CLAUDE.md` forbids.
`SystemState.threadBasePriority` (`Model/State.lean`) is the state-level
resolver built on it. -/
@[inline] def ownScId? : SchedContextBinding → Option SeLe4n.SchedContextId
  | .unbound => none
  | .bound scId => some scId
  | .donated _ _ => none

/-- A thread's own reservation is always one it runs on: `ownScId?` is a
*narrowing* of `scId?` rather than a second, independent resolution, so the two
can never name different contexts. -/
theorem ownScId?_eq_scId?_of_isSome (b : SchedContextBinding)
    {scId : SeLe4n.SchedContextId} (h : b.ownScId? = some scId) :
    b.scId? = some scId := by
  cases b <;> simp_all [ownScId?, scId?]

/-- A thread owns its reservation exactly on `.bound`. -/
@[simp] theorem ownScId?_bound (scId : SeLe4n.SchedContextId) :
    (SchedContextBinding.bound scId).ownScId? = some scId := rfl

/-- A donee owns no reservation: it runs on one it was lent, so its
thread-owned parameters stay its own — the seL4-MCS split. -/
@[simp] theorem ownScId?_donated
    (scId : SeLe4n.SchedContextId) (owner : SeLe4n.ThreadId) :
    (SchedContextBinding.donated scId owner).ownScId? = none := rfl

/-- An unbound thread owns no reservation. -/
@[simp] theorem ownScId?_unbound :
    SchedContextBinding.unbound.ownScId? = none := rfl

/-- The classifier's exact characterisation: owning a reservation *is* being
`.bound` to it.  Consumers that hold a fact about the binding shape and need
the classifier's form — or the reverse — go through this rather than re-casing,
so a later constructor cannot be handled at one site and forgotten at
another. -/
theorem eq_bound_of_ownScId? {b : SchedContextBinding}
    {scId : SeLe4n.SchedContextId} (h : b.ownScId? = some scId) :
    b = .bound scId := by
  cases b <;> simp_all [ownScId?]

/-- The converse reading, as an `iff`. -/
theorem ownScId?_eq_some_iff (b : SchedContextBinding)
    (scId : SeLe4n.SchedContextId) :
    b.ownScId? = some scId ↔ b = .bound scId :=
  ⟨eq_bound_of_ownScId?, fun h => by subst h; rfl⟩

/-- Check if the binding references any SchedContext. -/
@[inline] def isBound : SchedContextBinding → Bool
  | .unbound => false
  | _ => true

/-! WS-ZA ZA5.2: a binding as two scalar codes, the form the TCB stores it in
(`TCB.scBindingScCode`, `TCB.scBindingOwnerCode`): a constructor with a payload
is a heap cell, so a store of `.bound scId` allocated on every bind.  Both words
are links as seL4 stores a pointer: the context word is the context's id itself,
`0` for `unbound` (the reserved id `0` is never bound: binds take a valid id,
`ValidObjId`), and the owner word is the donation's original owner's id
(`SeLe4n.ThreadId.linkCode`), `0` for any other binding.  A binding is written
and read with no arithmetic. -/

/-- The context word of the binding's code. -/
@[inline] def scCode : SchedContextBinding → UInt64
  | .unbound => 0
  | .bound s => s.word
  | .donated s _ => s.word

/-- The owner word of the binding's code. -/
@[inline] def ownerCode : SchedContextBinding → UInt64
  | .donated _ o => o.word
  | _ => 0

/-- The binding a pair of codes stands for. -/
@[inline] def ofCodes (sc owner : UInt64) : SchedContextBinding :=
  if sc = 0 then .unbound else if owner = 0 then .bound ⟨sc⟩ else .donated ⟨sc⟩ ⟨owner⟩

/-- A binding read from codes is unbound exactly when its context word is `0`:
the question a compiled reader asks of the word, with no binding built. -/
theorem ofCodes_eq_unbound_iff (sc owner : UInt64) : ofCodes sc owner = .unbound ↔ sc = 0 := by
  unfold ofCodes
  by_cases h : sc = 0
  · simp [h]
  · by_cases h2 : owner = 0 <;> simp [h, h2]

/-- Whether the binding's codes read back as it: every binding that names no
reserved id `⟨0⟩`, which no context and no thread is (`ofCodes_codes`). -/
@[inline] def codesNamed : SchedContextBinding → Prop
  | .unbound => True
  | .bound s => s ≠ ⟨0⟩
  | .donated s o => s ≠ ⟨0⟩ ∧ o ≠ ⟨0⟩

theorem ofCodes_codes (b : SchedContextBinding) (h : b.codesNamed) :
    ofCodes b.scCode b.ownerCode = b := by
  rcases b with _ | ⟨⟨k⟩⟩ | ⟨⟨k⟩, ⟨j⟩⟩
  · rfl
  · have hk : k ≠ 0 := fun e => h (by subst e; rfl)
    simp [ofCodes, scCode, ownerCode, hk]
  · have hk : k ≠ 0 := fun e => h.1 (by subst e; rfl)
    have hj : j ≠ 0 := fun e => h.2 (by subst e; rfl)
    simp [ofCodes, scCode, ownerCode, hk, hj]

@[simp] theorem ofCodes_codes_unbound :
    ofCodes unbound.scCode unbound.ownerCode = unbound := rfl

/-- A donation read from codes: the context word names its context and the owner
word links its owner. -/
theorem ofCodes_eq_donated {sc owner : UInt64} {s : SchedContextId} {o : SeLe4n.ThreadId}
    (h : ofCodes sc owner = .donated s o) :
    SchedContextId.linkIs sc s = true ∧ SeLe4n.ThreadId.linkIs owner o = true := by
  unfold ofCodes at h
  split at h
  · cases h
  · next hS =>
    split at h
    · cases h
    · next hO => cases h; exact ⟨by simp [SchedContextId.linkIs, hS], by simp [SeLe4n.ThreadId.linkIs, hO]⟩

/-- A binding read from codes runs on the context its nonzero word names. -/
theorem scId?_ofCodes_of_ne_zero {sc : UInt64} (owner : UInt64) (h : sc ≠ 0) :
    (ofCodes sc owner).scId? = some ⟨sc⟩ := by
  unfold ofCodes; rw [if_neg h]; split <;> rfl

/-- A binding read from codes names context `s` exactly when its context word
links `s`: context word `0` reads as unbound, so no binding read from codes
names context `0`. -/
theorem scId?_ofCodes_eq_some_iff (sc owner : UInt64) (s : SchedContextId) :
    (ofCodes sc owner).scId? = some s ↔ SchedContextId.linkIs sc s = true := by
  rw [SchedContextId.linkIs_iff]
  by_cases h : sc = 0
  · subst h; simp [ofCodes, scId?]
  · rw [scId?_ofCodes_of_ne_zero owner h]
    constructor
    · intro e; cases e; exact ⟨rfl, h⟩
    · rintro ⟨e, -⟩; cases s; simp only at e; subst e; rfl

/-- No binding read from codes names context `0`. -/
theorem scId?_ofCodes_val_ne_zero {sc owner : UInt64} {s : SchedContextId}
    (h : (ofCodes sc owner).scId? = some s) : s.val ≠ 0 := by
  have := (SchedContextId.linkIs_iff sc s).mp ((scId?_ofCodes_eq_some_iff sc owner s).mp h)
  simpa [← this.1] using this.2

theorem scId?_ofCodes_word_ne_zero {sc owner : UInt64} {s : SchedContextId}
    (h : (ofCodes sc owner).scId? = some s) : s.word ≠ 0 := fun e =>
  scId?_ofCodes_val_ne_zero h ((SchedContextId.val_eq_zero_iff s).2 e)

@[simp] theorem ownerCode_bound (s : SchedContextId) : (bound s).ownerCode = 0 := rfl
@[simp] theorem ownerCode_unbound : unbound.ownerCode = 0 := rfl
@[simp] theorem scCode_unbound : unbound.scCode = 0 := rfl
@[simp] theorem scCode_bound (s : SchedContextId) : (bound s).scCode = s.word := rfl

@[simp] theorem ofCodes_zero (owner : UInt64) : ofCodes 0 owner = .unbound := rfl

@[simp] theorem scCode_ofCodes (sc owner : UInt64) : (ofCodes sc owner).scCode = sc := by
  unfold ofCodes; split
  · next h => exact h.symm
  · split <;> rfl

/-- The owner word of a binding read from codes is the stored owner word, when
the context word names a context: the one case the owner word is read in. -/
theorem ownerCode_ofCodes_of_ne_zero {sc : UInt64} (owner : UInt64) (hs : sc ≠ 0) :
    (ofCodes sc owner).ownerCode = owner := by
  unfold ofCodes; rw [if_neg hs]
  split
  · next h => exact h.symm
  · rfl

end SchedContextBinding

instance : Inhabited SchedContextBinding where
  default := .unbound

instance : BEq SchedContextBinding where
  beq
    | .unbound, .unbound => true
    | .bound a, .bound b => a == b
    | .donated a1 a2, .donated b1 b2 => a1 == b1 && a2 == b2
    | _, _ => false

-- ============================================================================
-- Z1-P: BEq instance for SchedContext
-- ============================================================================

/-- Manual BEq for SchedContext — field-wise comparison.
Non-lawful due to List comparison semantics. -/
instance : BEq SchedContext where
  beq a b :=
    a.scId == b.scId && a.budget == b.budget && a.period == b.period &&
    a.badge == b.badge && a.sporadic == b.sporadic &&
    a.budgetRemaining == b.budgetRemaining && a.periodStart == b.periodStart &&
    a.replenishments == b.replenishments && a.boundThread == b.boundThread &&
    -- WS-OD OD2.1: the reply-stack head participates in structural equality, so
    -- a push or a pop is visible to every caller that compares with `==`.
    a.scReply == b.scReply &&
    a.isActive == b.isActive &&
    -- WS-ZA ZA6.3: and the context's release-queue place, as a thread's
    -- run-queue links take part in its own.
    a.releaseNextCode == b.releaseNextCode && a.releaseCoreCode == b.releaseCoreCode &&
    a.releaseAt == b.releaseAt &&
    -- WS-ZA ZA6.5: and the consumed time, so a charge that accumulates it
    -- differently on the frozen surface is a disagreement.
    a.consumed == b.consumed &&
    -- WS-ZA ZA6.6: and the yield link, compared as its code.
    a.yieldFromCode == b.yieldFromCode &&
    -- and the notification link (seL4-MCS's `scNotification`), as its code.
    a.notificationCode == b.notificationCode

end SeLe4n.Kernel
