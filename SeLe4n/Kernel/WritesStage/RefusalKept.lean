-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.WritesStage.DispatchWrites
import SeLe4n.Kernel.WritesStage.KernelKept.Tail4

/-! # Refused steps keep the ledger

A refusal-carrying step reports the state it stopped in.  The donation pops a
reply-receive runs store objects and nothing else, so the state they end in,
refused or not, owes the physical writes the state handed in owed
(`RKeeps`).  The reply-receive's write count rests on this rather than on the
object table being well formed. -/
namespace SeLe4n.Kernel.LedgerKept
open SeLe4n.Model

/-- Two states owe the same physical writes: both ledger fields agree. -/
def LedgerSame (s st : SystemState) : Prop :=
  s.physicalWrites = st.physicalWrites ∧ s.physicalWritesDrained = st.physicalWritesDrained

/-- `LedgerSame` is transitive. -/
theorem LedgerSame.trans {a b c : SystemState} (h1 : LedgerSame a b) (h2 : LedgerSame b c) :
    LedgerSame a c := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- A refusal-carrying result ends, refused or not, in a state owing what
`st` owed. -/
structure EndsSame (r : Except (KernelError × SystemState) SystemState) (st : SystemState) : Prop where
  ok : ∀ s, r = .ok s → LedgerSame s st
  err : ∀ e s, r = .error (e, s) → LedgerSame s st

/-- A refusal-carrying step keeps the ledger: every result it ends in, accepted or refused, owes what its start owed. -/
def RKeeps (f : RefusalCarryingStep) : Prop := ∀ st, EndsSame (f st) st

/-- An accepted result that keeps the ledger ends the same. -/
theorem EndsSame.okOf {s st : SystemState} (h : LedgerSame s st) : EndsSame (.ok s) st :=
  ⟨fun _ e => (by cases e; exact h), fun _ _ e => (by cases e)⟩
/-- A refused result whose state keeps the ledger ends the same. -/
theorem EndsSame.errOf {e : KernelError} {s st : SystemState} (h : LedgerSame s st) :
    EndsSame (.error (e, s)) st :=
  ⟨fun _ e => (by cases e), fun _ _ e' => (by cases e'; exact h)⟩

/-- A ledger-keeping step run from a state that owes what `st` owes ends the same as `st`. -/
theorem EndsSame.of {f : RefusalCarryingStep} (hf : RKeeps f) {x st : SystemState}
    (hx : LedgerSame x st) : EndsSame (f x) st :=
  ⟨fun s h => ((hf x).ok s h).trans hx, fun e s h => ((hf x).err e s h).trans hx⟩

/-- A ledger-keeping step bound after a result that ends the same ends the same. -/
theorem EndsSame.bind {f : RefusalCarryingStep} (hf : RKeeps f) {x st : SystemState}
    (hx : LedgerSame x st) {k : SystemState → Except (KernelError × SystemState) SystemState}
    (hk : ∀ s, LedgerSame s st → EndsSame (k s) st) :
    EndsSame (match f x with | .error es => .error es | .ok s => k s) st := by
  have h := hf x
  cases hr : f x with
  | error es =>
    obtain ⟨e, s⟩ := es
    exact EndsSame.errOf ((h.err e s hr).trans hx)
  | ok s => exact hk s ((h.ok s hr).trans hx)

 @[simp] theorem markKeyChangeOf_physicalWrites (t? : Option TCB) (b : Bool) (s : SystemState)
    (tid : SeLe4n.ThreadId) : (markKeyChangeOf t? b s tid).physicalWrites = s.physicalWrites := by
  unfold markKeyChangeOf; split <;> ledger_close
/-- Marking a key change keeps the drained flag. -/
@[simp] theorem markKeyChangeOf_physicalWritesDrained (t? : Option TCB) (b : Bool) (s : SystemState)
    (tid : SeLe4n.ThreadId) :
    (markKeyChangeOf t? b s tid).physicalWritesDrained = s.physicalWritesDrained := by
  unfold markKeyChangeOf; split <;> ledger_close

/-- Marking a key change by its parts keeps the ledger. -/
@[simp] theorem markKeyChangeParts_physicalWrites (st : SystemState) (tid p d) :
    (markKeyChangeParts st tid p d).physicalWrites = st.physicalWrites := by
  unfold markKeyChangeParts; ledger_pure
/-- Marking a key change by its parts keeps the drained flag. -/
@[simp] theorem markKeyChangeParts_physicalWritesDrained (st : SystemState) (tid p d) :
    (markKeyChangeParts st tid p d).physicalWritesDrained = st.physicalWritesDrained := by
  unfold markKeyChangeParts; ledger_pure

set_option maxHeartbeats 1000000 in
/-- Keeping a donated scheduling context in place keeps the ledger. -/
@[simp] theorem keepDonatedSchedContextInPlace_physicalWrites (st : SystemState) (h s) :
    (keepDonatedSchedContextInPlace st h s).physicalWrites = st.physicalWrites := by
  unfold keepDonatedSchedContextInPlace; ledger_pure
set_option maxHeartbeats 1000000 in
/-- Keeping a donated scheduling context in place keeps the drained flag. -/
@[simp] theorem keepDonatedSchedContextInPlace_physicalWritesDrained (st : SystemState) (h s) :
    (keepDonatedSchedContextInPlace st h s).physicalWritesDrained = st.physicalWritesDrained := by
  unfold keepDonatedSchedContextInPlace; ledger_pure
set_option maxHeartbeats 1000000 in
/-- Returning an unheld scheduling context in place keeps the ledger. -/
@[simp] theorem returnUnheldSchedContextInPlace_physicalWrites (st : SystemState) (h s) :
    (returnUnheldSchedContextInPlace st h s).physicalWrites = st.physicalWrites := by
  unfold returnUnheldSchedContextInPlace; ledger_pure
set_option maxHeartbeats 1000000 in
/-- Returning an unheld scheduling context in place keeps the drained flag. -/
@[simp] theorem returnUnheldSchedContextInPlace_physicalWritesDrained (st : SystemState) (h s) :
    (returnUnheldSchedContextInPlace st h s).physicalWritesDrained = st.physicalWritesDrained := by
  unfold returnUnheldSchedContextInPlace; ledger_pure

macro "ledger_same" : tactic => `(tactic| (constructor <;> ledger_close))

/-- Close an `EndsSame` goal: split the step's branches, finishing each
`.ok`/`.error` leaf by the field lemmas, and each sub-step by its lemma. -/
syntax "rk_close" : tactic
syntax "rk_sub" : tactic
macro_rules | `(tactic| rk_sub) => `(tactic| fail "no sub-step")
macro_rules | `(tactic| rk_close) => `(tactic| (repeat' (first
  | (apply EndsSame.okOf; first | assumption | (refine LedgerSame.trans ?_ ‹_›; ledger_same) | ledger_same)
  | (apply EndsSame.errOf; first | assumption | (refine LedgerSame.trans ?_ ‹_›; ledger_same) | ledger_same)
  | rk_sub
  | (intro _ _)
  | dsimp only
  | split)))

/-- `storeDonationHeadClearR` keeps the ledger, refused or not. -/
theorem storeDonationHeadClearR_keeps (h? : Option SeLe4n.ReplyId) :
    RKeeps (storeDonationHeadClearR h?) := by
  intro st; cases h? <;> unfold storeDonationHeadClearR <;> rk_close
/-- `storeReplyReHeadR` keeps the ledger, refused or not. -/
theorem storeReplyReHeadR_keeps (scId) (h? : Option SeLe4n.ReplyId) :
    RKeeps (storeReplyReHeadR scId h?) := by
  intro st; cases h? <;> unfold storeReplyReHeadR <;> rk_close
macro_rules | `(tactic| rk_sub) => `(tactic| first
  | refine EndsSame.bind (storeDonationHeadClearR_keeps _) ?_ ?_
  | refine EndsSame.bind (storeReplyReHeadR_keeps _ _) ?_ ?_)

/-- `storeDonationHeadPopR` keeps the ledger, refused or not. -/
theorem storeDonationHeadPopR_keeps (scId) (h? : Option StackFrame) :
    RKeeps (storeDonationHeadPopR scId h?) := by
  intro st; cases h? with
  | none => exact EndsSame.okOf ⟨rfl, rfl⟩
  | some p =>
    obtain ⟨rid, r⟩ := p
    unfold storeDonationHeadPopR
    refine EndsSame.bind (storeDonationHeadClearR_keeps _) ⟨rfl, rfl⟩ fun s hs => ?_
    have := storeReplyReHeadR_keeps scId r.prev s
    exact ⟨fun s' h => (this.ok s' h).trans hs, fun e s' h => (this.err e s' h).trans hs⟩
macro_rules | `(tactic| rk_sub) => `(tactic| first
  | refine EndsSame.bind (storeDonationHeadPopR_keeps _ _) (by ledger_same) ?_
  | refine EndsSame.of (storeDonationHeadPopR_keeps _ _) (by ledger_same))

set_option maxHeartbeats 800000 in
/-- `returnDonatedSchedContextR` keeps the ledger, refused or not. -/
theorem returnDonatedSchedContextR_keeps (a b c d) : RKeeps (returnDonatedSchedContextR a b c d) := by
  intro st; unfold returnDonatedSchedContextR
  rk_close

macro_rules | `(tactic| rk_sub) => `(tactic| first
  | exact returnDonatedSchedContextR_keeps _ _ _ _ _
  | refine EndsSame.bind (returnDonatedSchedContextR_keeps _ _ _ _) (by ledger_same) ?_)

/-- `returnDonatedSchedContextResolvedR` keeps the ledger, refused or not. -/
theorem returnDonatedSchedContextResolvedR_keeps (a b c) :
    RKeeps (returnDonatedSchedContextResolvedR a b c) := by
  intro st; unfold returnDonatedSchedContextResolvedR; rk_close

set_option maxHeartbeats 800000 in
/-- `keepDonatedSchedContextR` keeps the ledger, refused or not. -/
theorem keepDonatedSchedContextR_keeps (a b c) : RKeeps (keepDonatedSchedContextR a b c) := by
  intro st; unfold keepDonatedSchedContextR; rk_close
macro_rules | `(tactic| rk_sub) => `(tactic| first
  | exact keepDonatedSchedContextR_keeps _ _ _ _
  | refine EndsSame.bind (keepDonatedSchedContextR_keeps _ _ _) (by ledger_same) ?_)

/-- `keepDonatedSchedContextResolvedR` keeps the ledger, refused or not. -/
theorem keepDonatedSchedContextResolvedR_keeps (a b) :
    RKeeps (keepDonatedSchedContextResolvedR a b) := by
  intro st; unfold keepDonatedSchedContextResolvedR; rk_close

set_option maxHeartbeats 800000 in
/-- `returnUnheldSchedContextR` keeps the ledger, refused or not. -/
theorem returnUnheldSchedContextR_keeps (a b c) : RKeeps (returnUnheldSchedContextR a b c) := by
  intro st; unfold returnUnheldSchedContextR; rk_close

/-- `severUnheldSchedContextR` keeps the ledger, refused or not. -/
theorem severUnheldSchedContextR_keeps (a) : RKeeps (severUnheldSchedContextR a) := by
  intro st; unfold severUnheldSchedContextR; rk_close
macro_rules | `(tactic| rk_sub) => `(tactic| first
  | exact severUnheldSchedContextR_keeps _ _
  | refine EndsSame.bind (returnUnheldSchedContextR_keeps _ _ _) (by ledger_same) ?_)

/-- `popUnheldReplyHeadR` keeps the ledger, refused or not. -/
theorem popUnheldReplyHeadR_keeps (a b c) : RKeeps (popUnheldReplyHeadR a b c) := by
  intro st; unfold popUnheldReplyHeadR; rk_close
macro_rules | `(tactic| rk_sub) => `(tactic| first
  | refine EndsSame.bind (popUnheldReplyHeadR_keeps _ _ _) (by ledger_same) ?_
  | refine EndsSame.bind (returnDonatedSchedContextResolvedR_keeps _ _ _) (by ledger_same) ?_
  | refine EndsSame.bind (keepDonatedSchedContextResolvedR_keeps _ _) (by ledger_same) ?_)


/-- The reply-receive's donation pop ends, refused or not, owing what it was
handed. -/
theorem replyRecvPopDonationR_ledgerSame (rid : SeLe4n.ReplyId) (c : SeLe4n.ThreadId)
    (st : SystemState) :
    (∀ a s, replyRecvPopDonationR rid c st = .ok (a, s) → LedgerSame s st) ∧
    (∀ e s, replyRecvPopDonationR rid c st = .error (e, s) → LedgerSame s st) := by
  unfold replyRecvPopDonationR
  constructor
  · intro a s h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; rename_i hR; exact (by ledger_same : LedgerSame _ _).trans
          ((returnDonatedSchedContextResolvedR_keeps _ _ _ _).ok _ hR))
      | (cases h; rename_i hR; exact (keepDonatedSchedContextResolvedR_keeps _ _ _).ok _ hR)
      | (cases h; rename_i hR; exact (popUnheldReplyHeadR_keeps _ _ _ _).ok _ hR)
  · intro e s h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact ⟨rfl, rfl⟩)
      | (cases h; rename_i hR; exact (returnDonatedSchedContextResolvedR_keeps _ _ _ _).err _ _ hR)
      | (cases h; rename_i hR; exact (keepDonatedSchedContextResolvedR_keeps _ _ _).err _ _ hR)
      | (cases h; rename_i hR; exact (popUnheldReplyHeadR_keeps _ _ _ _).err _ _ hR)

end SeLe4n.Kernel.LedgerKept
