-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.TaintPropagation

/-!
# The declassifications' taint steps, fused

WS-ZA ZA5.12.  `applySyscallTaintAfter` is the specification's taint step: it
builds the syscall's plan, the origination tags of the events the commit
recorded (`originationTags`, over `recordedSince`) and the seeded source taint,
all as lists and maps.  This module gives the three syscalls that record or
read the trail — `.declassify`, `.declassifySignal` and the audit pair — the
step the compiled dispatcher runs instead: it walks the audit ring's new
window in place (`originateWindow`), seeds a flow source by folding the window's
tags into the source's words carried as scalars (`seedWordsFrom`), and joins
words at their slots (`joinTaintAt`), building no list and no `TaintWords`.

Each step is proven equal to `applySyscallTaintAfter` of the syscall's plan,
given source words that decode to the pre-state's taint at the plan's flow
sources (`declassifyTaintStep_eq`, `declassifySignalTaintStep_eq`,
`auditTaintStep_eq`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-! ## Where a signal's taint goes -/

/-- WS-ZA ZA2.4: **where a signal's taint goes**, read from the pre-state before
the arm: no object operand, or the object's `signalDelivery`.  Its constructors
without a thread are boxed scalars, so the common case builds nothing. -/
inductive SignalTaintCase where
  | noObject
  | stored
  | toWaiter (w : SeLe4n.ThreadId)
  | toBound (t : SeLe4n.ThreadId)

/-- WS-ZA ZA4.7: a taint case handed to `k` as a tag and a thread word, so the
entry carries it across the signal as scalars: `0` no object, `1` stored, `2` to
the waiter, `3` to the bound TCB; the word is `0` where no thread is named. -/
@[inline] def SignalTaintCase.withCode {α : Type} (tc : SignalTaintCase)
    (k : UInt8 → UInt32 → α) : α :=
  match tc with
  | .noObject => k 0 0
  | .stored => k 1 0
  | .toWaiter w => k 2 w.word
  | .toBound t => k 3 t.word

/-- The taint case a tag and a thread word stand for
(`SignalTaintCase.withCode_ofCode`). -/
@[inline] def SignalTaintCase.ofCode (tag : UInt8) (thread : UInt32) : SignalTaintCase :=
  if tag = 0 then .noObject
  else if tag = 1 then .stored
  else if tag = 2 then .toWaiter ⟨thread⟩
  else .toBound ⟨thread⟩

theorem SignalTaintCase.withCode_ofCode {α : Type} (tc : SignalTaintCase)
    (f : SignalTaintCase → α) :
    tc.withCode (fun tag thread => f (SignalTaintCase.ofCode tag thread)) = f tc := by
  cases tc <;> rfl

/-- WS-ZA ZA2.4: the signal's taint case, from the capability it resolved. -/
@[inline] def signalTaintCaseOfCap (st : SystemState) (cap : Capability) : SignalTaintCase :=
  match cap.target with
  | .object nid =>
      match signalDelivery st nid with
      | .stored => .stored
      | .toWaiter w => .toWaiter w
      | .toBound t => .toBound t
  | _ => .noObject

/-- WS-ZA ZA2.4: the signal's taint case, from its resolved operand. -/
@[inline] def signalTaintCaseOf (st : SystemState) (operand : Option Capability) : SignalTaintCase :=
  match operand with
  | some cap => signalTaintCaseOfCap st cap
  | none => .noObject

/-- WS-ZA ZA2.4: the object a capability names — the notification a signal or
a wait moves taint at, the target a declassification downgrades — `⟨0⟩` when it
names none, where every step reading it reads nothing there
(`signalTaintCaseOfCap` is `.noObject`, `declassifyBypassB` is `false`). -/
@[inline] def capObjectId (cap : Capability) : SeLe4n.ObjId :=
  match cap.target with
  | .object nid => nid
  | _ => ⟨0⟩

/-- WS-ZA ZA2.4: the object a resolved operand names (`capObjectId`). -/
@[inline] def operandObjectId (operand : Option Capability) : SeLe4n.ObjId :=
  match operand with
  | some cap => capObjectId cap
  | none => ⟨0⟩

/-! ## The ring's new window -/

/-- The `n` events of the ring from position `i`, in order — the window a commit
recorded, as the specification reads it (`AuditRing.entriesFrom`). -/
noncomputable def AuditRing.window (r : AuditRing) (i n : Nat) : List DeclassificationEvent :=
  (List.range n).map fun j => r.entry (i + j)

@[simp] theorem AuditRing.window_zero (r : AuditRing) (i : Nat) : r.window i 0 = [] := rfl

theorem AuditRing.window_succ (r : AuditRing) (i n : Nat) :
    r.window i (n + 1) = r.entry i :: r.window (i + 1) n := by
  unfold AuditRing.window
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply]
  congr 1
  omega

/-- A nonzero count is one more than its predecessor word. -/
theorem wordCount_pred {n : UInt64} (h : ¬ n = 0) : (n - 1).toNat + 1 = n.toNat := by
  have h0 : n.toNat ≠ 0 := fun h' => h (UInt64.toNat_inj.mp h')
  have h1 : (1 : UInt64) ≤ n := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]; omega
  rw [UInt64.toNat_sub_of_le _ _ h1, UInt64.toNat_one]
  omega

/-- The next position of a window that ends inside the word's range. -/
theorem wordPosition_succ {i n : UInt64} (h : ¬ n = 0) (hB : i.toNat + n.toNat < 2 ^ 64) :
    (i + 1).toNat = i.toNat + 1 := by
  have := wordCount_pred h
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]

/-- The rest of such a window ends inside the range as well. -/
theorem wordWindow_rest {i n : UInt64} (h : ¬ n = 0) (hB : i.toNat + n.toNat < 2 ^ 64) :
    (i + 1).toNat + (n - 1).toNat < 2 ^ 64 := by
  have := wordCount_pred h
  rw [wordPosition_succ h hB]
  omega

/-- A nonempty window by words: the entry read at the position's word, then the
window from the next. -/
theorem AuditRing.window_words (r : AuditRing) {i n : UInt64} (h : ¬ n = 0)
    (hB : i.toNat + n.toNat < 2 ^ 64) :
    r.window i.toNat n.toNat = r.entryAt i :: r.window (i + 1).toNat (n - 1).toNat := by
  rw [← wordCount_pred h, window_succ, entryAt_eq, wordPosition_succ h hB]

/-- The empty window by words. -/
theorem AuditRing.window_words_zero (r : AuditRing) {i n : UInt64} (h : n = 0) :
    r.window i.toNat n.toNat = [] := by
  subst h; rfl

/-- How many events the ring's window holds past `preLength`, when the trail
was not drained since `preEpoch`; none otherwise. -/
@[inline] def recordedCount (preEpoch preLength : UInt64) (post : SystemState) : UInt64 :=
  if preEpoch = post.declassificationAudit.epochWord ∧
      preLength ≤ post.declassificationAudit.lengthWord then
    post.declassificationAudit.lengthWord - preLength
  else 0

/-- The recorded window ends at the ring's length, or is empty. -/
theorem recordedCount_bound (preEpoch preLength : UInt64) (post : SystemState) :
    preLength.toNat + (recordedCount preEpoch preLength post).toNat < 2 ^ 64 := by
  unfold recordedCount
  split
  · next h =>
    rw [UInt64.toNat_sub_of_le _ _ h.2]
    have := UInt64.le_iff_toNat_le.mp h.2
    have := post.declassificationAudit.lengthWord.toNat_lt
    omega
  · exact preLength.toNat_lt

/-- The events a commit recorded are the ring's window past the pre-state's
length (`recordedSince`, as compiled through `recordedSince_eq_ring`). -/
theorem recordedSince_eq_window (preEpoch preLength : UInt64) (post : SystemState) :
    recordedSince preEpoch.toNat preLength.toNat post =
      post.declassificationAudit.window preLength.toNat
        (recordedCount preEpoch preLength post).toNat := by
  rw [recordedSince_eq_ring]
  unfold recordedSinceOfRing recordedCount AuditRing.epoch
  simp only [UInt64.toNat_inj]
  by_cases hE : preEpoch = post.declassificationAudit.epochWord
  · rw [ite_eq_left hE]
    by_cases hL : preLength ≤ post.declassificationAudit.lengthWord
    · rw [ite_eq_left ⟨hE, hL⟩, UInt64.toNat_sub_of_le _ _ hL]
      rfl
    · rw [ite_eq_right (fun h => hL h.2)]
      have hN : post.declassificationAudit.length - preLength.toNat = 0 := by
        have := mt UInt64.le_iff_toNat_le.mpr hL
        show post.declassificationAudit.lengthWord.toNat - _ = 0
        omega
      show (List.range (post.declassificationAudit.length - preLength.toNat)).map _ = _
      rw [hN]
      rfl
  · rw [ite_eq_right hE, ite_eq_right (fun h => hE h.1)]
    rfl

/-! ## The origination pass -/

/-- An event's own tag set, written from its stamp's word. -/
theorem singletonOfWord_stamp (e : DeclassificationEvent) :
    TaintWords.singletonOfWord e.stamp = TaintWords.singletonWords e.timestamp :=
  TaintWords.singletonOfWord_eq e.stamp

/-- **The final origination pass over the window**, walked in place: each of
the `n` events from position `i` tags its target, then its subject, with its
timestamp — unless its target is the one key the downgrade released nothing at
(`nrB`, `nrId`: the plan's `noRelease`), and skipping a key the commit cleared or
bypassed (`exB`, `exId`).  The singletons reach the join as scalars
(`TaintWords.singletonOfWord`). -/
def originateWindow (r : AuditRing) (nrB : Bool) (nrId : SeLe4n.ObjId) (exB : Bool)
    (exId : SeLe4n.ObjId) (i n : UInt64) (s : SystemState) : SystemState :=
  if h : n = 0 then s
  else
    let e := r.entryAt i
    let s :=
      if nrB && e.targetObject == nrId then s
      else
        let s :=
          if exB && e.targetObject == exId then s
          else joinTaintAt s e.targetObject (TaintWords.singletonOfWord e.stamp)
        if exB && e.sourceSubject == exId then s
        else joinTaintAt s e.sourceSubject (TaintWords.singletonOfWord e.stamp)
    originateWindow r nrB nrId exB exId (i + 1) (n - 1) s
  termination_by n.toNat
  decreasing_by
    have := wordCount_pred h
    omega

/-- The specification's final pass: the origination tags of `events`, those
naming an excluded key dropped, each joined at its key. -/
noncomputable def originationPass (noRelease excluded : List SeLe4n.ObjId)
    (events : List DeclassificationEvent) (s : SystemState) : SystemState :=
  ((originationTags noRelease events).filter (fun p => !excluded.contains p.1)).foldl
    (fun s p => joinTaintAt s p.1 (TaintWords.singletonWords p.2)) s

theorem originationPass_cons (noRelease excluded : List SeLe4n.ObjId)
    (e : DeclassificationEvent) (events : List DeclassificationEvent) (s : SystemState) :
    originationPass noRelease excluded (e :: events) s =
      originationPass noRelease excluded events
        (if noRelease.contains e.targetObject then s
         else
          let s :=
            if excluded.contains e.targetObject then s
            else joinTaintAt s e.targetObject (TaintWords.singletonWords e.timestamp)
          if excluded.contains e.sourceSubject then s
          else joinTaintAt s e.sourceSubject (TaintWords.singletonWords e.timestamp)) := by
  unfold originationPass originationTags
  rw [List.flatMap_cons, List.filter_append, List.foldl_append]
  congr 1
  by_cases hR : noRelease.contains e.targetObject = true
  · simp only [hR, ↓reduceIte, List.filter_nil, List.foldl_nil]
  · simp only [hR, Bool.false_eq_true, ↓reduceIte]
    simp only [List.filter]
    cases excluded.contains e.targetObject <;> cases excluded.contains e.sourceSubject <;>
      simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        List.foldl_cons, List.foldl_nil]

/-- **The walk is the specification's pass**, given the scalars that stand for
the plan's `noRelease` (`hNr`) and its cleared-or-bypassed keys (`hEx`). -/
theorem originateWindow_eq (r : AuditRing) (nrB : Bool) (nrId : SeLe4n.ObjId) (exB : Bool)
    (exId : SeLe4n.ObjId) (noRelease excluded : List SeLe4n.ObjId)
    (hNr : ∀ x, noRelease.contains x = (nrB && x == nrId))
    (hEx : ∀ x, excluded.contains x = (exB && x == exId)) :
    ∀ (i n : UInt64) (s : SystemState), i.toNat + n.toNat < 2 ^ 64 →
      originateWindow r nrB nrId exB exId i n s =
        originationPass noRelease excluded (r.window i.toNat n.toNat) s
  | i, n, s, hB => by
      unfold originateWindow
      by_cases h : n = 0
      · rw [dite_eq_left h, AuditRing.window_words_zero r h]
        rfl
      · rw [dite_eq_right h, AuditRing.window_words r h hB, originationPass_cons]
        simp only [hNr, hEx, singletonOfWord_stamp]
        exact originateWindow_eq r nrB nrId exB exId noRelease excluded hNr hEx (i + 1) (n - 1) _
          (wordWindow_rest h hB)
  termination_by _ n _ _ => n.toNat
  decreasing_by
    have := wordCount_pred h
    omega

/-! ## `.declassify`: origination alone -/

/-- Whether a `.declassify`'s operand names a target holding no tracked content
(`declassifyBypassedTarget`): the one key its downgrade releases nothing at. -/
@[inline] def declassifyBypassB (st : SystemState) (operand : Option Capability) : Bool :=
  match operand with
  | some cap =>
      match cap.target with
      | .object targetId => !declassifyTargetHoldsContent st targetId
      | _ => false
  | none => false

/-- **WS-SX SX6.7: a declassified signal's plan fields read its notification,
extra capability 0** (`declassifyPlanOperand?`): the planners branch on the
invoked capability first, and a declassification's plan operand is none exactly
when that is. -/
theorem declassifySignal_planFields_eq (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (h : decoded.operation = .declassifySignal) :
    contentFlowEdges st tid decoded =
        (match declassifyPlanOperand? st tid decoded.capAddr decoded.msgInfo.extraCaps with
         | some c => match c.target with
           | .object nid => signalTaintEdges st tid nid
           | _ => []
         | none => []) ∧
      contentFlowClears st tid decoded =
        (match declassifyPlanOperand? st tid decoded.capAddr decoded.msgInfo.extraCaps with
         | some c => match c.target with
           | .object nid => signalClearedNotification st nid
           | _ => []
         | none => []) ∧
      contentFlowBypassed st tid decoded =
        (match declassifyPlanOperand? st tid decoded.capAddr decoded.msgInfo.extraCaps with
         | some c => match c.target with
           | .object nid => signalBypassedNotification st nid
           | _ => []
         | none => []) := by
  unfold contentFlowEdges contentFlowClears contentFlowBypassed
  rw [h]
  cases hO : syscallOperandCap? st tid decoded.capAddr with
  | none => simp only [declassifyPlanOperand?, hO, and_self, replyRecvOperandFreeEdges, h, reduceCtorEq, ↓reduceIte]
  | some _ => exact ⟨rfl, rfl, rfl⟩

/-- The two scalars stand for the plan's `noRelease`. -/
theorem declassifyBypassedTargets_contains (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (h : decoded.operation = .declassify) (x : SeLe4n.ObjId) :
    (declassifyBypassedTargets st tid decoded).contains x =
      (declassifyBypassB st (declassifyPlanOperand? st tid decoded.capAddr decoded.msgInfo.extraCaps) &&
        x == operandObjectId (declassifyPlanOperand? st tid decoded.capAddr decoded.msgInfo.extraCaps)) := by
  unfold declassifyBypassedTargets
  rw [h]
  rcases declassifyPlanOperand? st tid decoded.capAddr decoded.msgInfo.extraCaps with _ | cap
  · rfl
  · cases hTgt : cap.target with
    | object targetId =>
      simp only [declassifyBypassedTarget, declassifyBypassB, operandObjectId, capObjectId, hTgt]
      by_cases hC : declassifyTargetHoldsContent st targetId = true
      · simp [hC]
      · simp only [hC, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
        simp only [List.contains_cons, List.contains_nil, Bool.or_false]
    | _ => simp only [declassifyBypassB, hTgt]; rfl

/-- **The `.declassify`'s taint step, fused**: no flow and no clear, so the
step is the window's origination, skipping the target the downgrade released
nothing at (`declassifyTaintStep_eq`). -/
@[inline] def declassifyTaintStep (nrB : Bool) (nrId : SeLe4n.ObjId) (preEpoch : UInt64)
    (preLength : UInt64) (post : SystemState) : SystemState :=
  originateWindow post.declassificationAudit nrB nrId false ⟨0⟩ preLength
    (recordedCount preEpoch preLength post) post

theorem declassifyTaintStep_eq (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (h : decoded.operation = .declassify)
    (preEpoch preLength : UInt64) (preTaint : TaintMap) (post : SystemState) :
    applySyscallTaintAfter (syscallTaintPlan st tid decoded) preEpoch.toNat preLength.toNat
        preTaint
        post =
      declassifyTaintStep (declassifyBypassB st (declassifyPlanOperand? st tid decoded.capAddr decoded.msgInfo.extraCaps))
        (operandObjectId (declassifyPlanOperand? st tid decoded.capAddr decoded.msgInfo.extraCaps)) preEpoch preLength post := by
  unfold declassifyTaintStep
  rw [originateWindow_eq _ _ _ _ _ (declassifyBypassedTargets st tid decoded) []
    (declassifyBypassedTargets_contains st tid decoded h) (fun _ => rfl)
      _ _ _ (recordedCount_bound preEpoch preLength post),
    ← recordedSince_eq_window]
  simp only [applySyscallTaintAfter, syscallTaintPlan, contentFlowClass, h,
    operationRecordsDeclassification, ↓reduceIte, applyTaintStep, List.foldl_nil, List.append_nil]
  rfl

/-! ## The audit pair: no step -/

/-- **The audit calls' taint step is the identity**: they move no content and
record no downgrade (a drain advances the epoch, which originates nothing). -/
theorem auditTaintStep_eq (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult)
    (h : decoded.operation = .auditRead ∨ decoded.operation = .auditDrain)
    (preEpoch preLength : Nat) (preTaint : TaintMap) (post : SystemState) :
    applySyscallTaintAfter (syscallTaintPlan st tid decoded) preEpoch preLength preTaint post =
      post := by
  rcases h with h | h <;>
    simp only [applySyscallTaintAfter, syscallTaintPlan, contentFlowClass, h,
      operationRecordsDeclassification, Bool.false_eq_true, ↓reduceIte, applyTaintStep,
      List.foldl_nil, List.filter_nil]

/-! ## The seed of a flow source -/

/-- **A flow source's seed, over words**: the source's words `w` joined with
the timestamp of each recorded event naming the source as its target, then as
its subject — the specification's seed (`applyOrigination` of the origination
tags) at that key, read through words (`decode_seedWords`).

A specification: the taint step folds the ring through `seedWordsFrom`, so no
code is generated for it. -/
noncomputable def seedWords (k : SeLe4n.ObjId) (w : TaintWords) : List DeclassificationEvent → TaintWords
  | [] => w
  | e :: events =>
    let w := if e.targetObject == k then TaintWords.join w (TaintWords.singletonWords e.timestamp)
      else w
    let w := if e.sourceSubject == k then TaintWords.join w (TaintWords.singletonWords e.timestamp)
      else w
    seedWords k w events

/-- WS-ZA ZA5.12 (**the decode lemma of the seed**): words decoding to a map's
taint at a source seed to the specification's seeded taint there. -/
theorem decode_seedWords (k : SeLe4n.ObjId) :
    ∀ (events : List DeclassificationEvent) (w : TaintWords) (P : TaintMap),
      w.decode = P k →
        (seedWords k w events).decode = applyOrigination (originationTags [] events) P k
  | [], _, _, h => h
  | e :: events, w, P, h => by
      have hO : originationTags [] (e :: events) =
          (e.targetObject, e.timestamp) :: (e.sourceSubject, e.timestamp) ::
            originationTags [] events := by
        simp [originationTags]
      rw [hO]
      unfold applyOrigination
      rw [List.foldl_cons, List.foldl_cons]
      apply decode_seedWords k events
      have hJ : ∀ (v : TaintWords) (Q : TaintMap) (o : SeLe4n.ObjId) (t : Nat), v.decode = Q k →
          (if o == k then TaintWords.join v (TaintWords.singletonWords t) else v).decode =
            (Q.joinAt o (DeclassificationTaint.singleton t)) k := by
        intro v Q o t hv
        by_cases ho : o = k
        · subst ho
          simp only [beq_self_eq_true, ↓reduceIte, TaintWords.decode_join, hv,
            TaintMap.joinAt_self, TaintWords.singletonWords_eq, DeclassificationTaint.decode_toWords]
        · have hb : (o == k) = false := by simpa using ho
          rw [hb, TaintMap.joinAt_ne _ (Ne.symm ho)]
          simpa using hv
      exact hJ _ _ _ _ (hJ _ _ _ _ h)

/-- **The seed, compiled**: the fold over the ring's window from position `i`,
the words carried as ten scalars and handed to `cont` (`seedWordsFrom_eq`), so
the seed builds no `TaintWords` and no list. -/
@[specialize] def seedWordsFrom {α : Sort _} (r : AuditRing) (k : SeLe4n.ObjId)
    (cont : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
      UInt64 → Bool → α)
    (i n a0 a1 a2 a3 a4 a5 a6 a7 ac : UInt64) (as : Bool) : α :=
  if h : n = 0 then cont a0 a1 a2 a3 a4 a5 a6 a7 ac as
  else
    let e := r.entryAt i
    let w : TaintWords := ⟨a0, a1, a2, a3, a4, a5, a6, a7, ac, as⟩
    let w := TaintWords.selectWords (e.targetObject == k)
      (TaintWords.join w (TaintWords.singletonOfWord e.stamp)) w
    let w := TaintWords.selectWords (e.sourceSubject == k)
      (TaintWords.join w (TaintWords.singletonOfWord e.stamp)) w
    seedWordsFrom r k cont (i + 1) (n - 1) w.tag0 w.tag1 w.tag2 w.tag3 w.tag4 w.tag5 w.tag6
      w.tag7 w.count w.saturated
  termination_by n.toNat
  decreasing_by
    have := wordCount_pred h
    omega

theorem seedWordsFrom_eq {α : Sort _} (r : AuditRing) (k : SeLe4n.ObjId)
    (cont : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
      UInt64 → Bool → α) :
    ∀ (i n : UInt64) (w : TaintWords), i.toNat + n.toNat < 2 ^ 64 →
      seedWordsFrom r k cont i n w.tag0 w.tag1 w.tag2 w.tag3 w.tag4 w.tag5 w.tag6 w.tag7
          w.count w.saturated =
        let v := seedWords k w (r.window i.toNat n.toNat)
        cont v.tag0 v.tag1 v.tag2 v.tag3 v.tag4 v.tag5 v.tag6 v.tag7 v.count v.saturated
  | i, n, w, hB => by
      unfold seedWordsFrom
      by_cases h : n = 0
      · rw [dite_eq_left h, AuditRing.window_words_zero r h]
        rfl
      · rw [dite_eq_right h, AuditRing.window_words r h hB]
        simp only [TaintWords.selectWords_eq, singletonOfWord_stamp, TaintWords.mk_fields]
        exact seedWordsFrom_eq r k cont (i + 1) (n - 1) _ (wordWindow_rest h hB)
  termination_by _ n _ _ => n.toNat
  decreasing_by
    have := wordCount_pred h
    omega

/-! ## `.declassifySignal`: a signal's flows, seeded, then origination -/

/-- **The declassified signal's taint step, fused.**  A signal's flows and clear
(`signalTaintCaseOfCap`), each source seeded with the window's tags at it
(`seedWordsFrom`, from the caller's words `wT` and the notification's words `wN`
captured before the arm), then the window's origination, skipping the
notification the delivery cleared or bypassed (`declassifySignalTaintStep_eq`).
Its plan releases at every target (`declassifyBypassedTargets` is empty), so no
event is dropped as a whole. -/
@[inline] def declassifySignalTaintStep (tc : SignalTaintCase) (nid : SeLe4n.ObjId)
    (tid : SeLe4n.ThreadId) (wT wN : TaintWords) (preEpoch : UInt64)
    (preLength : UInt64) (post : SystemState) : SystemState :=
  let r := post.declassificationAudit
  let n := recordedCount preEpoch preLength post
  seedWordsFrom r tid.toObjId (fun t0 t1 t2 t3 t4 t5 t6 t7 tn ts =>
    seedWordsFrom r nid (fun m0 m1 m2 m3 m4 m5 m6 m7 mn ms =>
      let sT : TaintWords := ⟨t0, t1, t2, t3, t4, t5, t6, t7, tn, ts⟩
      let sN : TaintWords := ⟨m0, m1, m2, m3, m4, m5, m6, m7, mn, ms⟩
      match tc with
      | .noObject => originateWindow r false ⟨0⟩ false ⟨0⟩ preLength n post
      | .stored => originateWindow r false ⟨0⟩ false ⟨0⟩ preLength n (joinTaintAt post nid sT)
      | .toWaiter w =>
          originateWindow r false ⟨0⟩ true nid preLength n
            (clearTaintAt (joinTaintAt (joinTaintAt post w.toObjId sT) w.toObjId sN) nid)
      | .toBound t =>
          originateWindow r false ⟨0⟩ true nid preLength n (joinTaintAt post t.toObjId sT))
      preLength n wN.tag0 wN.tag1 wN.tag2 wN.tag3 wN.tag4 wN.tag5 wN.tag6 wN.tag7 wN.count
      wN.saturated)
    preLength n wT.tag0 wT.tag1 wT.tag2 wT.tag3 wT.tag4 wT.tag5 wT.tag6 wT.tag7 wT.count
    wT.saturated

/-- The declassified signal's taint step is the specification's, given source
words that decode to the source taint at the caller (`hT`) and at the
notification its operand names (`hN`). -/
theorem declassifySignalTaintStep_eq (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (h : decoded.operation = .declassifySignal)
    (preEpoch preLength : UInt64) (P : TaintMap) (wT wN : TaintWords)
    (hT : wT.decode = P tid.toObjId)
    (hN : wN.decode = P (operandObjectId (declassifyPlanOperand? st tid decoded.capAddr decoded.msgInfo.extraCaps)))
    (post : SystemState) :
    applySyscallTaintAfter (syscallTaintPlan st tid decoded) preEpoch.toNat preLength.toNat P post =
      declassifySignalTaintStep (signalTaintCaseOf st (declassifyPlanOperand? st tid decoded.capAddr decoded.msgInfo.extraCaps))
        (operandObjectId (declassifyPlanOperand? st tid decoded.capAddr decoded.msgInfo.extraCaps)) tid wT wN preEpoch preLength
        post := by
  have hST := decode_seedWords tid.toObjId
    (post.declassificationAudit.window preLength.toNat (recordedCount preEpoch preLength post).toNat) wT P hT
  unfold declassifySignalTaintStep
  have hBd := recordedCount_bound preEpoch preLength post
  rw [seedWordsFrom_eq _ _ _ _ _ _ hBd, seedWordsFrom_eq _ _ _ _ _ _ hBd]
  simp only [TaintWords.mk_fields]
  simp only [applySyscallTaintAfter, syscallTaintPlan, contentFlowClass, h,
    operationRecordsDeclassification, ↓reduceIte, applyTaintStep, recordedSince_eq_window]
  obtain ⟨hE, hC, hB⟩ := declassifySignal_planFields_eq st tid decoded h
  rw [hE, hC, hB]
  revert hN
  generalize declassifyPlanOperand? st tid decoded.capAddr decoded.msgInfo.extraCaps = operand
  intro hN
  have hSN := decode_seedWords _
    (post.declassificationAudit.window preLength.toNat (recordedCount preEpoch preLength post).toNat) wN P hN
  rcases operand with _ | cap
  · simp only [List.foldl_nil, List.append_nil, signalTaintCaseOf]
    exact (originateWindow_eq _ _ _ _ _ [] [] (fun _ => rfl) (fun _ => rfl) _ _ _ hBd).symm
  · cases hTgt : cap.target with
    | object nid =>
      simp only [operandObjectId, capObjectId, hTgt] at hSN
      simp only [signalTaintCaseOf, signalTaintCaseOfCap, operandObjectId, capObjectId, hTgt,
        signalTaintEdges, signalClearedNotification, signalBypassedNotification]
      cases signalDelivery st nid with
      | stored =>
        simp only [List.foldl_cons, List.foldl_nil, List.append_nil,
          joinTaintAt_toWords_of_decode _ _ hST]
        exact (originateWindow_eq _ _ _ _ _ [] [] (fun _ => rfl) (fun _ => rfl) _ _ _ hBd).symm
      | toWaiter w =>
        simp only [List.foldl_cons, List.foldl_nil, List.append_nil,
          joinTaintAt_toWords_of_decode _ _ hST, joinTaintAt_toWords_of_decode _ _ hSN]
        exact (originateWindow_eq _ _ _ _ _ [] [nid] (fun _ => rfl)
          (fun x => by rw [List.contains_cons, List.contains_nil, Bool.or_false, Bool.true_and])
          _ _ _ hBd).symm
      | toBound t =>
        simp only [List.foldl_cons, List.foldl_nil, List.nil_append,
          joinTaintAt_toWords_of_decode _ _ hST]
        exact (originateWindow_eq _ _ _ _ _ [] [nid] (fun _ => rfl)
          (fun x => by rw [List.contains_cons, List.contains_nil, Bool.or_false, Bool.true_and])
          _ _ _ hBd).symm
    | _ =>
      simp only [List.foldl_nil, List.append_nil, signalTaintCaseOf, signalTaintCaseOfCap, hTgt]
      exact (originateWindow_eq _ _ _ _ _ [] [] (fun _ => rfl) (fun _ => rfl) _ _ _ hBd).symm

end SeLe4n.Kernel
