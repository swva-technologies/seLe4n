-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Scheduler.EdfModel.Spec
import SeLe4n.Kernel.SchedContext.Budget

/-! # The EDF model's refill steps are the kernel's

Each refill step of the model (`Spec.lean`) is the kernel's own function of
`SchedContext/Budget.lean`, read over `Nat` through `absCtx`, while no time or
amount reaches the word's bound:

- `Srv.charge` is `SchedContext.refillBudgetCheck` of one tick, which is
  `SchedContext.chargeRefills` of a sporadic context;
- `Srv.release` is `SchedContext.releaseReadyHead`;
- `Srv.unblock` is `SchedContext.refillUnblockCheck` of a sporadic context.

The deadline and readiness are the model's own fields; the kernel has neither. -/

namespace SeLe4n.Kernel.EdfModel

open SeLe4n SeLe4n.Kernel

/-- A kernel refill read over `Nat`. -/
def absRefill (r : ReplenishmentEntry) : Refill := ⟨r.amount.val, r.eligibleAt.toNat⟩

/-- A kernel scheduling context read as the model's context, with the model's
deadline and readiness. -/
def absCtx (sc : SchedContext) (deadline : Nat) (ready : Bool) : Srv :=
  { head := sc.budgetRemaining.val, start := sc.periodStart.toNat,
    pend := sc.replenishments.map absRefill, deadline := deadline, ready := ready }

@[simp] theorem absCtx_head (sc : SchedContext) (dl : Nat) (rd : Bool) :
    (absCtx sc dl rd).head = sc.budgetRemaining.val := rfl
@[simp] theorem absCtx_start (sc : SchedContext) (dl : Nat) (rd : Bool) :
    (absCtx sc dl rd).start = sc.periodStart.toNat := rfl
@[simp] theorem absCtx_pend (sc : SchedContext) (dl : Nat) (rd : Bool) :
    (absCtx sc dl rd).pend = sc.replenishments.map absRefill := rfl
@[simp] theorem absCtx_deadline (sc : SchedContext) (dl : Nat) (rd : Bool) :
    (absCtx sc dl rd).deadline = dl := rfl
@[simp] theorem absCtx_ready (sc : SchedContext) (dl : Nat) (rd : Bool) :
    (absCtx sc dl rd).ready = rd := rfl

/-- A kernel scheduling context's configuration in the model, in domain `d`. -/
def absConfig (sc : SchedContext) (d : Nat) : Config :=
  { budget := sc.budget.val, period := sc.period.val, limit := sc.refillLimit.toNat, domain := d }

/-- Two model contexts with the same fields are equal. -/
theorem Srv.ext' {a b : Srv} (h1 : a.head = b.head) (h2 : a.start = b.start)
    (h3 : a.pend = b.pend) (h4 : a.deadline = b.deadline) (h5 : a.ready = b.ready) : a = b := by
  cases a; cases b; simp only at h1 h2 h3 h4 h5; subst h1 h2 h3 h4 h5; rfl

/-- `scheduleUsedList` steps past every refill but the last. -/
theorem scheduleUsedList_cons₂ (full : Bool) (u x y : ReplenishmentEntry)
    (rest : List ReplenishmentEntry) :
    scheduleUsedList full u (x :: y :: rest) = x :: scheduleUsedList full u (y :: rest) := by
  unfold scheduleUsedList
  rw [List.getLast?_cons_cons]
  cases h : (y :: rest).getLast? with
  | none => simp at h
  | some l =>
    simp only [List.dropLast_cons_cons]
    split
    · simp
    · split <;> simp

/-- The kernel's `schedule_used` is the model's, while the last refill's end
and the merged amount fit the word. -/
theorem scheduleUsedList_abs (full : Bool) (u : ReplenishmentEntry) :
    ∀ P : List ReplenishmentEntry,
      (∀ l ∈ P, l.eligibleAt.toNat + l.amount.val < 2 ^ 64 ∧
        l.amount.val + u.amount.val < 2 ^ 64) →
      (scheduleUsedList full u P).map absRefill =
        scheduleUsed full (absRefill u) (P.map absRefill)
  | [], _ => by simp [scheduleUsedList, scheduleUsed]
  | [l], h => by
    obtain ⟨h1, h2⟩ := h l (by simp)
    simp only [Budget.val] at h1 h2
    unfold scheduleUsedList
    simp only [List.getLast?_singleton, List.map_cons, List.map_nil, scheduleUsed, absRefill,
      Budget.val]
    have hle : (u.eligibleAt ≤ timeAdd l.eligibleAt l.amount.word) ↔
        u.eligibleAt.toNat ≤ l.eligibleAt.toNat + l.amount.word.toNat := by
      rw [UInt64.le_iff_toNat_le, timeAdd_toNat_of_lt h1]
    by_cases hc : u.eligibleAt.toNat ≤ l.eligibleAt.toNat + l.amount.word.toNat
    · simp [hle.mpr hc, hc, timeAdd_toNat_of_lt h2, absRefill, Budget.val]
    · have hc' : ¬ u.eligibleAt ≤ timeAdd l.eligibleAt l.amount.word := fun h' => hc (hle.mp h')
      cases full
      · simp [hc', hc, absRefill, Budget.val]
      · simp [hc', hc, timeAdd_toNat_of_lt h2, timeSub_toNat, absRefill, Budget.val]
  | x :: y :: rest, h => by
    rw [scheduleUsedList_cons₂, List.map_cons, List.map_cons, List.map_cons]
    have ih := scheduleUsedList_abs full u (y :: rest)
      (fun l hl => h l (List.mem_cons_of_mem _ hl))
    rw [List.map_cons] at ih
    rw [ih]
    rfl

/-- The refills' fullness as the model reads it. -/
theorem refillFull_eq (sc : SchedContext) :
    sc.refillFull = decide (sc.refillLimit.toNat ≤
      (if 0 < sc.budgetRemaining.val then 1 else 0) + sc.replenishments.length) := by
  unfold SchedContext.refillFull
  rw [← SchedContext.refillSize_eq]
  simp only [UInt64.le_iff_toNat_le]

/-- A write of the head leaves the refill limit. -/
theorem refillLimit_headUpdate (sc : SchedContext) (b : Budget) (p : UInt64) (a : Bool) :
    ({ sc with budgetRemaining := b, periodStart := p, isActive := a } : SchedContext).refillLimit =
      sc.refillLimit := rfl

/-- A write of the head leaves the pending refills. -/
theorem replenishments_headUpdate (sc : SchedContext) (b : Budget) (p : UInt64) (a : Bool) :
    ({ sc with budgetRemaining := b, periodStart := p, isActive := a } : SchedContext).replenishments =
      sc.replenishments := rfl

/-- **The charge is the kernel's.**  One tick charged by the model is
`refillBudgetCheck` of one tick, while the head's release one period on and the
pending refills' ends fit the word. -/
theorem absCtx_refillBudgetCheck (sc : SchedContext) (d deadline : Nat) (ready : Bool)
    (hP : sc.periodStart.toNat + sc.period.val < 2 ^ 64) (hS : sc.periodStart.toNat + 1 < 2 ^ 64)
    (hL : ∀ l ∈ sc.replenishments, l.eligibleAt.toNat + l.amount.val < 2 ^ 64 ∧
      l.amount.val + 1 < 2 ^ 64) :
    absCtx (sc.refillBudgetCheck 1) deadline ready =
      (absCtx sc deadline ready).charge (absConfig sc d) := by
  have hu : (timeAdd sc.periodStart sc.period.word).toNat = sc.periodStart.toNat + sc.period.val :=
    timeAdd_toNat_of_lt hP
  unfold SchedContext.refillBudgetCheck Srv.charge
  by_cases hb0 : sc.budgetRemaining.word = 0
  · have : sc.budgetRemaining.val = 0 := by simp [Budget.val, hb0]
    simp [hb0, absCtx, this]
  have hbpos : 0 < sc.budgetRemaining.val := by
    simp only [Budget.val]
    have : sc.budgetRemaining.word.toNat ≠ 0 := fun h => hb0 (UInt64.toNat_inj.mp (by simpa using h))
    omega
  have hne : ¬ (absCtx sc deadline ready).head = 0 := by simp only [absCtx_head]; omega
  simp only [hb0, or_false, show ¬ ((1 : UInt64) = 0) from by decide, ↓reduceIte, hne]
  by_cases hb1 : sc.budgetRemaining.word ≤ 1
  · have hv1 : sc.budgetRemaining.val = 1 := by
      have h2 : sc.budgetRemaining.word.toNat ≤ (1 : UInt64).toNat := UInt64.le_iff_toNat_le.mp hb1
      have : sc.budgetRemaining.val = sc.budgetRemaining.word.toNat := rfl
      simp only [UInt64.reduceToNat] at h2; omega
    have hh : (absCtx sc deadline ready).head ≤ 1 := by simp only [absCtx_head]; omega
    simp only [hb1, ↓reduceIte, hh]
    have hf := SchedContext.fields_of_pendingErased
      (SchedContext.scheduleUsed_pendingErased
        ({ sc with budgetRemaining := ⟨0⟩, isActive := false } : SchedContext)
        sc.budgetRemaining.word (timeAdd sc.periodStart sc.period.word))
    refine Srv.ext' ?_ ?_ ?_ rfl rfl
    · simp only [absCtx, hf.2.2.2.2.2.2.1]; rfl
    · simp only [absCtx, hf.2.2.2.2.2.2.2.1]
    · simp only [absCtx]
      rw [SchedContext.scheduleUsed_replenishments, scheduleUsedList_abs]
      · simp only [refillFull_eq, absConfig, List.length_map, absRefill, Budget.val, hu]
        have hl : ({ sc with budgetRemaining := ⟨0⟩, isActive := false } : SchedContext).refillLimit
            = sc.refillLimit := rfl
        have hr : ({ sc with budgetRemaining := ⟨0⟩, isActive := false } : SchedContext).replenishments
            = sc.replenishments := rfl
        rw [hl, hr]
        simp only [Budget.val] at hv1
        simp [hv1]
      · intro l hl
        have := hL l hl
        exact ⟨this.1, by simp only [Budget.val] at hv1 this ⊢; omega⟩
  · have hv1 : 1 < sc.budgetRemaining.val := by
      have : ¬ sc.budgetRemaining.word.toNat ≤ 1 := fun h =>
        hb1 (UInt64.le_iff_toNat_le.mpr (by simpa using h))
      simp only [Budget.val]; omega
    have hh : ¬ (absCtx sc deadline ready).head ≤ 1 := by simp only [absCtx_head]; omega
    simp only [hb1, ↓reduceIte, hh]
    have hsub : (timeSub sc.budgetRemaining.word 1).toNat = sc.budgetRemaining.val - 1 := by
      rw [timeSub_toNat]; rfl
    have hadd : (timeAdd sc.periodStart 1).toNat = sc.periodStart.toNat + 1 :=
      timeAdd_toNat_of_lt (by simpa using hS)
    have hf := SchedContext.fields_of_pendingErased
      (SchedContext.scheduleUsed_pendingErased
        ({ sc with budgetRemaining := ⟨timeSub sc.budgetRemaining.word 1⟩,
                   periodStart := timeAdd sc.periodStart 1, isActive := true } : SchedContext)
        1 (timeAdd sc.periodStart sc.period.word))
    refine Srv.ext' ?_ ?_ ?_ rfl rfl
    · simp only [absCtx, hf.2.2.2.2.2.2.1]; exact hsub
    · simp only [absCtx, hf.2.2.2.2.2.2.2.1]; exact hadd
    · simp only [absCtx]
      rw [SchedContext.scheduleUsed_replenishments, scheduleUsedList_abs]
      · simp only [refillFull_eq, absConfig, List.length_map, absRefill, hu]
        have hpos : 0 < (timeSub sc.budgetRemaining.word 1).toNat := by rw [hsub]; omega
        rw [refillLimit_headUpdate, replenishments_headUpdate]
        simp [hpos, Budget.val]
      · intro l hl
        have := hL l hl
        exact ⟨this.1, by simpa using this.2⟩

/-- The kernel's charge of a sporadic context's refills, `chargeRefills`, is the
model's charge. -/
theorem absCtx_chargeRefills (sc : SchedContext) (d deadline : Nat) (ready : Bool)
    (hrr : sc.roundRobin = false)
    (hP : sc.periodStart.toNat + sc.period.val < 2 ^ 64) (hS : sc.periodStart.toNat + 1 < 2 ^ 64)
    (hL : ∀ l ∈ sc.replenishments, l.eligibleAt.toNat + l.amount.val < 2 ^ 64 ∧
      l.amount.val + 1 < 2 ^ 64) :
    absCtx (sc.chargeRefills 1) deadline ready =
      (absCtx sc deadline ready).charge (absConfig sc d) := by
  rw [SchedContext.chargeRefills_of_sporadic sc 1 hrr]
  exact absCtx_refillBudgetCheck sc d deadline ready hP hS hL

/-- No release is due: the releases leave the context. -/
theorem releaseReadyHeadN_stop (sc : SchedContext) (now : UInt64) (h : sc.releaseDue now = false) :
    ∀ n, SchedContext.releaseReadyHeadN n sc now = sc
  | 0 => rfl
  | n + 1 => by simp [SchedContext.releaseReadyHeadN, h]

/-- **The release is the kernel's.**  The model's release at `now` is
`releaseReadyHead`, while every pending refill holds time; the deadline and
readiness are the model's. -/
theorem absCtx_releaseReadyHead (sc : SchedContext) (c : Config) (now : UInt64)
    (deadline : Nat) (ready : Bool) (hpos : ∀ r ∈ sc.replenishments, 0 < r.amount.val) :
    absCtx (sc.releaseReadyHead now) ((absCtx sc deadline ready).release c now.toNat).deadline
      ((absCtx sc deadline ready).release c now.toNat).ready =
      (absCtx sc deadline ready).release c now.toNat := by
  unfold SchedContext.releaseReadyHead
  by_cases hb : sc.budgetRemaining.word = 0
  · have hb' : sc.budgetRemaining.val = 0 := by simp [Budget.val, hb]
    have hbn : sc.budgetRemaining.word.toNat = 0 := hb'
    cases hp : sc.refillHeadPresent with
    | false =>
      have hd : sc.releaseDue now = false := by simp [SchedContext.releaseDue, hp]
      rw [releaseReadyHeadN_stop sc now hd]
      have hr : sc.replenishments = [] := by simp [SchedContext.replenishments, hp]
      unfold Srv.release
      simp [hb', hr, absCtx]
    | true =>
      have hr := SchedContext.replenishments_of_present hp
      by_cases he : sc.refillHeadEligibleAt ≤ now
      · have hd : sc.releaseDue now = true := by simp [SchedContext.releaseDue, hp, hb, he]
        have ha : 0 < sc.refillHeadAmount.toNat := by
          have := hpos _ (by rw [hr]; exact List.mem_cons_self ..)
          simpa [Budget.val] using this
        have hone : sc.releaseOne now =
            { sc.refillPop with
              budgetRemaining := ⟨sc.refillHeadAmount⟩
              periodStart := sc.refillHeadEligibleAt
              isActive := decide (0 < sc.refillHeadAmount) } := by
          unfold SchedContext.releaseOne; simp [hb, hp, he]
        have hd1 : (sc.releaseOne now).releaseDue now = false := by
          rw [hone]
          simp only [SchedContext.releaseDue, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          left; left
          intro h0; rw [h0] at ha; simp at ha
        have hstep : SchedContext.releaseReadyHeadN maxReplenishments sc now = sc.releaseOne now := by
          show SchedContext.releaseReadyHeadN 8 sc now = _
          simp only [SchedContext.releaseReadyHeadN, hd, ↓reduceIte]
          exact releaseReadyHeadN_stop _ now hd1 7
        rw [hstep, hone]
        have he' : sc.refillHeadEligibleAt.toNat ≤ now.toNat := UInt64.le_iff_toNat_le.mp he
        unfold Srv.release
        simp only [absCtx_head, hbn, ↓reduceIte, absCtx_pend, hr, List.map_cons, absRefill,
          Budget.val, he']
        refine Srv.ext' ?_ ?_ ?_ rfl rfl
        · rfl
        · rfl
        · simp only [absCtx_pend]
          rw [replenishments_headUpdate, SchedContext.refillPop_replenishments, hr]
          rfl
      · have hd : sc.releaseDue now = false := by simp [SchedContext.releaseDue, he]
        rw [releaseReadyHeadN_stop sc now hd]
        have he' : ¬ sc.refillHeadEligibleAt.toNat ≤ now.toNat := fun h =>
          he (UInt64.le_iff_toNat_le.mpr h)
        unfold Srv.release
        simp only [absCtx_head, hbn, ↓reduceIte, absCtx_pend, hr, List.map_cons, absRefill,
          Budget.val, he']
        rfl
  · have hd : sc.releaseDue now = false := by simp [SchedContext.releaseDue, hb]
    rw [releaseReadyHeadN_stop sc now hd]
    have hb' : ¬ sc.budgetRemaining.val = 0 := by
      intro h; apply hb; apply UInt64.toNat_inj.mp; simpa [Budget.val] using h
    unfold Srv.release
    simp only [absCtx_head, hb', ↓reduceIte]
    rfl

/-- A write of the head's amount leaves the pending refills. -/
theorem replenishments_budgetUpdate (sc : SchedContext) (b : Budget) :
    ({ sc with budgetRemaining := b } : SchedContext).replenishments = sc.replenishments := rfl

/-- A write of the head's start leaves the pending refills. -/
theorem replenishments_startUpdate (sc : SchedContext) (p : UInt64) :
    ({ sc with periodStart := p } : SchedContext).replenishments = sc.replenishments := rfl

/-- `refill_unblock_check`'s merge is the model's, with fuel for every pending
refill, while the head's end and all the amounts fit the word. -/
theorem mergeOverlapping_abs : ∀ (n : Nat) (sc : SchedContext),
    sc.replenishments.length ≤ n →
    sc.periodStart.toNat + sc.budgetRemaining.val + sumAmounts (sc.replenishments.map absRefill)
      < 2 ^ 64 →
    (SchedContext.mergeOverlapping n sc).periodStart = sc.periodStart ∧
    (SchedContext.mergeOverlapping n sc).budgetRemaining.val =
      (mergeHead sc.periodStart.toNat sc.budgetRemaining.val (sc.replenishments.map absRefill)).1 ∧
    (SchedContext.mergeOverlapping n sc).replenishments.map absRefill =
      (mergeHead sc.periodStart.toNat sc.budgetRemaining.val (sc.replenishments.map absRefill)).2
  | 0, sc, hl, _ => by
    have : sc.replenishments = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [SchedContext.mergeOverlapping, this, mergeHead]
  | n + 1, sc, hl, hfit => by
    cases hp : sc.refillHeadPresent with
    | false =>
      simp [SchedContext.mergeOverlapping, hp, mergeHead]
    | true =>
      have hr := SchedContext.replenishments_of_present hp
      rw [hr] at hl hfit
      simp only [List.map_cons, sumAmounts, absRefill, Budget.val] at hfit
      simp only [List.length_cons] at hl
      have hb : (timeAdd sc.periodStart sc.budgetRemaining.word).toNat =
          sc.periodStart.toNat + sc.budgetRemaining.word.toNat := timeAdd_toNat_of_lt (by omega)
      by_cases he : sc.refillHeadEligibleAt ≤ timeAdd sc.periodStart sc.budgetRemaining.word
      · have he' : sc.refillHeadEligibleAt.toNat ≤ sc.periodStart.toNat + sc.budgetRemaining.word.toNat := by
          rw [← hb]; exact UInt64.le_iff_toNat_le.mp he
        have hsum : (timeAdd sc.budgetRemaining.word sc.refillHeadAmount).toNat =
            sc.budgetRemaining.word.toNat + sc.refillHeadAmount.toNat :=
          timeAdd_toNat_of_lt (by omega)
        have hstart : sc.refillPop.periodStart = sc.periodStart :=
          (SchedContext.fields_of_pendingErased (SchedContext.refillPop_pendingErased sc)).2.2.2.2.2.2.2.1
        have hrep : sc.refillPop.replenishments = sc.refillTail := by
          rw [SchedContext.refillPop_replenishments, hr]; rfl
        have ih := mergeOverlapping_abs n
          { sc.refillPop with budgetRemaining := ⟨timeAdd sc.budgetRemaining.word sc.refillHeadAmount⟩ }
          (by rw [replenishments_budgetUpdate, hrep]; omega)
          (by
            rw [replenishments_budgetUpdate, hrep]
            show sc.refillPop.periodStart.toNat + (timeAdd sc.budgetRemaining.word sc.refillHeadAmount).toNat
              + _ < _
            rw [hstart, hsum]; omega)
        rw [replenishments_budgetUpdate, hrep] at ih
        simp only [SchedContext.mergeOverlapping, hp, he, and_self, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · rw [ih.1]; exact hstart
        · rw [ih.2.1, hr]
          simp only [List.map_cons, mergeHead, absRefill, Budget.val]
          simp only [he', ↓reduceIte]
          show (mergeHead (sc.refillPop.periodStart).toNat
            (timeAdd sc.budgetRemaining.word sc.refillHeadAmount).toNat _).1 = _
          rw [hstart, hsum]
        · rw [ih.2.2, hr]
          simp only [List.map_cons, mergeHead, absRefill, Budget.val]
          simp only [he', ↓reduceIte]
          show (mergeHead (sc.refillPop.periodStart).toNat
            (timeAdd sc.budgetRemaining.word sc.refillHeadAmount).toNat _).2 = _
          rw [hstart, hsum]
      · have he' : ¬ sc.refillHeadEligibleAt.toNat ≤
            sc.periodStart.toNat + sc.budgetRemaining.word.toNat := by
          rw [← hb]; exact fun h => he (UInt64.le_iff_toNat_le.mpr h)
        simp only [SchedContext.mergeOverlapping, hp, he, and_false, ↓reduceIte, true_and]
        refine ⟨?_, ?_⟩
        · rw [hr]; simp only [List.map_cons, mergeHead, absRefill]
          simp only [Budget.val] at he' ⊢; simp [he']
        · rw [hr]; simp only [List.map_cons, mergeHead, absRefill]
          simp only [Budget.val] at he' ⊢; simp [he']

/-- A context holds at most `maxReplenishments` pending refills. -/
theorem replenishments_length_le (sc : SchedContext) :
    sc.replenishments.length ≤ maxReplenishments := by
  have := sc.tailUsed_le
  rw [SchedContext.replenishments_length]
  unfold refillTailCapacity maxReplenishments at this
  unfold maxReplenishments
  split <;> omega

/-- **The unblock is the kernel's.**  The model's unblock at `t` is
`refillUnblockCheck` of a sporadic context (budget below period; a round-robin
context is never unblocked), while `t`, the head and the pending amounts fit
the word. -/
theorem absCtx_refillUnblockCheck (sc : SchedContext) (t : UInt64) (deadline : Nat) (ready : Bool)
    (hrr : sc.roundRobin = false)
    (hfit : t.toNat + sc.budgetRemaining.val + sumAmounts (sc.replenishments.map absRefill) < 2 ^ 64) :
    absCtx (sc.refillUnblockCheck t) deadline ready = (absCtx sc deadline ready).unblock t.toNat := by
  unfold SchedContext.refillUnblockCheck Srv.unblock
  simp only [hrr, and_true]
  have hiff : (0 < sc.budgetRemaining.word ∧ sc.periodStart ≤ t) ↔
      (absCtx sc deadline ready).moves t.toNat := by
    unfold Srv.moves
    simp only [absCtx_head, absCtx_start, Budget.val]
    rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
    simp
  by_cases h : 0 < sc.budgetRemaining.word ∧ sc.periodStart ≤ t
  · have hm := hiff.mp h
    simp only [h, and_self, ↓reduceIte, hm]
    have := mergeOverlapping_abs maxReplenishments { sc with periodStart := t }
      (by rw [replenishments_startUpdate]; exact replenishments_length_le sc)
      (by rw [replenishments_startUpdate]; exact hfit)
    rw [replenishments_startUpdate] at this
    refine Srv.ext' ?_ ?_ ?_ rfl rfl
    · exact this.2.1
    · simp only [absCtx_start]; rw [this.1]
    · exact this.2.2
  · have hm : ¬ (absCtx sc deadline ready).moves t.toNat := fun h' => h (hiff.mpr h')
    simp only [h, ↓reduceIte, hm]

end SeLe4n.Kernel.EdfModel
