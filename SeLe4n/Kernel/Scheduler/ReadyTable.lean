-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Prelude
import SeLe4n.Model.WordArray

/-!
# A core's ready queues

seL4's `ksReadyQueues` with its bitmap (`ksReadyQueuesL2Bitmap`): for each domain
and priority the first and the last queued thread, and for each domain one bit per
priority.  Everything is one flat byte array, so an enqueue or a dequeue writes
three words in place and the scheduler's pick reads at most five, however many
threads are queued.
-/

namespace SeLe4n.Kernel

namespace ReadyWords

/-- The bucket's index as a word, for a row and a column the table has. -/
@[inline] def bucketW (d p : Nat) : UInt64 := d.toUInt64 <<< 8 + p.toUInt64

theorem toNat_bucketW {d p : Nat} (hd : d < 16) (hp : p < 256) :
    (bucketW d p).toNat = d * 256 + p := by
  unfold bucketW
  rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, WordVec.toUInt64_toNat_of_lt (by omega), WordVec.toUInt64_toNat_of_lt (by omega)]
  have h8 : (8 : UInt64).toNat % 64 = 8 := by decide
  have hBase : 2 ^ 8 = 256 := by decide
  rw [h8, Nat.shiftLeft_eq, hBase]
  omega

/-- The code of bucket `(d, p)`'s first thread. -/
@[reducible] def headAt (a : WordArray) (d p : Nat) : UInt64 := a.get ((d * 256 + p) * 2)

/-- The code of bucket `(d, p)`'s last thread. -/
@[reducible] noncomputable def tailAt (a : WordArray) (d p : Nat) : UInt64 := a.get ((d * 256 + p) * 2 + 1)

/-- Bitmap word `i` of domain `d`: a bit for each of the priorities `64 i … 64 i + 63`. -/
@[reducible] def mapAt (a : WordArray) (d i : Nat) : UInt64 := a.get (8192 + d * 4 + i)

/-- Priority `p`'s bit in domain `d`'s bitmap. -/
noncomputable def bitAt (a : WordArray) (d p : Nat) : Bool := (mapAt a d (p / 64)).toNat.testBit (p % 64)

/-- The bitmap word with bit `k` set, or cleared. -/
@[inline] def putBit (w : UInt64) (k : UInt64) (on : Bool) : UInt64 :=
  if on then w ||| ((1 : UInt64) <<< k) else w &&& ~~~((1 : UInt64) <<< k)

theorem testBit_putBit (w : UInt64) {k : Nat} (hk : k < 64) (on : Bool) {j : Nat} (hj : j < 64) :
    (putBit w k.toUInt64 on).toNat.testBit j = if j = k then on else w.toNat.testBit j := by
  have hs : ((1 : UInt64) <<< k.toUInt64).toNat = 2 ^ k := by
    rw [UInt64.toNat_shiftLeft, WordVec.toUInt64_toNat_of_lt (by omega), Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq]
    simp only [UInt64.toNat_one, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)
  unfold putBit
  cases on with
  | true =>
    rw [ite_eq_left rfl, UInt64.toNat_or, hs, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases h : j = k
    · subst h; simp
    · simp [h, Ne.symm h]
  | false =>
    rw [ite_eq_right (by decide), UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_not, hs]
    have hlt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
    have e : UInt64.size - 1 - 2 ^ k = 2 ^ 64 - (2 ^ k + 1) := by simp only [UInt64.size]; omega
    rw [e, Nat.testBit_two_pow_sub_succ hlt, Nat.testBit_two_pow]
    by_cases h : j = k
    · subst h; simp
    · simp [h, Ne.symm h, hj]

end ReadyWords

open ReadyWords

/-- **One core's ready queues** — seL4's `ksReadyQueues` with its bitmap: for each
domain and priority the first and the last queued thread (0 = none), and for each
domain one bit per priority, set exactly when that queue holds a thread.  The
whole table is one byte array, written in place. -/
structure RunQueueEnds where
  arr : WordArray
  size_eq : arr.bytes.size = 8 * 8256
  /-- A priority's bit says whether its queue holds a thread. -/
  bits : ∀ d p, d < 16 → p < 256 → (bitAt arr d p = true ↔ headAt arr d p ≠ 0)

namespace RunQueueEnds

theorem ext {e f : RunQueueEnds} (h : e.arr = f.arr) : e = f := by
  cases e; cases f; cases h; rfl

theorem size_words (e : RunQueueEnds) : e.arr.size = 8256 := by
  unfold WordArray.size; rw [e.size_eq]

/-- The table with every queue empty. -/
def empty : RunQueueEnds where
  arr := WordArray.zerosW 66048 66048 (WordArray.fits_of_lt (by decide))
  size_eq := by rw [WordArray.zerosW_eq (n := 8256) _ (WordArray.fits_of_lt (by decide)) (by decide), WordArray.bytes_size_zeros]
  bits := by
    intro d p _ _
    rw [WordArray.zerosW_eq (n := 8256) _ (WordArray.fits_of_lt (by decide)) (by decide)]
    simp [bitAt]

/-- The code of the first thread queued at domain `d` and priority `p`, 0 when
none is. -/
def headOf (e : RunQueueEnds) (d p : Nat) : UInt64 :=
  if d < 16 ∧ p < 256 then headAt e.arr d p else 0

/-- The code of the last thread queued at domain `d` and priority `p`, 0 when
none is. -/
noncomputable def tailOf (e : RunQueueEnds) (d p : Nat) : UInt64 :=
  if d < 16 ∧ p < 256 then tailAt e.arr d p else 0

/-- The highest priority with a thread queued in domain `d`, `256` when no thread
is: the top bit of the domain's highest nonzero bitmap word. -/
def topOf (e : RunQueueEnds) (d : Nat) : Nat :=
  if d < 16 then
    if mapAt e.arr d 3 ≠ 0 then 192 + (mapAt e.arr d 3).log2.toNat
    else if mapAt e.arr d 2 ≠ 0 then 128 + (mapAt e.arr d 2).log2.toNat
    else if mapAt e.arr d 1 ≠ 0 then 64 + (mapAt e.arr d 1).log2.toNat
    else if mapAt e.arr d 0 ≠ 0 then (mapAt e.arr d 0).log2.toNat
    else 256
  else 256

/-- The thread the scheduler runs next in domain `d`: the first at the highest
priority that has one, 0 when none is queued there. -/
noncomputable def pickHead (e : RunQueueEnds) (d : Nat) : UInt64 := e.headOf d (e.topOf d)

/-- The words of `setEnds`: the queue's two ends and its bitmap word. -/
noncomputable def setWords (a : WordArray) (d p : Nat) (h t : UInt64) : WordArray :=
  ((a.set ((d * 256 + p) * 2) h).set ((d * 256 + p) * 2 + 1) t).set (8192 + d * 4 + p / 64)
    (putBit (mapAt a d (p / 64)) (p % 64).toUInt64 (h != 0))

theorem get_setWords (e : RunQueueEnds) {d p : Nat} (hd : d < 16) (hp : p < 256)
    (h t : UInt64) (i : Nat) :
    (setWords e.arr d p h t).get i =
      if i = 8192 + d * 4 + p / 64 then
        putBit (mapAt e.arr d (p / 64)) (p % 64).toUInt64 (h != 0)
      else if i = (d * 256 + p) * 2 + 1 then t
      else if i = (d * 256 + p) * 2 then h
      else e.arr.get i := by
  have hs := e.size_words
  unfold setWords
  by_cases h1 : i = 8192 + d * 4 + p / 64
  · rw [ite_eq_left h1, h1, WordArray.get_set_self _ (by simp only [WordArray.size_set, hs]; omega)]
  · rw [ite_eq_right h1, WordArray.get_set_ne _ (Ne.symm h1)]
    by_cases h2 : i = (d * 256 + p) * 2 + 1
    · rw [ite_eq_left h2, h2, WordArray.get_set_self _ (by simp only [WordArray.size_set, hs]; omega)]
    · rw [ite_eq_right h2, WordArray.get_set_ne _ (Ne.symm h2)]
      by_cases h3 : i = (d * 256 + p) * 2
      · rw [ite_eq_left h3, h3, WordArray.get_set_self _ (by simp only [hs]; omega)]
      · rw [ite_eq_right h3, WordArray.get_set_ne _ (Ne.symm h3)]

theorem headAt_setWords (e : RunQueueEnds) {d p : Nat} (hd : d < 16)
    (hp : p < 256) (h t : UInt64) {d' p' : Nat} (hd' : d' < 16)
    (hp' : p' < 256) :
    headAt (setWords e.arr d p h t) d' p' = if d' = d ∧ p' = p then h else headAt e.arr d' p' := by
  unfold headAt
  rw [get_setWords e hd hp, ite_eq_right (by omega), ite_eq_right (by omega)]
  by_cases hc : d' = d ∧ p' = p
  · rw [ite_eq_left hc, ite_eq_left (by rw [hc.1, hc.2])]
  · rw [ite_eq_right hc, ite_eq_right (by omega)]

theorem tailAt_setWords (e : RunQueueEnds) {d p : Nat} (hd : d < 16)
    (hp : p < 256) (h t : UInt64) {d' p' : Nat} (hd' : d' < 16)
    (hp' : p' < 256) :
    tailAt (setWords e.arr d p h t) d' p' = if d' = d ∧ p' = p then t else tailAt e.arr d' p' := by
  unfold tailAt
  rw [get_setWords e hd hp, ite_eq_right (by omega)]
  by_cases hc : d' = d ∧ p' = p
  · rw [ite_eq_left hc, ite_eq_left (by rw [hc.1, hc.2])]
  · rw [ite_eq_right hc, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem bitAt_setWords (e : RunQueueEnds) {d p : Nat} (hd : d < 16)
    (hp : p < 256) (h t : UInt64) {d' p' : Nat} (hd' : d' < 16)
    (hp' : p' < 256) :
    bitAt (setWords e.arr d p h t) d' p' = if d' = d ∧ p' = p then h != 0 else bitAt e.arr d' p' := by
  unfold bitAt mapAt
  rw [get_setWords e hd hp]
  by_cases hw : 8192 + d' * 4 + p' / 64 = 8192 + d * 4 + p / 64
  · have hdd : d' = d := by omega
    have hpw : p' / 64 = p / 64 := by omega
    rw [ite_eq_left hw, testBit_putBit _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)), hdd, hpw]
    by_cases hb : p' % 64 = p % 64
    · rw [ite_eq_left hb, ite_eq_left ⟨rfl, by omega⟩]
    · rw [ite_eq_right hb, ite_eq_right (fun c => hb (by rw [c.2]))]
  · rw [ite_eq_right hw, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (fun c => hw (by rw [c.1, c.2]))]

/-- Set the two ends of the queue at domain `d` and priority `p`, and its bit;
nothing for a row or a column the table does not have. -/
noncomputable def setEnds (e : RunQueueEnds) (d p : Nat) (h t : UInt64) : RunQueueEnds :=
  if hb : d < 16 ∧ p < 256 then
    { arr := setWords e.arr d p h t
      size_eq := by unfold setWords; simp only [WordArray.bytes_size_set]; exact e.size_eq
      bits := by
        intro d' p' hd' hp'
        rw [bitAt_setWords e hb.1 hb.2 h t hd' hp', headAt_setWords e hb.1 hb.2 h t hd' hp']
        by_cases hc : d' = d ∧ p' = p
        · rw [ite_eq_left hc, ite_eq_left hc]; simp
        · rw [ite_eq_right hc, ite_eq_right hc]; exact e.bits d' p' hd' hp' }
  else e

theorem headOf_empty (d p : Nat) : empty.headOf d p = 0 := by
  unfold headOf empty headAt
  dsimp only
  rw [WordArray.zerosW_eq (n := 8256) _ (WordArray.fits_of_lt (by decide)) (by decide)]; simp

theorem tailOf_empty (d p : Nat) : empty.tailOf d p = 0 := by
  unfold tailOf empty tailAt
  dsimp only
  rw [WordArray.zerosW_eq (n := 8256) _ (WordArray.fits_of_lt (by decide)) (by decide)]; simp

theorem headOf_setEnds (e : RunQueueEnds) {d p : Nat} (hd : d < 16)
    (hp : p < 256) (h t : UInt64) (d' p' : Nat) :
    (e.setEnds d p h t).headOf d' p' = if d' = d ∧ p' = p then h else e.headOf d' p' := by
  unfold headOf setEnds
  rw [dite_eq_left ⟨hd, hp⟩]
  dsimp only
  by_cases hb : d' < 16 ∧ p' < 256
  · rw [ite_eq_left hb, ite_eq_left hb]; exact headAt_setWords e hd hp h t hb.1 hb.2
  · rw [ite_eq_right hb, ite_eq_right hb, ite_eq_right (fun (c : d' = d ∧ p' = p) => hb ⟨c.1 ▸ hd, c.2 ▸ hp⟩)]

theorem tailOf_setEnds (e : RunQueueEnds) {d p : Nat} (hd : d < 16)
    (hp : p < 256) (h t : UInt64) (d' p' : Nat) :
    (e.setEnds d p h t).tailOf d' p' = if d' = d ∧ p' = p then t else e.tailOf d' p' := by
  unfold tailOf setEnds
  rw [dite_eq_left ⟨hd, hp⟩]
  dsimp only
  by_cases hb : d' < 16 ∧ p' < 256
  · rw [ite_eq_left hb, ite_eq_left hb]; exact tailAt_setWords e hd hp h t hb.1 hb.2
  · rw [ite_eq_right hb, ite_eq_right hb, ite_eq_right (fun (c : d' = d ∧ p' = p) => hb ⟨c.1 ▸ hd, c.2 ▸ hp⟩)]

theorem log2_testBit {w : UInt64} (h : w ≠ 0) :
    w.log2.toNat < 64 ∧ w.toNat.testBit w.log2.toNat = true ∧
      ∀ j, w.log2.toNat < j → w.toNat.testBit j = false := by
  have h0 : w.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (by simpa using e))
  have hl : w.log2.toNat = w.toNat.log2 := rfl
  rw [hl]
  refine ⟨(Nat.log2_lt h0).mpr w.toNat_lt, Nat.testBit_log2 h0, fun j hj => ?_⟩
  exact Nat.testBit_lt_two_pow ((Nat.log2_lt h0).mp hj)

theorem mapAt_zero (e : RunQueueEnds) {d i : Nat} (h : mapAt e.arr d i = 0) {p : Nat}
    (hd : d < 16) (hp : p < 256) (hi : p / 64 = i) : e.headOf d p = 0 := by
  have := e.bits d p hd hp
  unfold headOf
  rw [ite_eq_left ⟨hd, hp⟩]
  apply Classical.byContradiction
  intro hn
  have := this.mpr hn
  unfold bitAt at this
  rw [hi, h] at this
  simp at this

theorem mapAt_top (e : RunQueueEnds) {d i : Nat} (hd : d < 16) (hi : i < 4)
    (h : mapAt e.arr d i ≠ 0) (hz : ∀ p, p < 256 → i < p / 64 → e.headOf d p = 0) :
    i * 64 + (mapAt e.arr d i).log2.toNat < 256 ∧
      e.headOf d (i * 64 + (mapAt e.arr d i).log2.toNat) ≠ 0 ∧
      ∀ p, p < 256 → i * 64 + (mapAt e.arr d i).log2.toNat < p → e.headOf d p = 0 := by
  obtain ⟨hl, ht, hf⟩ := log2_testBit h
  generalize hk : (mapAt e.arr d i).log2.toNat = k at hl ht hf
  have hb : i * 64 + k < 256 := by omega
  have e1 : (i * 64 + k) / 64 = i := by omega
  have e2 : (i * 64 + k) % 64 = k := by omega
  refine ⟨hb, ?_, fun p hp hlt => ?_⟩
  · have := (e.bits d (i * 64 + k) hd hb).mp (by unfold bitAt; rw [e1, e2]; exact ht)
    unfold headOf; rw [ite_eq_left ⟨hd, hb⟩]; exact this
  · by_cases hq : i < p / 64
    · exact hz p hp hq
    · have e3 : p / 64 = i := by omega
      have hn := hf (p % 64) (by omega)
      unfold headOf
      rw [ite_eq_left ⟨hd, hp⟩]
      apply Classical.byContradiction
      intro hc
      have := (e.bits d p hd hp).mpr hc
      unfold bitAt at this
      rw [e3, hn] at this
      cases this

/-- **The pick is the highest priority with a thread queued**: every queue above
it is empty, and it is `256` only when no thread is queued in the domain. -/
theorem topOf_spec (e : RunQueueEnds) (d : Nat) :
    (e.topOf d < 256 → e.headOf d (e.topOf d) ≠ 0) ∧
      ∀ p, (e.topOf d < p ∨ 256 ≤ e.topOf d) → e.headOf d p = 0 := by
  by_cases hd : d < 16
  case neg =>
    unfold topOf
    rw [ite_eq_right hd]
    exact ⟨fun h => absurd h (by decide), fun p _ => by unfold headOf; rw [ite_eq_right (fun c => hd c.1)]⟩
  have fin : ∀ i, i < 4 → mapAt e.arr d i ≠ 0 →
      (∀ p, p < 256 → i < p / 64 → e.headOf d p = 0) →
      e.topOf d = i * 64 + (mapAt e.arr d i).log2.toNat →
      (e.topOf d < 256 → e.headOf d (e.topOf d) ≠ 0) ∧
        ∀ p, (e.topOf d < p ∨ 256 ≤ e.topOf d) → e.headOf d p = 0 := by
    intro i hi hn hz ht
    obtain ⟨a, b, c⟩ := mapAt_top e hd hi hn hz
    rw [ht]
    refine ⟨fun _ => b, fun p hp => ?_⟩
    by_cases hpb : p < 256
    · exact c p hpb (hp.resolve_right (by omega))
    · unfold headOf; rw [ite_eq_right (fun c => hpb c.2)]
  by_cases h3 : mapAt e.arr d 3 = 0
  case neg =>
    exact fin 3 (by decide) h3 (fun p hp h => by omega) (by unfold topOf; rw [ite_eq_left hd, ite_eq_left h3])
  have zTop := fun p hp h => mapAt_zero e h3 (p := p) hd hp h
  by_cases h2 : mapAt e.arr d 2 = 0
  case neg =>
    exact fin 2 (by decide) h2 (fun p hp h => zTop p hp (by omega))
      (by unfold topOf; rw [ite_eq_left hd, ite_eq_right (not_not_intro h3), ite_eq_left h2])
  have zMid := fun p hp h => mapAt_zero e h2 (p := p) hd hp h
  by_cases h1 : mapAt e.arr d 1 = 0
  case neg =>
    exact fin 1 (by decide) h1
      (fun p hp h => by
        by_cases h' : p / 64 = 3
        · exact zTop p hp h'
        · exact zMid p hp (by omega))
      (by unfold topOf; rw [ite_eq_left hd, ite_eq_right (not_not_intro h3), ite_eq_right (not_not_intro h2), ite_eq_left h1])
  have zLow := fun p hp h => mapAt_zero e h1 (p := p) hd hp h
  have zs : ∀ p, p < 256 → 0 < p / 64 → e.headOf d p = 0 := fun p hp h => by
    by_cases h' : p / 64 = 3
    · exact zTop p hp h'
    · by_cases h'' : p / 64 = 2
      · exact zMid p hp h''
      · exact zLow p hp (by omega)
  by_cases h0 : mapAt e.arr d 0 = 0
  case neg =>
    exact fin 0 (by decide) h0 zs
      (by
        unfold topOf
        rw [ite_eq_left hd, ite_eq_right (not_not_intro h3), ite_eq_right (not_not_intro h2),
          ite_eq_right (not_not_intro h1), ite_eq_left h0]
        omega)
  have ht : e.topOf d = 256 := by
    unfold topOf
    rw [ite_eq_left hd, ite_eq_right (not_not_intro h3), ite_eq_right (not_not_intro h2),
      ite_eq_right (not_not_intro h1), ite_eq_right (not_not_intro h0)]
  rw [ht]
  refine ⟨fun h => absurd h (by decide), fun p _ => ?_⟩
  by_cases hpb : p < 256
  · by_cases hq : p / 64 = 0
    · exact mapAt_zero e h0 hd hpb hq
    · exact zs p hpb (by omega)
  · unfold headOf; rw [ite_eq_right (fun c => hpb c.2)]

end RunQueueEnds

namespace ReadyWords

/-- One halving step of `topBit`: how far down the word moves when anything is set
at or above bit `s`. -/
@[inline] def topShift (w s : UInt64) : UInt64 := if w >>> s = 0 then 0 else s

/-- The number of the highest set bit of a word, 0 for the word 0 (seL4's
`wordRadix - 1 - clzl`). -/
noncomputable def topBit (w : UInt64) : UInt64 := w.log2

/-- `topBit` as compiled: six halving steps, whatever the word. -/
@[inline] def topBitSteps (w : UInt64) : UInt64 :=
  let a := topShift w 32
  let w1 := w >>> a
  let b := topShift w1 16
  let w2 := w1 >>> b
  let c := topShift w2 8
  let w3 := w2 >>> c
  let d := topShift w3 4
  let w4 := w3 >>> d
  let e := topShift w4 2
  let w5 := w4 >>> e
  a + b + c + d + e + topShift w5 1

theorem log2_step {n m : Nat} (h : n / 2 ^ m ≠ 0) : n.log2 = m + (n / 2 ^ m).log2 := by
  have hn : n ≠ 0 := fun e => h (by rw [e, Nat.zero_div])
  apply (Nat.log2_eq_iff hn).mpr
  have h1 := Nat.log2_self_le h
  have h2 := Nat.lt_log2_self (n := n / 2 ^ m)
  have hp : 0 < 2 ^ m := Nat.two_pow_pos m
  constructor
  · rw [Nat.pow_add, Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hp).mp h1
  · rw [Nat.add_assoc, Nat.pow_add, Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hp).mp h2

/-- One step keeps the count: the shift taken plus what is left. -/
theorem topShift_spec (w : UInt64) {s : UInt64} {m : Nat} (hs : s.toNat = m) (hm : m < 64)
    (hb : w.toNat < 2 ^ (2 * m)) :
    w.toNat.log2 = (topShift w s).toNat + (w >>> topShift w s).toNat.log2 ∧
      (w >>> topShift w s).toNat < 2 ^ m ∧ (topShift w s).toNat ≤ m := by
  have hv : (w >>> s).toNat = w.toNat / 2 ^ m := by
    rw [UInt64.toNat_shiftRight, hs, Nat.mod_eq_of_lt hm, Nat.shiftRight_eq_div_pow]
  unfold topShift
  by_cases h : w >>> s = 0
  · rw [ite_eq_left h]
    have h0 : w.toNat / 2 ^ m = 0 := by rw [← hv, h]; rfl
    have hz : w >>> (0 : UInt64) = w := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_shiftRight]; simp
    rw [hz]
    refine ⟨by simp, ?_, by simp⟩
    exact (Nat.div_eq_zero_iff.mp h0).resolve_left (Nat.ne_of_gt (Nat.two_pow_pos m))
  · rw [ite_eq_right h, hs, hv]
    have h0 : w.toNat / 2 ^ m ≠ 0 := fun e => h (UInt64.toNat_inj.mp (hv.trans e))
    refine ⟨log2_step h0, ?_, Nat.le_refl m⟩
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)).mpr
    rw [← Nat.pow_add, ← Nat.two_mul]; exact hb

@[csimp] theorem topBit_eq_steps : @topBit = @topBitSteps := by
  funext w
  unfold topBit topBitSteps
  dsimp only
  obtain ⟨a1, a2, a3⟩ := topShift_spec w (s := 32) (m := 32) rfl (by decide) w.toNat_lt
  generalize topShift w 32 = a at *
  generalize w >>> a = w1 at *
  obtain ⟨b1, b2, b3⟩ := topShift_spec w1 (s := 16) (m := 16) rfl (by decide) a2
  generalize topShift w1 16 = b at *
  generalize w1 >>> b = w2 at *
  obtain ⟨c1, c2, c3⟩ := topShift_spec w2 (s := 8) (m := 8) rfl (by decide) b2
  generalize topShift w2 8 = c at *
  generalize w2 >>> c = w3 at *
  obtain ⟨d1, d2, d3⟩ := topShift_spec w3 (s := 4) (m := 4) rfl (by decide) c2
  generalize topShift w3 4 = d at *
  generalize w3 >>> d = w4 at *
  obtain ⟨e1, e2, e3⟩ := topShift_spec w4 (s := 2) (m := 2) rfl (by decide) d2
  generalize topShift w4 2 = e at *
  generalize w4 >>> e = w5 at *
  obtain ⟨f1, f2, f3⟩ := topShift_spec w5 (s := 1) (m := 1) rfl (by decide) e2
  generalize topShift w5 1 = f at *
  generalize w5 >>> f = w6 at *
  have hz : w6.toNat.log2 = 0 := by
    have : w6.toNat = 0 ∨ w6.toNat = 1 := by omega
    rcases this with h | h <;> rw [h] <;> decide
  apply UInt64.toNat_inj.mp
  show w.toNat.log2 = _
  simp only [UInt64.toNat_add]
  omega

/-- Word `i` of the table, for a word index. -/
@[inline] def readW (a : WordArray) (i : UInt64) : UInt64 :=
  a.getRecW 0 3 0 0 (by decide) (by decide) (by decide) (by decide) i

/-- The table with word `i` replaced, for a word index. -/
@[inline] def writeW (a : WordArray) (i v : UInt64) : WordArray :=
  a.setRecW 0 3 0 0 (by decide) (by decide) (by decide) (by decide) i v

theorem readW_eq (a : WordArray) (i : UInt64) : readW a i = a.get i.toNat := by
  unfold readW
  rw [WordArray.getRecW_eq]
  unfold WordArray.getRec
  congr 1
  simp

theorem writeW_eq (a : WordArray) (i v : UInt64) : writeW a i v = a.set i.toNat v := by
  unfold writeW
  rw [WordArray.setRecW_eq]
  unfold WordArray.setRec
  congr 1
  simp

/-- The bitmap word of domain `d` that holds priority `p`'s bit. -/
@[inline] def mapW (d p : Nat) : UInt64 :=
  (8192 : UInt64) + ((d.toUInt64 <<< (2 : UInt64) : UInt64) + p.toUInt64 >>> (6 : UInt64))

theorem toNat_mapW {d p : Nat} (hd : d < 16) (hp : p < 256) :
    (mapW d p).toNat = 8192 + d * 4 + p / 64 := by
  unfold mapW
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
    WordVec.toUInt64_toNat_of_lt (by omega), WordVec.toUInt64_toNat_of_lt (by omega)]
  have h2 : (2 : UInt64).toNat % 64 = 2 := by decide
  have h6 : (6 : UInt64).toNat % 64 = 6 := by decide
  have h8 : (8192 : UInt64).toNat = 8192 := by decide
  rw [h2, h6, h8, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem toNat_headW {d p : Nat} (hd : d < 16) (hp : p < 256) :
    (bucketW d p <<< 1).toNat = (d * 256 + p) * 2 ∧
      (bucketW d p <<< 1 + 1).toNat = (d * 256 + p) * 2 + 1 := by
  have h1 : (1 : UInt64).toNat % 64 = 1 := by decide
  have h : (bucketW d p <<< 1).toNat = (d * 256 + p) * 2 := by
    rw [UInt64.toNat_shiftLeft, toNat_bucketW hd hp, h1, Nat.shiftLeft_eq]; omega
  refine ⟨h, ?_⟩
  rw [UInt64.toNat_add, h, UInt64.toNat_one]; omega

end ReadyWords

namespace RunQueueEnds

/-- The first thread queued in domain `d` at priority `p`, 0 when none is. -/
noncomputable def first (e : RunQueueEnds) (d : DomainId) (p : Priority) : UInt64 :=
  e.headOf d.val p.val

/-- The last thread queued in domain `d` at priority `p`, 0 when none is. -/
noncomputable def last (e : RunQueueEnds) (d : DomainId) (p : Priority) : UInt64 :=
  e.tailOf d.val p.val

/-- The ends of the queue of domain `d` and priority `p` set, with its bit. -/
noncomputable def setQueue (e : RunQueueEnds) (d : DomainId) (p : Priority) (h t : UInt64) :
    RunQueueEnds :=
  e.setEnds d.val p.val h t

/-- The first thread at domain `d`'s highest queued priority, 0 when the domain has
none (`pickHead`). -/
noncomputable def pick (e : RunQueueEnds) (d : DomainId) : UInt64 := e.pickHead d.val

/-- `first`, one word read. -/
@[inline] def firstW (e : RunQueueEnds) (d : DomainId) (p : Priority) : UInt64 :=
  readW e.arr (bucketW d.val p.val <<< 1)

/-- `last`, one word read. -/
@[inline] def lastW (e : RunQueueEnds) (d : DomainId) (p : Priority) : UInt64 :=
  readW e.arr (bucketW d.val p.val <<< 1 + 1)

@[csimp] theorem first_eq_firstW : @first = @firstW := by
  funext e d p
  unfold first firstW headOf headAt
  rw [ite_eq_left ⟨d.val_lt, p.val_lt⟩, readW_eq, (toNat_headW d.val_lt p.val_lt).1]

@[csimp] theorem last_eq_lastW : @last = @lastW := by
  funext e d p
  unfold last lastW tailOf tailAt
  rw [ite_eq_left ⟨d.val_lt, p.val_lt⟩, readW_eq, (toNat_headW d.val_lt p.val_lt).2]

/-- The three word writes of `setQueue`. -/
@[inline] def setQueueWords (a : WordArray) (d : DomainId) (p : Priority) (h t : UInt64) : WordArray :=
  let i := bucketW d.val p.val <<< 1
  let m := mapW d.val p.val
  let w := readW a m
  writeW (writeW (writeW a i h) (i + 1) t) m (putBit w (p.val.toUInt64 &&& 63) (h != 0))

theorem setQueueWords_eq (e : RunQueueEnds) (d : DomainId) (p : Priority) (h t : UInt64) :
    setQueueWords e.arr d p h t = (e.setQueue d p h t).arr := by
  have hd := d.val_lt
  have hp := p.val_lt
  unfold setQueueWords setQueue setEnds setWords
  rw [dite_eq_left ⟨hd, hp⟩]
  dsimp only
  rw [writeW_eq, writeW_eq, writeW_eq, readW_eq, (toNat_headW hd hp).1, (toNat_headW hd hp).2,
    toNat_mapW hd hp]
  congr 2
  apply UInt64.toNat_inj.mp
  have hp' : p.val < 256 := hp
  rw [UInt64.toNat_and, WordVec.toUInt64_toNat_of_lt (by omega), WordVec.toUInt64_toNat_of_lt (by omega)]
  exact Nat.and_two_pow_sub_one_eq_mod p.val 6

/-- `setQueue`, three words written in place. -/
@[inline] def setQueueW (e : RunQueueEnds) (d : DomainId) (p : Priority) (h t : UInt64) : RunQueueEnds where
  arr := setQueueWords e.arr d p h t
  size_eq := by rw [setQueueWords_eq]; exact (e.setQueue d p h t).size_eq
  bits := by rw [setQueueWords_eq]; exact (e.setQueue d p h t).bits

@[csimp] theorem setQueue_eq_setQueueW : @setQueue = @setQueueW := by
  funext e d p h t
  exact ext (setQueueWords_eq e d p h t).symm

/-- `pick` as compiled: the domain's four bitmap words from the top down, the top
bit of the first that is not zero, and that queue's first thread. -/
def pickW (e : RunQueueEnds) (d : DomainId) : UInt64 :=
  let a := e.arr
  let i := (8192 : UInt64) + d.val.toUInt64 <<< 2
  let r := d.val.toUInt64 <<< 8
  let m3 := readW a (i + 3)
  if m3 ≠ 0 then readW a ((r + (192 + topBit m3)) <<< 1) else
  let m2 := readW a (i + 2)
  if m2 ≠ 0 then readW a ((r + (128 + topBit m2)) <<< 1) else
  let m1 := readW a (i + 1)
  if m1 ≠ 0 then readW a ((r + (64 + topBit m1)) <<< 1) else
  let m0 := readW a i
  if m0 ≠ 0 then readW a ((r + topBit m0) <<< 1) else 0

theorem readW_map (e : RunQueueEnds) (d : DomainId) {k : UInt64} {n : Nat} (hk : k.toNat = n)
    (hn : n < 4) : readW e.arr ((8192 : UInt64) + d.val.toUInt64 <<< 2 + k) = mapAt e.arr d.val n := by
  have hd : d.val < 16 := d.val_lt
  rw [readW_eq]
  unfold mapAt
  congr 1
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_shiftLeft, WordVec.toUInt64_toNat_of_lt (by omega), hk]
  have h2 : (2 : UInt64).toNat % 64 = 2 := by decide
  have h8 : (8192 : UInt64).toNat = 8192 := by decide
  rw [h2, h8, Nat.shiftLeft_eq]; omega

theorem readW_top (e : RunQueueEnds) (d : DomainId) {m b : UInt64} {n : Nat} (hm : m ≠ 0)
    (hb : b.toNat = n) (hn : n ≤ 192) :
    readW e.arr ((d.val.toUInt64 <<< 8 + (b + topBit m)) <<< 1) =
      e.headOf d.val (n + m.log2.toNat) := by
  have hd : d.val < 16 := d.val_lt
  have hl := (log2_testBit hm).1
  have h8 : (8 : UInt64).toNat % 64 = 8 := by decide
  have h1 : (1 : UInt64).toNat % 64 = 1 := by decide
  unfold headOf headAt
  rw [ite_eq_left ⟨hd, by omega⟩, readW_eq]
  congr 1
  show ((d.val.toUInt64 <<< 8 + (b + m.log2)) <<< 1).toNat = _
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_shiftLeft,
    WordVec.toUInt64_toNat_of_lt (by omega), hb, h8, h1, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

@[csimp] theorem pick_eq_pickW : @pick = @pickW := by
  funext e d
  have hd : d.val < 16 := d.val_lt
  have h0 := readW_map e d (k := 0) (n := 0) rfl (by decide)
  rw [UInt64.add_zero] at h0
  have t0 : ∀ {m : UInt64}, m ≠ 0 → readW e.arr ((d.val.toUInt64 <<< 8 + topBit m) <<< 1) =
      e.headOf d.val (m.log2.toNat) := fun {m} hm => by
    have := readW_top e d (b := 0) (n := 0) hm rfl (by decide)
    rwa [UInt64.zero_add, Nat.zero_add] at this
  unfold pick pickHead topOf pickW
  dsimp only
  rw [ite_eq_left hd, readW_map e d (k := 3) (n := 3) rfl (by decide),
    readW_map e d (k := 2) (n := 2) rfl (by decide),
    readW_map e d (k := 1) (n := 1) rfl (by decide), h0]
  by_cases h3 : mapAt e.arr d.val 3 ≠ 0
  · rw [ite_eq_left h3, ite_eq_left h3, readW_top e d h3 (n := 192) rfl (by decide)]
  rw [ite_eq_right h3, ite_eq_right h3]
  by_cases h2 : mapAt e.arr d.val 2 ≠ 0
  · rw [ite_eq_left h2, ite_eq_left h2, readW_top e d h2 (n := 128) rfl (by decide)]
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h1 : mapAt e.arr d.val 1 ≠ 0
  · rw [ite_eq_left h1, ite_eq_left h1, readW_top e d h1 (n := 64) rfl (by decide)]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases hLow : mapAt e.arr d.val 0 ≠ 0
  · rw [ite_eq_left hLow, ite_eq_left hLow, t0 hLow]
  · rw [ite_eq_right hLow, ite_eq_right hLow]; unfold headOf; rw [ite_eq_right (by omega)]

end RunQueueEnds
end SeLe4n.Kernel
