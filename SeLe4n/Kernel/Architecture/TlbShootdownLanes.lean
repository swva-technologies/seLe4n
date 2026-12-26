-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Model.WordArray
import SeLe4n.Kernel.Concurrency.Types
import SeLe4n.Kernel.Architecture.TlbInvalidation

/-!
# Shootdown lanes: the pending queues as words

The compiled form of the per-core pending-shootdown queues.  One **lane** per
(target, initiator) pair holds the invalidations that initiator still owes that
target: a count word and `laneSlots` slots of two words each (the operation's
tag and ASID, and its virtual address).  When a lane is full, the next posting
collapses it to one `vmalle1`: the initiator then owes the target a full flush,
which covers everything the lane held and the posting itself.

A lane has one writer, its initiator: the initiator's commit appends to it and
the initiator's catch-up empties it.  No entry ever moves between lanes, so the
order between initiators is not stored; the specification keeps it (the ghost
list in `TlbShootdownState`), and nothing that runs reads it: each round flushes
from the operands it publishes, and a TLB view's invalidations only remove
entries, so their order between initiators cannot change it.
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n
open SeLe4n.Kernel.Concurrency

/-- The slots in one lane: at most this many invalidations one initiator owes
one target before they collapse to a full flush. -/
def laneSlots : Nat := 4

/-- The words of one lane: its count and two words per slot. -/
def laneWords : Nat := 1 + 2 * laneSlots

/-- The words of every lane: one lane per (target, initiator) pair. -/
def laneTableWords : Nat := numCores * numCores * laneWords

/-- The pending entries one target can hold: one lane's worth per initiator. -/
def lanePendingCapacity : Nat := numCores * laneSlots

/-- Where the lane of target `t` and initiator `c` begins. -/
@[inline] def laneBase (t c : CoreId) : Nat := (t.val * numCores + c.val) * laneWords

theorem laneBase_add_lt (t c : CoreId) {k : Nat} (hk : k < laneWords) :
    laneBase t c + k < laneTableWords := by
  have ht := t.isLt
  have hc := c.isLt
  unfold laneBase laneTableWords
  have : t.val * numCores + c.val < numCores * numCores := by
    have : t.val * numCores + c.val < t.val * numCores + numCores := by omega
    calc t.val * numCores + c.val < (t.val + 1) * numCores := by rw [Nat.succ_mul]; exact this
      _ ≤ numCores * numCores := Nat.mul_le_mul_right _ ht
  calc (t.val * numCores + c.val) * laneWords + k
      < (t.val * numCores + c.val) * laneWords + laneWords := by omega
    _ = (t.val * numCores + c.val + 1) * laneWords := by rw [Nat.succ_mul]
    _ ≤ numCores * numCores * laneWords := Nat.mul_le_mul_right _ this

/-- An invalidation's first word: its tag above its ASID. -/
@[inline] def TlbInvalidation.headWord (op : TlbInvalidation) : UInt64 :=
  op.toOpTag.toUInt64 * 65536 + op.toAsid.toUInt64

/-- The invalidation a slot's two words name (the inverse of `headWord` and
`toVaddr`, `TlbInvalidation.ofWords_encode`). -/
@[inline] def TlbInvalidation.ofWords (h v : UInt64) : TlbInvalidation :=
  let tag := h / 65536
  let asid := (h % 65536).toUInt16
  if tag == 0 then .vmalle1
  else if tag == 1 then .vae1 asid v
  else if tag == 2 then .aside1 asid
  else .vale1 asid v

theorem TlbInvalidation.ofWords_encode (op : TlbInvalidation) :
    TlbInvalidation.ofWords op.headWord op.toVaddr = op := by
  have key : ∀ (t : UInt64) (a : UInt16), t.toNat < 4 →
      (t * 65536 + a.toUInt64) / 65536 = t ∧ ((t * 65536 + a.toUInt64) % 65536).toUInt16 = a := by
    intro t a ht
    have ha := a.toNat_lt
    have hsum : (t * 65536 + a.toUInt64).toNat = t.toNat * 65536 + a.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_mul, UInt16.toNat_toUInt64]
      have : t.toNat * (65536 : UInt64).toNat % 2 ^ 64 = t.toNat * 65536 := by
        show t.toNat * 65536 % 2 ^ 64 = _; omega
      rw [this]; omega
    constructor
    · apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_div, hsum]; show _ / 65536 = _; omega
    · apply UInt16.toNat_inj.mp
      rw [UInt64.toNat_toUInt16, UInt64.toNat_mod, hsum]; show _ % 65536 % _ = _; omega
  cases op with
  | vmalle1 =>
    rfl
  | vae1 a v =>
    obtain ⟨h1, h2⟩ := key ((1 : UInt32).toUInt64) a (by decide)
    simp only [TlbInvalidation.ofWords, TlbInvalidation.headWord, TlbInvalidation.toOpTag,
      TlbInvalidation.toAsid, TlbInvalidation.toVaddr, h1, h2]
    rfl
  | aside1 a =>
    obtain ⟨h1, h2⟩ := key ((2 : UInt32).toUInt64) a (by decide)
    simp only [TlbInvalidation.ofWords, TlbInvalidation.headWord, TlbInvalidation.toOpTag,
      TlbInvalidation.toAsid, h1, h2]
    rfl
  | vale1 a v =>
    obtain ⟨h1, h2⟩ := key ((3 : UInt32).toUInt64) a (by decide)
    simp only [TlbInvalidation.ofWords, TlbInvalidation.headWord, TlbInvalidation.toOpTag,
      TlbInvalidation.toAsid, TlbInvalidation.toVaddr, h1, h2]
    rfl


/-- Two lanes' words never meet: a word index names one lane and one offset. -/
theorem laneBase_add_inj {t c t' c' : CoreId} {k k' : Nat} (hk : k < laneWords)
    (hk' : k' < laneWords) (h : laneBase t c + k = laneBase t' c' + k') :
    t = t' ∧ c = c' ∧ k = k' := by
  have ht := t.isLt; have hc := c.isLt; have ht' := t'.isLt; have hc' := c'.isLt
  unfold laneBase laneWords laneSlots at *
  unfold numCores at *
  have hk2 : k = k' := by omega
  subst hk2
  have hi : t.val * 4 + c.val = t'.val * 4 + c'.val := by omega
  exact ⟨Fin.ext (by omega), Fin.ext (by omega), rfl⟩

/-- The lanes: every (target, initiator) pair's count and slots, in one word
vector written in place. -/
structure ShootdownLanes where
  words : WordVec laneTableWords

namespace ShootdownLanes

/-- Word `k` of the lane of target `t` and initiator `c`. -/
@[inline] def word (L : ShootdownLanes) (t c : CoreId) (k : Nat) (hk : k < laneWords) : UInt64 :=
  L.words.get ⟨laneBase t c + k, laneBase_add_lt t c hk⟩

/-- Write word `k` of the lane of target `t` and initiator `c`. -/
@[inline] def setWord (L : ShootdownLanes) (t c : CoreId) (k : Nat) (x : UInt64)
    (hk : k < laneWords) : ShootdownLanes :=
  ⟨L.words.set (laneBase t c + k) x (laneBase_add_lt t c hk)⟩

theorem word_setWord (L : ShootdownLanes) (t c t' c' : CoreId) (k k' : Nat) (x : UInt64)
    (hk : k < laneWords) (hk' : k' < laneWords) :
    (L.setWord t c k x hk).word t' c' k' hk' =
      if t' = t ∧ c' = c ∧ k' = k then x else L.word t' c' k' hk' := by
  unfold word setWord
  split
  · rename_i heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    exact WordVec.get_set_eq L.words ⟨laneBase t' c' + k', laneBase_add_lt t' c' hk⟩ x
  · rename_i hne
    exact WordVec.get_set_ne L.words ⟨laneBase t c + k, laneBase_add_lt t c hk⟩
      ⟨laneBase t' c' + k', laneBase_add_lt t' c' hk'⟩ x (fun heq => hne
        (laneBase_add_inj hk' hk (congrArg Fin.val heq).symm))

/-- The count word of a lane: how many of its slots hold an invalidation. -/
@[inline] def count (L : ShootdownLanes) (t c : CoreId) : UInt64 := L.word t c 0 (by decide)

theorem slotHead_lt {i : Nat} (hi : i < laneSlots) : 1 + 2 * i < laneWords := by
  unfold laneWords; omega

theorem slotAddr_lt {i : Nat} (hi : i < laneSlots) : 2 + 2 * i < laneWords := by
  unfold laneWords; omega

/-- The invalidation slot `i` of a lane holds. -/
@[inline] def slotOp (L : ShootdownLanes) (t c : CoreId) (i : Fin laneSlots) : TlbInvalidation :=
  TlbInvalidation.ofWords (L.word t c (1 + 2 * i.val) (slotHead_lt i.isLt))
    (L.word t c (2 + 2 * i.val) (slotAddr_lt i.isLt))

/-- **What a lane owes**: the invalidations initiator `c` has posted to target
`t` and not yet seen completed, in posting order.  The proof view of the lane. -/
noncomputable def view (L : ShootdownLanes) (t c : CoreId) : List TlbInvalidation :=
  ((List.finRange laneSlots).take (L.count t c).toNat).map (L.slotOp t c)

/-- The lane list after a posting: appended while there is room, else one full
flush in place of everything (the specification's per-initiator coalescing). -/
def pushOwed (l : List TlbInvalidation) (op : TlbInvalidation) : List TlbInvalidation :=
  if l.length < laneSlots then l ++ [op] else [.vmalle1]

/-- Write invalidation `op` into slot `i` of a lane. -/
@[inline] def setSlot (L : ShootdownLanes) (t c : CoreId) (i : Nat) (hi : i < laneSlots)
    (op : TlbInvalidation) : ShootdownLanes :=
  (L.setWord t c (1 + 2 * i) op.headWord (slotHead_lt hi)).setWord t c (2 + 2 * i) op.toVaddr
    (slotAddr_lt hi)

/-- **Post `op` from initiator `c` to target `t`**, in place: into the next free
slot, or, when the lane is full, as a full flush in its first slot. -/
@[inline] def enqueue (L : ShootdownLanes) (t c : CoreId) (op : TlbInvalidation) : ShootdownLanes :=
  let n := L.count t c
  if h : n < 4 then
    (L.setSlot t c n.toNat (show n.toNat < laneSlots from UInt64.lt_iff_toNat_lt.mp h) op).setWord t c 0
      (n + 1) (by decide)
  else
    (L.setSlot t c 0 (by decide) .vmalle1).setWord t c 0 1 (by decide)

/-- **Empty the lane** of target `t` and initiator `c`: the initiator saw its
round complete. -/
@[inline] def clear (L : ShootdownLanes) (t c : CoreId) : ShootdownLanes :=
  L.setWord t c 0 0 (by decide)

/-- A lane's view reads that lane's words alone. -/
theorem view_congr {L L' : ShootdownLanes} {t c : CoreId}
    (h : ∀ k (hk : k < laneWords), L'.word t c k hk = L.word t c k hk) :
    L'.view t c = L.view t c := by
  unfold view count slotOp
  simp only [h]

theorem word_setSlot (L : ShootdownLanes) (t c t' c' : CoreId) (i : Nat) (hi : i < laneSlots)
    (op : TlbInvalidation) (k : Nat) (hk : k < laneWords) :
    (L.setSlot t c i hi op).word t' c' k hk =
      if t' = t ∧ c' = c ∧ k = 1 + 2 * i then op.headWord
      else if t' = t ∧ c' = c ∧ k = 2 + 2 * i then op.toVaddr
      else L.word t' c' k hk := by
  unfold setSlot
  rw [word_setWord, word_setWord]
  by_cases h1 : t' = t ∧ c' = c ∧ k = 2 + 2 * i
  · simp [h1]
  · simp only [h1, ite_false]

/-- Posting to one lane leaves every other lane's words as they were. -/
theorem word_enqueue_of_ne (L : ShootdownLanes) {t c t' c' : CoreId} (op : TlbInvalidation)
    (hne : ¬(t' = t ∧ c' = c)) (k : Nat) (hk : k < laneWords) :
    (L.enqueue t c op).word t' c' k hk = L.word t' c' k hk := by
  have h' : ∀ k', ¬(t' = t ∧ c' = c ∧ k = k') := fun _ h => hne ⟨h.1, h.2.1⟩
  unfold enqueue; dsimp only
  split <;> (rw [word_setWord, word_setSlot]; simp only [h', ite_false])

/-- Emptying one lane leaves every other lane's words as they were. -/
theorem word_clear_of_ne (L : ShootdownLanes) {t c t' c' : CoreId}
    (hne : ¬(t' = t ∧ c' = c)) (k : Nat) (hk : k < laneWords) :
    (L.clear t c).word t' c' k hk = L.word t' c' k hk := by
  have h' : ¬(t' = t ∧ c' = c ∧ k = 0) := fun h => hne ⟨h.1, h.2.1⟩
  unfold clear; rw [word_setWord]; simp only [h', ite_false]

private theorem take_finRange_add_one {k m : Nat} (h : m < k) :
    (List.finRange k).take (m + 1) = (List.finRange k).take m ++ [⟨m, h⟩] := by
  rw [List.take_add_one]; simp [h]

private theorem lt_of_mem_take_finRange {k m : Nat} {x : Fin k}
    (hx : x ∈ (List.finRange k).take m) : x.val < m := by
  rw [List.mem_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  simp at hi ⊢; omega

theorem length_view (L : ShootdownLanes) (t c : CoreId) :
    (L.view t c).length = min (L.count t c).toNat laneSlots := by
  unfold view; simp [Nat.min_comm]

/-- **An emptied lane owes nothing**, and the others are as they were. -/
theorem view_clear (L : ShootdownLanes) (t c t' c' : CoreId) :
    (L.clear t c).view t' c' = if t' = t ∧ c' = c then [] else L.view t' c' := by
  split
  · rename_i h; obtain ⟨rfl, rfl⟩ := h
    unfold view count clear; rw [word_setWord]; simp
  · rename_i h; exact view_congr (word_clear_of_ne L h)

/-- **A posting appends to its lane** while the lane has room, and replaces the
lane with one full flush when it has none; the other lanes are as they were. -/
theorem view_enqueue (L : ShootdownLanes) (t c t' c' : CoreId) (op : TlbInvalidation) :
    (L.enqueue t c op).view t' c' =
      if t' = t ∧ c' = c then pushOwed (L.view t c) op else L.view t' c' := by
  split
  · rename_i h; obtain ⟨rfl, rfl⟩ := h
    unfold pushOwed; rw [length_view]
    unfold enqueue; dsimp only
    split
    · rename_i hn
      have hn' : (L.count t' c').toNat < 4 := UInt64.lt_iff_toNat_lt.mp hn
      have hc : ((L.count t' c') + 1).toNat = (L.count t' c').toNat + 1 := by
        rw [UInt64.toNat_add]; simp; omega
      simp only [show min (L.count t' c').toNat laneSlots < laneSlots by unfold laneSlots; omega, ite_true]
      unfold view
      have hcount : ((L.setSlot t' c' (L.count t' c').toNat
          (show (L.count t' c').toNat < laneSlots from hn') op).setWord t' c' 0
          (L.count t' c' + 1) (by decide)).count t' c' = L.count t' c' + 1 := by
        unfold count; rw [word_setWord]; simp
      rw [hcount, hc, take_finRange_add_one (show (L.count t' c').toNat < laneSlots from hn'),
        List.map_append]
      congr 1
      · apply List.map_congr_left
        intro x hx
        have := lt_of_mem_take_finRange hx
        unfold slotOp
        rw [word_setWord, word_setWord, word_setSlot, word_setSlot]
        have e1 : ¬(1 + 2 * x.val = 0) := by omega
        have e2 : ¬(2 + 2 * x.val = 0) := by omega
        have e3 : ¬(1 + 2 * x.val = 1 + 2 * (L.count t' c').toNat) := by omega
        have e4 : ¬(1 + 2 * x.val = 2 + 2 * (L.count t' c').toNat) := by omega
        have e5 : ¬(2 + 2 * x.val = 1 + 2 * (L.count t' c').toNat) := by omega
        have e6 : ¬(2 + 2 * x.val = 2 + 2 * (L.count t' c').toNat) := by omega
        simp only [e1, e2, e3, e4, e5, e6, and_false, ite_false]
      · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
        unfold slotOp
        rw [word_setWord, word_setWord, word_setSlot, word_setSlot]
        simp only [true_and]
        have e4 : ¬(1 + 2 * (L.count t' c').toNat = 2 + 2 * (L.count t' c').toNat) := by omega
        simp only [show ¬(1 + 2 * (L.count t' c').toNat = 0) by omega,
          show ¬(2 + 2 * (L.count t' c').toNat = 0) by omega,
          show ¬(2 + 2 * (L.count t' c').toNat = 1 + 2 * (L.count t' c').toNat) by omega,
          ite_false, ite_true]
        exact TlbInvalidation.ofWords_encode op
    · rename_i hn
      have hn' : ¬(L.count t' c').toNat < 4 := fun h => hn (UInt64.lt_iff_toNat_lt.mpr h)
      simp only [show ¬min (L.count t' c').toNat laneSlots < laneSlots by unfold laneSlots; omega, ite_false]
      unfold view
      have hcount : ((L.setSlot t' c' 0 (by decide) .vmalle1).setWord t' c' 0 1 (by decide)).count
          t' c' = 1 := by
        unfold count; rw [word_setWord]; simp
      rw [hcount]
      show [_] = _
      simp only [List.cons.injEq, and_true]
      unfold slotOp
      rw [word_setWord, word_setWord, word_setSlot, word_setSlot]
      simp only [true_and, show ¬((1 : Nat) + 2 * 0 = 0) by omega,
        show ¬((2 : Nat) + 2 * 0 = 0) by omega, show ¬((2 : Nat) + 2 * 0 = 1 + 2 * 0) by omega,
        ite_false, ite_true]
      exact TlbInvalidation.ofWords_encode _
  · rename_i h; exact view_congr (word_enqueue_of_ne L op h)

end ShootdownLanes

end SeLe4n.Kernel.Architecture
