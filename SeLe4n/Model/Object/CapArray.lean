-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Model.Object.CapWords

/-!
# The capabilities of a CNode as one word array

`CapArray n` holds `n` slots of eight words each (`Capability.head` and the
words after it) in one `WordArray`.  Its theorems are stated over the slots it
decodes to (`CapArray.view`), an array of optional capabilities: every operation
writes the view as the array operation of the same name does, and two word
arrays with the same view are equal (`CapArray.ext_view`), because an empty slot
is held as zeros and a full one as exactly its capability's words (`canon`).
-/

namespace SeLe4n.Model

open SeLe4n (Slot)

/-- Word `k` of a slot holding `o`: zero for an empty slot. -/
def capSlotWord (o : Option Capability) (k : Nat) : UInt64 :=
  match o with
  | none => 0
  | some c =>
    match k with
    | 0 => c.head
    | 1 => c.targetWord
    | 2 => c.badgeWord.word
    | 3 => c.mapVaddr.word
    | 4 => c.mapEpoch
    | 5 => c.freeIndexWord
    | 6 => c.cnodeGuard
    | _ => 0

@[simp] theorem capSlotWord_none (k : Nat) : capSlotWord none k = 0 := rfl

/-- **A slot is read back from its words.** -/
theorem ofSlotWords_capSlotWord (o : Option Capability) :
    Capability.ofSlotWords (capSlotWord o 0) (capSlotWord o 1) (capSlotWord o 2) (capSlotWord o 3)
      (capSlotWord o 4) (capSlotWord o 5) (capSlotWord o 6) = o := by
  cases o with
  | none => rfl
  | some c => exact Capability.ofSlotWords_words c

/-- The capability in slot `i` of a word array: nothing past its end. -/
def capAt (a : WordArray) (i : Nat) : Option Capability :=
  Capability.ofSlotWords (a.get (8 * i)) (a.get (8 * i + 1)) (a.get (8 * i + 2))
    (a.get (8 * i + 3)) (a.get (8 * i + 4)) (a.get (8 * i + 5)) (a.get (8 * i + 6))

/-- The slot a byte list starts with, read word by word. -/
noncomputable def capOfBytes (l : List UInt8) : Option Capability :=
  Capability.ofSlotWords (WordArray.headOf l) (WordArray.headOf (l.drop 8))
    (WordArray.headOf (l.drop 16)) (WordArray.headOf (l.drop 24)) (WordArray.headOf (l.drop 32))
    (WordArray.headOf (l.drop 40)) (WordArray.headOf (l.drop 48))

theorem capAt_eq_capOfBytes (a : WordArray) (i : Nat) :
    capAt a i = capOfBytes (a.bytes.data.toList.drop (64 * i)) := by
  simp only [capAt, capOfBytes, WordArray.get_eq_headOf, List.drop_drop, Nat.mul_add,
    ← Nat.mul_assoc, Nat.reduceMul]

/-- The first `n` slots of a byte list, 64 bytes each, in one pass over it: the
boot configurations' proofs evaluate a CNode's slots through this. -/
noncomputable def capsOfBytes : Nat → List UInt8 → List (Option Capability)
  | 0, _ => []
  | n + 1, l => capOfBytes l :: capsOfBytes n (l.drop 64)

@[simp] theorem length_capsOfBytes (n : Nat) (l : List UInt8) : (capsOfBytes n l).length = n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => simp [capsOfBytes, ih]

theorem getElem_capsOfBytes (n : Nat) (l : List UInt8) (i : Nat)
    (h : i < (capsOfBytes n l).length) : (capsOfBytes n l)[i] = capOfBytes (l.drop (64 * i)) := by
  induction n generalizing l i with
  | zero => simp at h
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have h' : i < (capsOfBytes n (l.drop 64)).length := by simpa using h
      simp only [capsOfBytes, List.getElem_cons_succ]
      rw [ih _ _ h', List.drop_drop]
      congr 2; omega

/-- A slot's 64 bytes: its eight words. -/
noncomputable def slotBytes (o : Option Capability) : List UInt8 :=
  WordArray.wordBytes (capSlotWord o 0) ++ (WordArray.wordBytes (capSlotWord o 1) ++
    (WordArray.wordBytes (capSlotWord o 2) ++ (WordArray.wordBytes (capSlotWord o 3) ++
      (WordArray.wordBytes (capSlotWord o 4) ++ (WordArray.wordBytes (capSlotWord o 5) ++
        (WordArray.wordBytes (capSlotWord o 6) ++ WordArray.wordBytes (capSlotWord o 7)))))))

theorem length_slotBytes (o : Option Capability) : (slotBytes o).length = 64 := rfl

/-- The bytes of a list of slots. -/
noncomputable def slotsBytes : List (Option Capability) → List UInt8
  | [] => []
  | o :: t => slotBytes o ++ slotsBytes t

theorem length_slotsBytes (l : List (Option Capability)) :
    (slotsBytes l).length = 64 * l.length := by
  induction l with
  | nil => rfl
  | cons o t ih => simp only [slotsBytes, List.length_append, length_slotBytes, ih,
      List.length_cons]; omega

theorem drop_slotsBytes (l : List (Option Capability)) (i : Nat) (h : i < l.length) :
    (slotsBytes l).drop (64 * i) = slotBytes l[i] ++ slotsBytes (l.drop (i + 1)) := by
  induction l generalizing i with
  | nil => simp at h
  | cons o t ih =>
    cases i with
    | zero => simp [slotsBytes]
    | succ i =>
      have e : 64 * (i + 1) = (slotBytes o).length + 64 * i := by rw [length_slotBytes]; omega
      rw [slotsBytes, e, List.drop_length_add_append, ih i (by simpa using h)]
      simp

/-- Word `k` of a slot's bytes. -/
theorem headOf_slotBytes (o : Option Capability) (r : List UInt8) {k : Nat} (hk : k < 8) :
    WordArray.headOf ((slotBytes o ++ r).drop (8 * k)) = capSlotWord o k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact WordArray.ofBytes_bytes _

/-- **`n` capability slots as words.** -/
structure CapArray (n : Nat) where
  words : WordArray
  size_eq : words.bytes.size = 8 * (8 * n)
  /-- Every slot holds exactly the words of the capability it decodes to. -/
  canon : ∀ i, i < n → ∀ k, k < 8 → words.get (8 * i + k) = capSlotWord (capAt words i) k

namespace CapArray

variable {n : Nat}

/-- **The slots, decoded**: the view the theorems read. -/
noncomputable def view (a : CapArray n) : Array (Option Capability) :=
  ⟨capsOfBytes n a.words.bytes.data.toList⟩

/-- `view` as compiled, for the boot checks and the suites,
which walk a whole CNode off the syscall path. -/
def viewImpl (a : CapArray n) : Array (Option Capability) :=
  Array.ofFn (n := n) fun i => capAt a.words i

@[simp] theorem size_view (a : CapArray n) : a.view.size = n := length_capsOfBytes _ _

@[simp] theorem getElem_view (a : CapArray n) (i : Nat) (h : i < a.view.size) :
    a.view[i] = capAt a.words i := by
  rw [capAt_eq_capOfBytes]
  exact getElem_capsOfBytes n _ i (by simpa using h)

@[csimp] theorem view_eq_impl : @view = @viewImpl := by
  funext n a
  apply Array.ext
  · simp [viewImpl]
  · intro i h1 h2; rw [getElem_view]; simp [viewImpl]

/-- **Two capability arrays with the same slots are equal.** -/
theorem ext_view {a b : CapArray n} (h : a.view = b.view) : a = b := by
  have hw : a.words = b.words := by
    apply WordArray.ext_words a.size_eq b.size_eq
    intro j hj
    have hi : j / 8 < n := by omega
    have e : capAt a.words (j / 8) = capAt b.words (j / 8) := by
      have := congrArg (fun v => v[j / 8]?) h
      simpa [hi] using this
    have ha := a.canon (j / 8) hi (j % 8) (Nat.mod_lt _ (by decide))
    have hb := b.canon (j / 8) hi (j % 8) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod] at ha hb
    rw [ha, hb, e]
  cases a; cases b; cases hw; rfl

end CapArray

/-- Slot `i` of a word array given the words of `o`, its unused word left. -/
def putCapAt (a : WordArray) (i : Nat) (o : Option Capability) : WordArray :=
  ((((((a.set (8 * i) (capSlotWord o 0)).set (8 * i + 1) (capSlotWord o 1)).set (8 * i + 2)
    (capSlotWord o 2)).set (8 * i + 3) (capSlotWord o 3)).set (8 * i + 4)
    (capSlotWord o 4)).set (8 * i + 5) (capSlotWord o 5)).set (8 * i + 6) (capSlotWord o 6)

@[simp] theorem putCapAt_size (a : WordArray) (i : Nat) (o : Option Capability) :
    (putCapAt a i o).bytes.size = a.bytes.size := by simp [putCapAt]

theorem putCapAt_get_other (a : WordArray) (i : Nat) (o : Option Capability) {j : Nat}
    (h : j < 8 * i ∨ 8 * i + 7 ≤ j) : (putCapAt a i o).get j = a.get j := by
  unfold putCapAt
  simp (disch := omega) only [WordArray.get_set_ne]

theorem putCapAt_get_self (a : WordArray) (i : Nat) (o : Option Capability)
    (h : 8 * i + 8 ≤ a.size) {k : Nat} (hk : k < 7) :
    (putCapAt a i o).get (8 * i + k) = capSlotWord o k := by
  unfold putCapAt
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := ((try simp only [WordArray.size_set]); omega)) only
      [Nat.add_zero, WordArray.get_set_ne, WordArray.get_set_self]

theorem capAt_putCapAt_self (a : WordArray) (i : Nat) (o : Option Capability)
    (h : 8 * i + 8 ≤ a.size) : capAt (putCapAt a i o) i = o := by
  have g := fun {k : Nat} (hk : k < 7) => putCapAt_get_self a i o h hk
  have g0 := g (k := 0) (by decide)
  rw [Nat.add_zero] at g0
  unfold capAt
  rw [g0, g (by decide), g (by decide), g (by decide), g (by decide), g (by decide),
    g (by decide)]
  exact ofSlotWords_capSlotWord o

theorem capAt_putCapAt_ne (a : WordArray) {i j : Nat} (o : Option Capability) (h : i ≠ j) :
    capAt (putCapAt a i o) j = capAt a j := by
  unfold capAt
  simp (disch := omega) only [putCapAt_get_other]

namespace CapArray

variable {n : Nat}

/-- Slot `i` set to `o`; nothing past the end (the specification). -/
def put (a : CapArray n) (i : Nat) (o : Option Capability) : CapArray n where
  words := if i < n then putCapAt a.words i o else a.words
  size_eq := by split <;> simp [a.size_eq]
  canon := by
    intro j hj k hk
    by_cases hi : i < n
    · have hSize : 8 * i + 8 ≤ a.words.size := by
        have := a.size_eq
        unfold WordArray.size
        omega
      simp only [ite_eq_left hi]
      by_cases hij : i = j
      · subst hij
        rw [capAt_putCapAt_self _ _ _ hSize]
        by_cases h7 : k < 7
        · exact putCapAt_get_self _ _ _ hSize h7
        · have : k = 7 := by omega
          subst this
          rw [putCapAt_get_other _ _ _ (.inr (Nat.le_refl _)), a.canon i hi 7 (by decide)]
          cases o <;> cases capAt a.words i <;> rfl
      · rw [capAt_putCapAt_ne _ _ hij, putCapAt_get_other _ _ _ (by omega)]
        exact a.canon j hj k hk
    · simp only [ite_eq_right hi]
      exact a.canon j hj k hk

/-- **A write to the words is the same write to the view.** -/
@[simp] theorem view_put (a : CapArray n) (i : Nat) (o : Option Capability) :
    (a.put i o).view = a.view.setIfInBounds i o := by
  apply Array.ext
  · simp
  · intro j h1 h2
    have hj : j < n := by simpa using h1
    have hv : j < a.view.size := by simpa using hj
    rw [getElem_view, Array.getElem_setIfInBounds hv, getElem_view]
    simp only [put]
    by_cases hi : i < n
    · have hSize : 8 * i + 8 ≤ a.words.size := by
        have := a.size_eq
        unfold WordArray.size
        omega
      rw [ite_eq_left hi]
      by_cases hij : i = j
      · subst hij; rw [capAt_putCapAt_self _ _ _ hSize, ite_eq_left rfl]
      · rw [capAt_putCapAt_ne _ _ hij, ite_eq_right hij]
    · rw [ite_eq_right hi, ite_eq_right (by omega)]

/-- Every slot array fits the machine's address space: its words are a
`WordArray`, whose bytes do. -/
theorem fits (a : CapArray n) : 8 * (8 * n) < USize.size := a.size_eq ▸ a.words.size_lt

/-- `n` empty slots, for a slot count whose words fit the address space. -/
def empty (n : Nat) (h : 8 * (8 * n) < USize.size) : CapArray n where
  words := WordArray.zeros (8 * n) h
  size_eq := by simp
  canon := by
    intro i _ k _
    simp [capAt]

@[simp] theorem view_empty (n : Nat) (h) : (empty n h).view = Array.replicate n none := by
  apply Array.ext
  · simp
  · intro j h1 h2
    simp [empty, capAt]

/-- The empty slots over words already known to be zeros: a carve computes its
byte count as a shift (`WordArray.zerosW`). -/
def ofZeros (words : WordArray) (hz : 8 * (8 * n) < USize.size)
    (h : words = WordArray.zeros (8 * n) hz) : CapArray n where
  words := words
  size_eq := by rw [h]; exact (empty n hz).size_eq
  canon := by rw [h]; exact (empty n hz).canon

theorem ofZeros_eq (words : WordArray) (hz : 8 * (8 * n) < USize.size)
    (h : words = WordArray.zeros (8 * n) hz) :
    ofZeros words hz h = empty n hz := by subst h; rfl

/-- Slot `i` rewritten by `f`; nothing past the end (the specification). -/
noncomputable def modify (a : CapArray n) (i : Nat) (f : Option Capability → Option Capability) : CapArray n :=
  a.put i (f (capAt a.words i))

@[simp] theorem view_modify (a : CapArray n) (i : Nat)
    (f : Option Capability → Option Capability) : (a.modify i f).view = a.view.modify i f := by
  unfold modify
  rw [view_put]
  apply Array.ext
  · simp
  · intro j h1 h2
    have hj : j < a.view.size := by simpa using h1
    rw [Array.getElem_setIfInBounds hj, Array.getElem_modify]
    split
    · next e => subst e; rw [getElem_view]
    · rfl

end CapArray

/-! ### Slots read and written in place -/

/-- Word `k` of slot `s`, read in place (`slotWordAt_eq`). -/
@[inline] def slotWordAt (a : WordArray) (s : Slot) (k : Nat) (kw : UInt64)
    (hkw : kw.toNat = 8 * k) (hk : k < 8) : UInt64 :=
  a.getRecW 3 6 kw k (by decide) (by decide) hkw hk s.word

theorem slotWordAt_eq (a : WordArray) (s : Slot) (k : Nat) (kw : UInt64)
    (hkw : kw.toNat = 8 * k) (hk : k < 8) :
    slotWordAt a s k kw hkw hk = a.get (8 * s.toNat + k) := by
  unfold slotWordAt
  rw [WordArray.getRecW_eq, WordArray.getRec, Nat.mul_comm]
  rfl

/-- Word `k` of slot `s` written in place (`setSlotWordAt_eq`). -/
@[inline] def setSlotWordAt (a : WordArray) (s : Slot) (k : Nat) (kw : UInt64)
    (hkw : kw.toNat = 8 * k) (hk : k < 8) (v : UInt64) : WordArray :=
  a.setRecW 3 6 kw k (by decide) (by decide) hkw hk s.word v

theorem setSlotWordAt_eq (a : WordArray) (s : Slot) (k : Nat) (kw : UInt64)
    (hkw : kw.toNat = 8 * k) (hk : k < 8) (v : UInt64) :
    setSlotWordAt a s k kw hkw hk v = a.set (8 * s.toNat + k) v := by
  unfold setSlotWordAt
  rw [WordArray.setRecW_eq, WordArray.setRec, Nat.mul_comm]
  rfl

/-- Slot `s` decoded from its words, each read in place. -/
@[inline] def capAtSlot (a : WordArray) (s : Slot) : Option Capability :=
  Capability.ofSlotWords (slotWordAt a s 0 0 rfl (by decide)) (slotWordAt a s 1 8 rfl (by decide))
    (slotWordAt a s 2 16 rfl (by decide)) (slotWordAt a s 3 24 rfl (by decide))
    (slotWordAt a s 4 32 rfl (by decide)) (slotWordAt a s 5 40 rfl (by decide))
    (slotWordAt a s 6 48 rfl (by decide))

theorem capAtSlot_eq (a : WordArray) (s : Slot) : capAtSlot a s = capAt a s.toNat := by
  simp only [capAtSlot, slotWordAt_eq, capAt, Nat.add_zero]

/-- Slot `s` given seven words, each written in place. -/
@[inline] def putWordsAt (a : WordArray) (s : Slot) (w0 w1 w2 w3 w4 w5 w6 : UInt64) : WordArray :=
  let a := setSlotWordAt a s 0 0 rfl (by decide) w0
  let a := setSlotWordAt a s 1 8 rfl (by decide) w1
  let a := setSlotWordAt a s 2 16 rfl (by decide) w2
  let a := setSlotWordAt a s 3 24 rfl (by decide) w3
  let a := setSlotWordAt a s 4 32 rfl (by decide) w4
  let a := setSlotWordAt a s 5 40 rfl (by decide) w5
  setSlotWordAt a s 6 48 rfl (by decide) w6

theorem putWordsAt_eq (a : WordArray) (s : Slot) (o : Option Capability) :
    putWordsAt a s (capSlotWord o 0) (capSlotWord o 1) (capSlotWord o 2) (capSlotWord o 3)
      (capSlotWord o 4) (capSlotWord o 5) (capSlotWord o 6) = putCapAt a s.toNat o := by
  simp only [putWordsAt, setSlotWordAt_eq, putCapAt, Nat.add_zero]

/-- `putWordsAt` for a slot below `m`; nothing at or past it.  Out of line, so
the record that holds the slots is rewritten on one path and keeps its cell. -/
@[noinline] def putWordsBelow (a : WordArray) (m : UInt64) (s : Slot)
    (w0 w1 w2 w3 w4 w5 w6 : UInt64) : WordArray :=
  if s.word < m then putWordsAt a s w0 w1 w2 w3 w4 w5 w6 else a

/-- The seven words are those of a slot holding `o`. -/
def SlotWordsOf (o : Option Capability) (w0 w1 w2 w3 w4 w5 w6 : UInt64) : Prop :=
  w0 = capSlotWord o 0 ∧ w1 = capSlotWord o 1 ∧ w2 = capSlotWord o 2 ∧ w3 = capSlotWord o 3 ∧
    w4 = capSlotWord o 4 ∧ w5 = capSlotWord o 5 ∧ w6 = capSlotWord o 6

theorem Capability.slotWordsOf (c : Capability) :
    SlotWordsOf (some c) c.head c.targetWord c.badgeWord.word c.mapVaddr.word c.mapEpoch
      c.freeIndexWord c.cnodeGuard :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem slotWordsOf_none : SlotWordsOf none 0 0 0 0 0 0 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace CapArray

variable {n : Nat}

/-- `put` at a slot in range, compiled: seven word stores in place.  The words
are some slot's (`hw`), so no capability is built to pass them. -/
@[inline] def putWords (a : CapArray n) (s : Slot) (w0 w1 w2 w3 w4 w5 w6 : UInt64)
    (hs : s.toNat < n) (hw : ∃ o, SlotWordsOf o w0 w1 w2 w3 w4 w5 w6) : CapArray n where
  words := putWordsAt a.words s w0 w1 w2 w3 w4 w5 w6
  size_eq := by
    obtain ⟨o, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hw
    rw [putWordsAt_eq, putCapAt_size, a.size_eq]
  canon := by
    obtain ⟨o, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hw
    have := (a.put s.toNat o).canon
    simpa only [putWordsAt_eq, put, ite_eq_left hs] using this

theorem putWords_eq (a : CapArray n) (s : Slot) (w0 w1 w2 w3 w4 w5 w6 : UInt64)
    (hs : s.toNat < n) (hw : ∃ o, SlotWordsOf o w0 w1 w2 w3 w4 w5 w6) {o : Option Capability}
    (h : SlotWordsOf o w0 w1 w2 w3 w4 w5 w6) :
    a.putWords s w0 w1 w2 w3 w4 w5 w6 hs hw = a.put s.toNat o := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  simp only [putWords, putWordsAt_eq, put, ite_eq_left hs]

theorem put_of_le (a : CapArray n) {i : Nat} (h : n ≤ i) (o : Option Capability) :
    a.put i o = a := by
  have : ¬ i < n := by omega
  cases a; simp only [put, ite_eq_right this]

theorem le_slot_of_not_lt {m : UInt64} (hm : m.toNat = n) {s : Slot} (h : ¬ s.word < m) :
    n ≤ s.toNat := by
  rw [UInt64.lt_iff_toNat_lt, hm] at h; exact Nat.le_of_not_lt h

theorem putWordsBelow_eq_put (a : CapArray n) {m : UInt64} (hm : m.toNat = n) (s : Slot)
    {w0 w1 w2 w3 w4 w5 w6 : UInt64} {o : Option Capability}
    (h : SlotWordsOf o w0 w1 w2 w3 w4 w5 w6) :
    putWordsBelow a.words m s w0 w1 w2 w3 w4 w5 w6 = (a.put s.toNat o).words := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  unfold putWordsBelow
  split
  · next h =>
    have hs : s.toNat < n := by rw [← hm]; exact UInt64.lt_iff_toNat_lt.mp h
    simp only [putWordsAt_eq, put, ite_eq_left hs]
  · next h => rw [a.put_of_le (le_slot_of_not_lt hm h)]

/-- `put` compiled for a record that holds the slots: the bounds test and the
seven stores in one call (`putWordsBelow`), nothing past the end.  `m` is the
slot count as the word the slot is compared with. -/
@[inline] def putWordsIn (a : CapArray n) (m : UInt64) (hm : m.toNat = n) (s : Slot)
    (w0 w1 w2 w3 w4 w5 w6 : UInt64) (hw : ∃ o, SlotWordsOf o w0 w1 w2 w3 w4 w5 w6) :
    CapArray n where
  words := putWordsBelow a.words m s w0 w1 w2 w3 w4 w5 w6
  size_eq := by
    obtain ⟨o, h⟩ := hw
    rw [putWordsBelow_eq_put a hm s h]; exact (a.put s.toNat o).size_eq
  canon := by
    obtain ⟨o, h⟩ := hw
    rw [putWordsBelow_eq_put a hm s h]; exact (a.put s.toNat o).canon

theorem putWordsIn_eq (a : CapArray n) (m : UInt64) (hm : m.toNat = n) (s : Slot)
    (w0 w1 w2 w3 w4 w5 w6 : UInt64) (hw : ∃ o, SlotWordsOf o w0 w1 w2 w3 w4 w5 w6)
    {o : Option Capability} (h : SlotWordsOf o w0 w1 w2 w3 w4 w5 w6) :
    a.putWordsIn m hm s w0 w1 w2 w3 w4 w5 w6 hw = a.put s.toNat o := by
  simp only [putWordsIn, putWordsBelow_eq_put a hm s h]

/-- Slot `s` filled with `cap`, in place; nothing past the end. -/
@[inline] def putSlot (a : CapArray n) (m : UInt64) (hm : m.toNat = n) (s : Slot)
    (cap : Capability) : CapArray n :=
  a.putWordsIn m hm s cap.head cap.targetWord cap.badgeWord.word cap.mapVaddr.word cap.mapEpoch
    cap.freeIndexWord cap.cnodeGuard ⟨some cap, cap.slotWordsOf⟩

/-- Slot `s` emptied, in place: its words zeroed; nothing past the end. -/
@[inline] def clearSlot (a : CapArray n) (m : UInt64) (hm : m.toNat = n) (s : Slot) : CapArray n :=
  a.putWordsIn m hm s 0 0 0 0 0 0 0 ⟨none, slotWordsOf_none⟩

theorem putSlot_eq (a : CapArray n) (m : UInt64) (hm : m.toNat = n) (s : Slot) (cap : Capability) :
    a.putSlot m hm s cap = a.put s.toNat (some cap) :=
  a.putWordsIn_eq m hm s _ _ _ _ _ _ _ _ cap.slotWordsOf

theorem clearSlot_eq (a : CapArray n) (m : UInt64) (hm : m.toNat = n) (s : Slot) :
    a.clearSlot m hm s = a.put s.toNat none :=
  a.putWordsIn_eq m hm s _ _ _ _ _ _ _ _ slotWordsOf_none

end CapArray

/-- A slot holds no capability exactly when its head word is zero. -/
theorem capAt_eq_none_iff (a : WordArray) (i : Nat) : capAt a i = none ↔ a.get (8 * i) = 0 := by
  unfold capAt Capability.ofSlotWords
  split <;> simp_all

/-- A word array that holds `o`'s words in slot `i` and `a`'s everywhere else is
`putCapAt`'s. -/
theorem eq_putCapAt {a b : WordArray} {n i : Nat} {o : Option Capability}
    (ha : a.bytes.size = 8 * (8 * n)) (hb : b.bytes.size = a.bytes.size) (hi : i < n)
    (hSelf : ∀ k, k < 7 → b.get (8 * i + k) = capSlotWord o k)
    (hOther : ∀ j, (j < 8 * i ∨ 8 * i + 7 ≤ j) → b.get j = a.get j) : b = putCapAt a i o := by
  apply WordArray.ext_words (n := 8 * n) (hb.trans ha) (by rw [putCapAt_size, ha])
  intro j _
  by_cases h : j < 8 * i ∨ 8 * i + 7 ≤ j
  · rw [hOther j h, putCapAt_get_other _ _ _ h]
  · have hk : j - 8 * i < 7 := by omega
    have e : j = 8 * i + (j - 8 * i) := by omega
    have hSize : 8 * i + 8 ≤ a.size := by unfold WordArray.size; omega
    rw [e, hSelf _ hk, putCapAt_get_self _ _ _ hSize hk]

/-! ### One slot's record, free index or occupancy in place -/

/-- The head word with its mapping flag and ASID replaced; the other fields as
they were. -/
@[inline] def Capability.headWithMapping (h : UInt64) (mapped : Bool) (asid : UInt16) : UInt64 :=
  headWord (headTag h) (headRights h) (headGuardSize h) (headBadged h) mapped asid

theorem Capability.headWithMapping_head (c : Capability) (mapped : Bool) (asid : UInt16) :
    headWithMapping c.head mapped asid =
      headWord c.targetTag c.rights.word c.cnodeGuardSize c.badged mapped asid := by
  have hT := c.targetTag_toNat_lt
  unfold headWithMapping head
  rw [headTag_headWord hT, headRights_headWord hT, headGuardSize_headWord hT,
    headBadged_headWord hT]

/-- The slot's capability with its mapping words replaced, an empty slot left. -/
noncomputable def capWithMappingWords (mapped : Bool) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (epoch : UInt64) : Option Capability → Option Capability
  | some c => some { c with mapAsid := asid, mapVaddr := vaddr, mapEpoch := epoch, mapped := mapped }
  | none => none

/-- The slot's capability with free index word `w`, an empty slot left. -/
noncomputable def capWithFreeWord (w : UInt64) : Option Capability → Option Capability
  | some c => some { c with freeIndexWord := w }
  | none => none

/-- Slot `s`'s mapping words written in place: the head's flag and ASID, the
address and the epoch.  An empty slot is left as it is. -/
@[noinline] def setMappingWordsAt (a : WordArray) (s : Slot) (mapped : Bool) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (epoch : UInt64) : WordArray :=
  let h := slotWordAt a s 0 0 rfl (by decide)
  if h = 0 then a
  else
    let a := setSlotWordAt a s 0 0 rfl (by decide) (Capability.headWithMapping h mapped asid.word)
    let a := setSlotWordAt a s 3 24 rfl (by decide) vaddr.word
    setSlotWordAt a s 4 32 rfl (by decide) epoch

/-- Slot `s`'s free index word written in place; an empty slot is left as it
is. -/
@[noinline] def setFreeWordAt (a : WordArray) (s : Slot) (w : UInt64) : WordArray :=
  if slotWordAt a s 0 0 rfl (by decide) = 0 then a
  else setSlotWordAt a s 5 40 rfl (by decide) w

/-- Whether slot `s` holds a capability: its head word is not zero. -/
@[inline] def slotOccupiedW (a : WordArray) (s : Slot) : Bool :=
  slotWordAt a s 0 0 rfl (by decide) != 0

namespace CapArray

variable {n : Nat}

/-- A slot past the array's end holds nothing. -/
theorem capAt_of_le (a : CapArray n) {i : Nat} (h : n ≤ i) : capAt a.words i = none := by
  have : a.words.get (8 * i) = 0 := WordArray.get_of_size_le _ (by rw [a.size_eq]; omega)
  unfold capAt Capability.ofSlotWords; rw [ite_eq_left this]

theorem slotOccupiedW_eq (a : CapArray n) (s : Slot) :
    slotOccupiedW a.words s = (capAt a.words s.toNat).isSome := by
  unfold slotOccupiedW
  rw [slotWordAt_eq, Nat.add_zero]
  cases h : capAt a.words s.toNat with
  | none => simp [(capAt_eq_none_iff _ _).1 h]
  | some c =>
    have : a.words.get (8 * s.toNat) ≠ 0 := fun e => by
      rw [(capAt_eq_none_iff _ _).2 e] at h; cases h
    simp [this]

theorem get_of_capAt (a : CapArray n) {i : Nat} {c : Capability} (h : capAt a.words i = some c) :
    i < n ∧ ∀ k, k < 8 → a.words.get (8 * i + k) = capSlotWord (some c) k := by
  have hi : i < n := by
    by_cases hi : i < n
    · exact hi
    · rw [a.capAt_of_le (by omega)] at h; cases h
  exact ⟨hi, fun k hk => by rw [a.canon i hi k hk, h]⟩

theorem words_modify_of_none (a : CapArray n) {i : Nat} {f : Option Capability → Option Capability}
    (hf : f none = none) (h : capAt a.words i = none) : (a.modify i f) = a := by
  apply ext_view
  rw [view_modify]
  apply Array.ext (by simp)
  intro j h1 h2
  rw [Array.getElem_modify]
  split
  · next e => subst e; rw [getElem_view, h, hf]
  · rfl

theorem setMappingWordsAt_eq (a : CapArray n) (s : Slot) (mapped : Bool) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (epoch : UInt64) :
    setMappingWordsAt a.words s mapped asid vaddr epoch =
      (a.modify s.toNat (capWithMappingWords mapped asid vaddr epoch)).words := by
  unfold setMappingWordsAt
  simp only [slotWordAt_eq, setSlotWordAt_eq, Nat.add_zero]
  cases h : capAt a.words s.toNat with
  | none => rw [ite_eq_left ((capAt_eq_none_iff _ _).1 h), a.words_modify_of_none rfl h]
  | some c =>
    have h0 : a.words.get (8 * s.toNat) ≠ 0 := fun e => by
      rw [(capAt_eq_none_iff _ _).2 e] at h; cases h
    obtain ⟨hi, hg⟩ := a.get_of_capAt h
    have hSize : 8 * s.toNat + 8 ≤ a.words.size := by
      have := a.size_eq; unfold WordArray.size; omega
    have hHead := hg 0 (by decide)
    rw [Nat.add_zero] at hHead
    rw [ite_eq_right h0]
    simp only [modify, put, ite_eq_left hi, h]
    refine eq_putCapAt a.size_eq (by simp) hi (fun k hk => ?_) (fun j hj => ?_)
    · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp (disch := omega) only [Nat.add_zero, WordArray.get_set_ne, WordArray.get_set_self,
          hHead]
        exact c.headWithMapping_head mapped asid.word
      all_goals
        simp (disch := ((try simp only [WordArray.size_set]); omega)) only
          [WordArray.get_set_ne, WordArray.get_set_self, hg]
        rfl
    · simp (disch := omega) only [WordArray.get_set_ne]

theorem setFreeWordAt_eq (a : CapArray n) (s : Slot) (w : UInt64) :
    setFreeWordAt a.words s w = (a.modify s.toNat (capWithFreeWord w)).words := by
  unfold setFreeWordAt
  simp only [slotWordAt_eq, setSlotWordAt_eq, Nat.add_zero]
  cases h : capAt a.words s.toNat with
  | none => rw [ite_eq_left ((capAt_eq_none_iff _ _).1 h), a.words_modify_of_none rfl h]
  | some c =>
    have h0 : a.words.get (8 * s.toNat) ≠ 0 := fun e => by
      rw [(capAt_eq_none_iff _ _).2 e] at h; cases h
    obtain ⟨hi, hg⟩ := a.get_of_capAt h
    have hSize : 8 * s.toNat + 8 ≤ a.words.size := by
      have := a.size_eq; unfold WordArray.size; omega
    have hHead := hg 0 (by decide)
    rw [Nat.add_zero] at hHead
    rw [ite_eq_right h0]
    simp only [modify, put, ite_eq_left hi, h]
    refine eq_putCapAt a.size_eq (by simp) hi (fun k hk => ?_) (fun j hj => ?_)
    · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := ((try simp only [WordArray.size_set]); omega)) only
          [Nat.add_zero, WordArray.get_set_ne, WordArray.get_set_self, hg, hHead] <;> rfl
    · simp (disch := omega) only [WordArray.get_set_ne]

/-- `modify` by the mapping words, compiled: written in place. -/
@[inline] def setMapping (a : CapArray n) (s : Slot) (mapped : Bool) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (epoch : UInt64) : CapArray n where
  words := setMappingWordsAt a.words s mapped asid vaddr epoch
  size_eq := by rw [setMappingWordsAt_eq]; exact (a.modify _ _).size_eq
  canon := by rw [setMappingWordsAt_eq]; exact (a.modify _ _).canon

theorem setMapping_eq (a : CapArray n) (s : Slot) (mapped : Bool) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (epoch : UInt64) :
    a.setMapping s mapped asid vaddr epoch =
      a.modify s.toNat (capWithMappingWords mapped asid vaddr epoch) := by
  simp only [setMapping, setMappingWordsAt_eq]

/-- `modify` by the free index word, compiled: written in place. -/
@[inline] def setFreeWord (a : CapArray n) (s : Slot) (w : UInt64) : CapArray n where
  words := setFreeWordAt a.words s w
  size_eq := by rw [setFreeWordAt_eq]; exact (a.modify _ _).size_eq
  canon := by rw [setFreeWordAt_eq]; exact (a.modify _ _).canon

theorem setFreeWord_eq (a : CapArray n) (s : Slot) (w : UInt64) :
    a.setFreeWord s w = a.modify s.toNat (capWithFreeWord w) := by
  simp only [setFreeWord, setFreeWordAt_eq]

theorem get_slotsBytes (l : List (Option Capability)) (hw) {i : Nat} (hi : i < l.length) {k : Nat}
    (hk : k < 8) :
    WordArray.get ⟨⟨(slotsBytes l).toArray⟩, hw⟩ (8 * i + k) = capSlotWord l[i] k := by
  rw [WordArray.get_eq_headOf, show 8 * (8 * i + k) = 64 * i + 8 * k by omega, ← List.drop_drop,
    drop_slotsBytes l i hi]
  exact headOf_slotBytes _ _ hk

theorem capAt_slotsBytes (l : List (Option Capability)) (hw) {i : Nat} (hi : i < l.length) :
    capAt ⟨⟨(slotsBytes l).toArray⟩, hw⟩ i = l[i] := by
  have g0 := get_slotsBytes l hw hi (k := 0) (by decide)
  rw [Nat.add_zero] at g0
  unfold capAt
  rw [g0, get_slotsBytes l hw hi (by decide), get_slotsBytes l hw hi (by decide),
    get_slotsBytes l hw hi (by decide), get_slotsBytes l hw hi (by decide),
    get_slotsBytes l hw hi (by decide), get_slotsBytes l hw hi (by decide)]
  exact ofSlotWords_capSlotWord _

/-- **The slots holding the capabilities of `cells`**, the bytes written in one
pass (`slotsBytes`): what a configured CNode is built from. -/
noncomputable def ofCells (cells : Array (Option Capability)) (h : cells.size = n)
    (hw : 8 * (8 * n) < USize.size) : CapArray n where
  words := ⟨⟨(slotsBytes cells.toList).toArray⟩, by
    show (slotsBytes cells.toList).length < _
    rw [length_slotsBytes, Array.length_toList, h]; omega⟩
  size_eq := by
    show (slotsBytes cells.toList).length = _
    rw [length_slotsBytes, Array.length_toList, h]; omega
  canon := by
    intro i hi k hk
    have hl : i < cells.toList.length := by rw [Array.length_toList, h]; exact hi
    rw [get_slotsBytes _ _ hl hk, capAt_slotsBytes _ _ hl]

@[simp] theorem view_ofCells (cells : Array (Option Capability)) (h : cells.size = n) (hw) :
    (ofCells cells h hw).view = cells := by
  apply Array.ext
  · simp [h]
  · intro i h1 h2
    rw [getElem_view]
    exact capAt_slotsBytes cells.toList _ h2

/-- `cells` written over the slots below `k`, from the last down. -/
def fillBelow (cells : Array (Option Capability)) : Nat → CapArray n → CapArray n
  | 0, a => a
  | k + 1, a => fillBelow cells k (a.put k (cells.getD k none))

theorem view_fillBelow (cells : Array (Option Capability)) (k : Nat) (a : CapArray n) (i : Nat)
    (hi : i < n) :
    capAt (fillBelow cells k a).words i = if i < k then cells.getD i none else capAt a.words i := by
  induction k generalizing a with
  | zero => simp [fillBelow]
  | succ k ih =>
    rw [fillBelow, ih]
    have hm : capAt (a.put k (cells.getD k none)).words i =
        if k = i then cells.getD k none else capAt a.words i := by
      rw [← getElem_view _ i (by simpa using hi), ← getElem_view a i (by simpa using hi)]
      simp only [view_put]
      exact Array.getElem_setIfInBounds (by simpa using hi)
    rw [hm]
    by_cases h1 : i < k
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : k = i
      · subst h2; rw [ite_eq_left rfl, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-- `ofCells` as compiled: each slot of empty words written in place. -/
def ofCellsImpl (cells : Array (Option Capability)) (_h : cells.size = n)
    (hw : 8 * (8 * n) < USize.size) : CapArray n :=
  fillBelow cells n (empty n hw)

@[csimp] theorem ofCells_eq_impl : @ofCells = @ofCellsImpl := by
  funext n cells h hw
  apply ext_view
  rw [view_ofCells]
  apply Array.ext
  · simp [h]
  · intro i h1 h2
    have hi : i < n := by simpa using h2
    rw [getElem_view, ofCellsImpl, view_fillBelow _ _ _ _ hi, ite_eq_left hi]
    simp [h1]

/-- Every slot rewritten by `g` at its index (a whole-CNode filter, off the
syscall path): the slots read out, then written into empty words. -/
noncomputable def mapIdx (a : CapArray n) (g : Nat → Option Capability → Option Capability) : CapArray n :=
  ofCells (a.view.mapIdx g) (by simp) a.fits

@[simp] theorem view_mapIdx (a : CapArray n)
    (g : Nat → Option Capability → Option Capability) : (a.mapIdx g).view = a.view.mapIdx g :=
  view_ofCells _ _ _

/-- The four slots holding what a vector's entries do: a thread's space slots
(`TCB.spaceCaps`), whose 256 bytes fit every machine. -/
def ofVector (v : Vector (Option Capability) 4) : CapArray 4 :=
  ofCells v.toArray v.size_toArray (WordArray.fits_of_lt (by decide))

@[simp] theorem view_ofVector (v : Vector (Option Capability) 4) :
    (ofVector v).view = v.toArray :=
  view_ofCells _ _ _

/-- A copy that shares nothing (`WordArray.unshare`). -/
@[inline] def unshare (a : CapArray n) : CapArray n where
  words := a.words.unshare
  size_eq := by rw [WordArray.unshare_eq]; exact a.size_eq
  canon := by rw [WordArray.unshare_eq]; exact a.canon

@[simp] theorem unshare_eq (a : CapArray n) : a.unshare = a := by
  cases a; simp only [unshare, WordArray.unshare_eq]

end CapArray

end SeLe4n.Model
