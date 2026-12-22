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
    | 1 => c.target.word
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
  Array.ofFn (n := n) fun i => capAt a.words i

@[simp] theorem size_view (a : CapArray n) : a.view.size = n := by simp [view]

@[simp] theorem getElem_view (a : CapArray n) (i : Nat) (h : i < a.view.size) :
    a.view[i] = capAt a.words i := by simp [view]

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
      simp only [if_pos hi]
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
    · simp only [if_neg hi]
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
      rw [if_pos hi]
      by_cases hij : i = j
      · subst hij; rw [capAt_putCapAt_self _ _ _ hSize, if_pos rfl]
      · rw [capAt_putCapAt_ne _ _ hij, if_neg hij]
    · rw [if_neg hi, if_neg (by omega)]

/-- `n` empty slots. -/
noncomputable def empty (n : Nat) : CapArray n where
  words := WordArray.zeros (8 * n)
  size_eq := by simp
  canon := by
    intro i _ k _
    simp [capAt]

@[simp] theorem view_empty (n : Nat) : (empty n).view = Array.replicate n none := by
  apply Array.ext
  · simp
  · intro j h1 h2
    simp [empty, capAt]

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

/-- A slot holds no capability exactly when its head word is zero. -/
theorem capAt_eq_none_iff (a : WordArray) (i : Nat) : capAt a i = none ↔ a.get (8 * i) = 0 := by
  unfold capAt Capability.ofSlotWords
  split <;> simp_all

end SeLe4n.Model
