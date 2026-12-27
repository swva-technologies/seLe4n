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
# A label's object-id range and its free ids

WS-SX SX53.1 (D87, revising D82): a retype no longer takes its new object's id
from the caller.  Each label owns a fixed, contiguous range of object ids,
configured at boot, and a retype draws the next free id of the range its
untyped lies in.  The free ids are a stack of machine words with room for
every id of the range (`ObjIdPool.stack`, `ObjIdPool.count`), so drawing one is
a pop and returning one is a push — constant time, no allocation — and the
window of `count` objects a retype makes draws the top `count` entries
(`ObjIdPool.peek`).

Two facts are carried in the type, so no state invariant is needed for them:
every free id lies inside the range (`inRange`), and the free ids are distinct
(`nodup`).  The second is what lets a window's carves name distinct objects
(`ObjIdPool.peek_injective`).  That a free id names no object is a fact about
the state, not the pool, and is stated over the object table.
-/

namespace SeLe4n.Model

/-- A list of distinct members of another list is no longer than it. -/
theorem length_le_of_nodup_mem {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l m : List α}, l.Nodup → (∀ a ∈ l, a ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, hN, hS => by
    have hA : a ∈ m := hS a (List.mem_cons_self ..)
    have hNd := List.nodup_cons.mp hN
    have ih := length_le_of_nodup_mem (m := m.erase a) hNd.2 (fun b hb =>
      (List.mem_erase_of_ne (fun (e : b = a) => hNd.1 (e ▸ hb))).mpr
        (hS b (List.mem_cons_of_mem _ hb)))
    rw [List.length_erase_of_mem hA] at ih
    have := List.length_pos_of_mem hA
    simp only [List.length_cons]; omega

/-! ### The free-id stack: ids as words in place -/

/-- Entry `i` of the stack `v`, as an id (id 0 past its room). -/
@[inline] def stackId {n : Nat} (v : WordVec n) (i : Nat) : SeLe4n.ObjId :=
  if h : i < n then ⟨v.get ⟨i, h⟩⟩ else ⟨0⟩

/-- The first `c` entries of the stack `v`, as ids (a proof view). -/
noncomputable def stackIds {n : Nat} (v : WordVec n) (c : Nat) : Array SeLe4n.ObjId :=
  Array.ofFn (n := c) fun i => stackId v i.val

@[simp] theorem size_stackIds {n : Nat} (v : WordVec n) (c : Nat) : (stackIds v c).size = c := by
  simp [stackIds]

theorem getElem?_stackIds {n : Nat} (v : WordVec n) (c i : Nat) :
    (stackIds v c)[i]? = if i < c then some (stackId v i) else none := by
  unfold stackIds; rw [Array.getElem?_ofFn]; split <;> rfl

/-- One entry fewer is the stack popped. -/
theorem stackIds_pred {n : Nat} (v : WordVec n) (c : Nat) :
    stackIds v (c - 1) = (stackIds v c).pop := by
  apply Array.ext_getElem?
  intro i
  rw [getElem?_stackIds, Array.getElem?_pop, size_stackIds, getElem?_stackIds]
  by_cases h : i < c - 1
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right h]

/-- Writing the entry above the top is the stack pushed. -/
theorem stackIds_set {n : Nat} (v : WordVec n) (c : Nat) (h : c < n) (x : SeLe4n.ObjId) :
    stackIds (v.set c x.word h) (c + 1) = (stackIds v c).push x := by
  apply Array.ext_getElem?
  intro i
  rw [getElem?_stackIds, Array.getElem?_push, size_stackIds, getElem?_stackIds]
  by_cases hi : i < c
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left hi]
    unfold stackId
    rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    rw [WordVec.get_set_ne v ⟨c, h⟩ ⟨i, by omega⟩ x.word (fun e => by
      have := congrArg Fin.val e; simp only at this; omega)]
  · by_cases hc : i = c
    · subst hc
      rw [ite_eq_left (by omega), ite_eq_left rfl]
      unfold stackId
      rw [dite_eq_left h]
      exact congrArg some (SeLe4n.ObjId.ext (congrArg UInt64.toNat (WordVec.get_set_eq v ⟨i, h⟩ x.word)))
    · rw [ite_eq_right (by omega), ite_eq_right hc, ite_eq_right hi]

/-- The stack with room for `n` ids holding those of `a`, from the bottom. -/
def stackOf (n : Nat) (h : 8 * n < USize.size) (a : Array SeLe4n.ObjId) : WordVec n :=
  WordVec.ofFn (fun i => (a.getD i.val ⟨0⟩).word) h

theorem stackIds_stackOf {n : Nat} (h : 8 * n < USize.size) (a : Array SeLe4n.ObjId) (ha : a.size ≤ n) :
    stackIds (stackOf n h a) a.size = a := by
  apply Array.ext_getElem?
  intro i
  rw [getElem?_stackIds]
  by_cases hi : i < a.size
  · rw [ite_eq_left hi, Array.getElem?_eq_getElem hi]
    unfold stackId stackOf
    rw [dite_eq_left (by omega), WordVec.get_ofFn]
    simp [Array.getD, hi]
  · rw [ite_eq_right hi, Array.getElem?_eq_none (by omega)]

/-! ### The byte of an id, read and written at its word offset -/

/-- The offset of `x` in a range from `base`, as an index into the range's
bytes. -/
theorem offset_facts {base size : Nat} {x : SeLe4n.ObjId} {m : ByteArray}
    (hF : base + size < 2 ^ 32) (hM : m.size = size)
    (h1 : base ≤ x.toNat) (h2 : x.toNat < base + size) :
    (x.word - base.toUInt64).toUSize.toNat = x.toNat - base ∧
      (x.word - base.toUInt64).toUSize.toNat < m.size := by
  have hb : base.toUInt64.toNat = base := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hx : x.word.toNat = x.toNat := rfl
  have hle : base.toUInt64 ≤ x.word := UInt64.le_iff_toNat_le.mpr (by rw [hb, hx]; exact h1)
  have hs : (x.word - base.toUInt64).toNat = x.toNat - base := by
    rw [UInt64.toNat_sub_of_le _ _ hle, hb, hx]
  have hU := USize.le_size
  have hUS : (2 : Nat) ^ System.Platform.numBits = USize.size := rfl
  have e : (x.word - base.toUInt64).toUSize.toNat = x.toNat - base := by
    rw [UInt64.toNat_toUSize, hs, hUS, Nat.mod_eq_of_lt (by omega)]
  exact ⟨e, by rw [e, hM]; omega⟩

/-- Write the byte of `x`, which the range holds, in place. -/
@[inline] def setMember (m : ByteArray) (base size : Nat) (x : SeLe4n.ObjId) (v : UInt8)
    (hF : base + size < 2 ^ 32) (hM : m.size = size)
    (h1 : base ≤ x.toNat) (h2 : x.toNat < base + size) : ByteArray :=
  m.uset (x.word - base.toUInt64).toUSize v (offset_facts hF hM h1 h2).2

theorem setMember_eq (m : ByteArray) (base size : Nat) (x : SeLe4n.ObjId) (v : UInt8)
    (hF : base + size < 2 ^ 32) (hM : m.size = size)
    (h1 : base ≤ x.toNat) (h2 : x.toNat < base + size) :
    setMember m base size x v hF hM h1 h2 = m.set! (x.toNat - base) v := by
  unfold setMember
  rw [WordArray.uset_eq_set!, (offset_facts hF hM h1 h2).1]

/-- **A label's object-id range `[base, base + size)` and its free ids**, a
stack of words whose top is entry `count - 1`, with a byte per id of the range
(`member`) that is `1` exactly when the id is free, so a returned id is checked
for membership in constant time (`ObjIdPool.push`).  The stack has room for
every id of the range, so neither a draw nor a return allocates. -/
structure ObjIdPool where
  base : Nat
  size : Nat
  /-- The free ids' count, a word (WS-UC UC7): a range holds fewer than
  `2 ^ 32` ids, so a draw and a return count down and up without a number. -/
  countW : UInt32
  /-- The range ends below `2 ^ 32`, so an id's offset in it is an index. -/
  fits : base + size < 2 ^ 32
  stack : WordVec size
  member : ByteArray
  inRange : ∀ x ∈ (stackIds stack countW.toNat).toList, base ≤ x.toNat ∧ x.toNat < base + size
  nodup : (stackIds stack countW.toNat).toList.Nodup
  memberSize : member.data.size = size
  memberAgrees : ∀ x : SeLe4n.ObjId, base ≤ x.toNat → x.toNat < base + size →
    (member.data[x.toNat - base]? = some 1 ↔ x ∈ (stackIds stack countW.toNat).toList)
  /-- Whether an object of the range outlived its last capability: its
  finalisation left it in use, so no capability names it and none ever will.
  An untyped of the range is not reset once it is set, as the object may lie in
  its memory. -/
  stranded : Bool := false

namespace ObjIdPool

/-- The number of free ids (`countW` as a number). -/
@[inline] def count (p : ObjIdPool) : Nat := p.countW.toNat

theorem count_def (p : ObjIdPool) : p.count = p.countW.toNat := rfl

/-- The free ids, the top last (a proof view of the stack's words). -/
noncomputable def free (p : ObjIdPool) : Array SeLe4n.ObjId := stackIds p.stack p.count

theorem free_size (p : ObjIdPool) : p.free.size = p.count := size_stackIds _ _

theorem free_getElem? (p : ObjIdPool) (i : Nat) :
    p.free[i]? = if i < p.count then some (stackId p.stack i) else none := getElem?_stackIds _ _ _

/-- The free ids are distinct. -/
theorem nodup_free (p : ObjIdPool) : p.free.toList.Nodup := p.nodup

/-- With an id of the range not free, the stack has room for it. -/
theorem count_lt_of_not_mem (p : ObjIdPool) {x : SeLe4n.ObjId} (h1 : p.base ≤ x.toNat)
    (h2 : x.toNat < p.base + p.size) (hx : x ∉ (stackIds p.stack p.count).toList) :
    p.count < p.size := by
  have hS : ∀ a ∈ x :: (stackIds p.stack p.count).toList,
      a ∈ (List.range' p.base p.size).map SeLe4n.ObjId.ofNat := fun a ha =>
    List.mem_map.mpr ⟨a.toNat, List.mem_range'_1.mpr (by
      rcases List.mem_cons.mp ha with e | h
      · rw [e]; exact ⟨h1, h2⟩
      · exact p.inRange a h), SeLe4n.ObjId.ofNat_toNat a⟩
  have := length_le_of_nodup_mem (List.nodup_cons.mpr ⟨hx, p.nodup⟩) hS
  simp at this; omega

/-- The range holds `id`. -/
noncomputable def holds (p : ObjIdPool) (id : SeLe4n.ObjId) : Bool :=
  decide (p.base ≤ id.toNat) && decide (id.toNat < p.base + p.size)

/-- `holds` on words: the range ends below the word's. -/
@[inline] def holdsW (p : ObjIdPool) (id : SeLe4n.ObjId) : Bool :=
  let b := p.base.toUInt64
  decide (b ≤ id.word) && decide (id.word - b < p.size.toUInt64)

@[csimp] theorem holds_eq_word : @holds = @holdsW := by
  funext p id
  have hF := p.fits
  have hb : p.base.toUInt64.toNat = p.base := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hs : p.size.toUInt64.toNat = p.size := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hx : id.word.toNat = id.toNat := rfl
  unfold holds holdsW
  dsimp only
  by_cases h : p.base ≤ id.toNat
  · have hle : p.base.toUInt64 ≤ id.word := UInt64.le_iff_toNat_le.mpr (by rw [hb, hx]; exact h)
    rw [decide_eq_true h, decide_eq_true hle, Bool.true_and, Bool.true_and, decide_eq_decide,
      UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ hle, hb, hx, hs]
    omega
  · have hle : ¬ p.base.toUInt64 ≤ id.word := fun e => h (by
      have := UInt64.le_iff_toNat_le.mp e; rwa [hb, hx] at this)
    rw [decide_eq_false h, decide_eq_false hle, Bool.false_and, Bool.false_and]

/-- The number of free ids. -/
@[inline] def available (p : ObjIdPool) : Nat := p.count

set_option compiler.extract_closed false in
/-- **The `i`-th id a window draws**: the stack's entry `i` below its top, or
`none` past the bottom. -/
@[inline] def peek (p : ObjIdPool) (i : Nat) : Option SeLe4n.ObjId :=
  if i < p.count then some (stackId p.stack (p.count - 1 - i)) else none

theorem peek_eq_free (p : ObjIdPool) (i : Nat) :
    p.peek i = if i < p.free.size then p.free[p.free.size - 1 - i]? else none := by
  unfold peek
  rw [free_size, free_getElem?]
  by_cases h : i < p.count
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right h]

/-- Two ids of one range at one offset are one id. -/
theorem eq_of_offset_eq {b : Nat} {x y : SeLe4n.ObjId} (hx : b ≤ x.toNat) (hy : b ≤ y.toNat)
    (h : x.toNat - b = y.toNat - b) : x = y := by
  have : x.toNat = y.toNat := by omega
  exact SeLe4n.ObjId.ext this

/-- A distinct list's last entry is not among the entries before it. -/
theorem mem_dropLast_iff {l : List SeLe4n.ObjId} (hne : l ≠ []) (hnd : l.Nodup)
    {x : SeLe4n.ObjId} : x ∈ l.dropLast ↔ x ∈ l ∧ x ≠ l.getLast hne := by
  have hl := List.dropLast_concat_getLast hne
  have hnd' : (l.dropLast ++ [l.getLast hne]).Nodup := by rw [hl]; exact hnd
  obtain ⟨-, -, hd⟩ := List.nodup_append.mp hnd'
  constructor
  · intro hx
    exact ⟨(List.dropLast_sublist _).subset hx, hd x hx _ (List.mem_singleton_self _)⟩
  · rintro ⟨hx, hne'⟩
    rw [← hl] at hx
    rcases List.mem_append.mp hx with h | h
    · exact h
    · exact absurd (List.mem_singleton.mp h) hne'

theorem data_set! (m : ByteArray) (i : Nat) (v : UInt8) :
    (m.set! i v).data = m.data.setIfInBounds i v := by cases m; rfl

/-- The top of a non-empty stack. -/
theorem top_facts (p : ObjIdPool) (h : p.count ≠ 0) :
    ∃ hl : p.free.toList ≠ [], p.free.toList.getLast hl = stackId p.stack (p.count - 1) := by
  have hs : p.free.toList.length = p.count := by rw [Array.length_toList, free_size]
  have hl : p.free.toList ≠ [] := fun e => by rw [e] at hs; exact h hs.symm
  refine ⟨hl, ?_⟩
  rw [List.getLast_eq_getElem]
  have h1 := free_getElem? p (p.count - 1)
  rw [ite_eq_left (by omega), Array.getElem?_eq_getElem (by rw [free_size]; omega)] at h1
  simp only [hs, Array.getElem_toList]
  exact Option.some.inj h1

theorem top_range (p : ObjIdPool) (h : p.count ≠ 0) :
    p.base ≤ (stackId p.stack (p.count - 1)).toNat ∧
      (stackId p.stack (p.count - 1)).toNat < p.base + p.size := by
  obtain ⟨hl, e⟩ := p.top_facts h
  rw [← e]; exact p.inRange _ (List.getLast_mem hl)

/-- A non-empty pool's count less one, on words. -/
theorem countW_pred_toNat (p : ObjIdPool) (h : p.count ≠ 0) :
    (p.countW - 1).toNat = p.count - 1 := by
  have h1 : (1 : UInt32) ≤ p.countW := UInt32.le_iff_toNat_le.mpr (by
    show 1 ≤ p.countW.toNat; unfold count at h; omega)
  rw [UInt32.toNat_sub_of_le _ _ h1]; rfl

/-- **The stack index of entry `j` below the top, on words**: the count less
one less `j`, read in 32 bits, so no number is made. -/
@[inline] def topIndexW (p : ObjIdPool) (j : UInt32) : Nat := (p.countW - 1 - j).toNat

/-- Below the count, the word index is the stack index. -/
theorem topIndexW_eq (p : ObjIdPool) {j : UInt32} (h : j.toNat < p.count) :
    p.topIndexW j = p.count - 1 - j.toNat := by
  have hc : p.countW.toNat = p.count := rfl
  have h1 : (1 : UInt32) ≤ p.countW := UInt32.le_iff_toNat_le.mpr (by
    rw [UInt32.toNat_one, hc]; omega)
  have h2 : j ≤ p.countW - 1 := UInt32.le_iff_toNat_le.mpr (by
    rw [UInt32.toNat_sub_of_le _ _ h1, UInt32.toNat_one, hc]; omega)
  unfold topIndexW
  rw [UInt32.toNat_sub_of_le _ _ h2, UInt32.toNat_sub_of_le _ _ h1, UInt32.toNat_one, hc]

/-- A count below a pool's count is its own 32-bit word. -/
theorem toUInt32_toNat_of_lt_count (p : ObjIdPool) {i : Nat} (h : i < p.count) :
    i.toUInt32.toNat = i := by
  have hlt : p.count < 2 ^ 32 := p.countW.toNat_lt
  rw [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- A pool with room's count plus one, on words: a range holds fewer than
`2 ^ 32` ids. -/
theorem countW_succ_toNat (p : ObjIdPool) (h : p.count < p.size) :
    (p.countW + 1).toNat = p.count + 1 := by
  have hF := p.fits
  have h' : p.countW.toNat < p.size := h
  rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
  rfl

/-- **Draw the top id**: the pool without it, its byte cleared in place; an
empty pool as it was. -/
@[inline] def pop (p : ObjIdPool) : ObjIdPool :=
  if h : p.count = 0 then p
  else
    have hP := p.countW_pred_toNat h
    { base := p.base
      size := p.size
      countW := p.countW - 1
      fits := p.fits
      stack := p.stack
      member := setMember p.member p.base p.size (stackId p.stack (p.countW - 1).toNat) 0 p.fits
        p.memberSize (hP ▸ (p.top_range h).1) (hP ▸ (p.top_range h).2)
      inRange := fun x hx => p.inRange x (by
        rw [hP] at hx
        rw [stackIds_pred, Array.toList_pop] at hx; exact (List.dropLast_sublist _).subset hx)
      nodup := by
        rw [hP, stackIds_pred, Array.toList_pop]
        exact List.Nodup.sublist (List.dropLast_sublist _) p.nodup
      memberSize := by
        rw [setMember_eq, data_set!, Array.size_setIfInBounds]; exact p.memberSize
      memberAgrees := fun x h1 h2 => by
        obtain ⟨hl, hT⟩ := p.top_facts h
        have hTop := p.top_range h
        rw [setMember_eq, data_set!]
        simp only [hP]
        rw [stackIds_pred, Array.toList_pop,
          Array.getElem?_setIfInBounds]
        rw [mem_dropLast_iff (l := (stackIds p.stack p.count).toList) hl p.nodup,
          show (stackIds p.stack p.count).toList.getLast hl = _ from hT]
        split
        · next hj =>
          have hx := eq_of_offset_eq h1 hTop.1 hj.symm
          split <;> simp [← hx]
        · next hj =>
          have hx : x ≠ stackId p.stack (p.count - 1) := fun e => hj (by rw [e])
          rw [p.memberAgrees x h1 h2]
          exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
      stranded := p.stranded }

@[simp] theorem pop_base (p : ObjIdPool) : p.pop.base = p.base := by
  unfold pop; split <;> rfl
@[simp] theorem pop_size (p : ObjIdPool) : p.pop.size = p.size := by
  unfold pop; split <;> rfl
@[simp] theorem pop_free (p : ObjIdPool) : p.pop.free = p.free.pop := by
  unfold pop
  split
  · next h =>
    have : p.free = #[] := Array.eq_empty_of_size_eq_zero (by rw [free_size, h])
    rw [this]; rfl
  · next h =>
    show stackIds p.stack (p.countW - 1).toNat = _
    rw [p.countW_pred_toNat h]; exact stackIds_pred _ _

/-- **`x` can be returned to the pool**: its range holds it and its byte says it
is not free. -/
noncomputable def pushable (p : ObjIdPool) (x : SeLe4n.ObjId) : Bool :=
  decide (p.base ≤ x.toNat ∧ x.toNat < p.base + p.size ∧ p.member.get! (x.toNat - p.base) ≠ 1)

/-- `holds` as the two bounds. -/
theorem holds_iff (p : ObjIdPool) (x : SeLe4n.ObjId) :
    p.holds x = true ↔ p.base ≤ x.toNat ∧ x.toNat < p.base + p.size := by
  simp only [holds, Bool.and_eq_true, decide_eq_true_eq]

/-- `pushable` on words, the byte read at the id's offset.  Out of line, so the
push's fields are read from the pool only once it is handed over, and its stack
and bytes are written in place. -/
@[noinline] def pushableW (p : ObjIdPool) (x : SeLe4n.ObjId) : Bool :=
  if h : p.holds x then
    p.member.uget (x.word - p.base.toUInt64).toUSize
      (offset_facts p.fits p.memberSize ((p.holds_iff x).mp h).1 ((p.holds_iff x).mp h).2).2 != 1
  else false

@[csimp] theorem pushable_eq_word : @pushable = @pushableW := by
  funext p x
  unfold pushable pushableW
  by_cases h : p.holds x = true
  · have hR := (p.holds_iff x).mp h
    rw [dite_eq_left h, WordArray.uget_eq_get!, (offset_facts p.fits p.memberSize hR.1 hR.2).1]
    simp only [hR.1, hR.2, true_and]
    cases h1 : p.member.get! (x.toNat - p.base) == 1 <;> simp_all [bne]
  · rw [dite_eq_right h]
    exact decide_eq_false fun e => h ((p.holds_iff x).mpr ⟨e.1, e.2.1⟩)

/-- An id the pool can take back is not free. -/
theorem not_mem_of_pushable {p : ObjIdPool} {x : SeLe4n.ObjId} (h1 : p.base ≤ x.toNat)
    (h2 : x.toNat < p.base + p.size) (h3 : p.member.get! (x.toNat - p.base) ≠ 1) :
    x ∉ (stackIds p.stack p.count).toList := by
  intro ha
  have hIn : x.toNat - p.base < p.member.data.size := by rw [p.memberSize]; omega
  apply h3
  have := (p.memberAgrees x h1 h2).mpr ha
  rw [Array.getElem?_eq_getElem hIn] at this
  rw [WordArray.get!_eq, Array.getD, dite_eq_left hIn]
  exact Option.some.inj this

/-- **Return `x` to the pool**: pushed onto the stack with its byte set, when
the range holds it and it is not already free (its byte, read in constant
time); the pool as it was otherwise.  The stack's word and the byte are written
in place (`count_lt_of_not_mem`: the stack has the room).  Out of line, so the
pool it is handed is its own parameter, taken out of the pools array
(`Array.modify`), as `popN` is. -/
@[noinline] def push (p : ObjIdPool) (x : SeLe4n.ObjId) : ObjIdPool :=
  if hp : p.pushable x then
    have h := of_decide_eq_true hp
    have hN := not_mem_of_pushable h.1 h.2.1 h.2.2
    have hC := p.count_lt_of_not_mem h.1 h.2.1 hN
    have hS := p.countW_succ_toNat hC
    { base := p.base
      size := p.size
      countW := p.countW + 1
      fits := p.fits
      stack := p.stack.set p.count x.word hC
      member := setMember p.member p.base p.size x 1 p.fits p.memberSize h.1 h.2.1
      inRange := fun y hy => by
        rw [hS, stackIds_set, Array.toList_push] at hy
        rcases List.mem_append.mp hy with hy | hy
        · exact p.inRange y hy
        · rw [List.mem_singleton.mp hy]; exact ⟨h.1, h.2.1⟩
      nodup := by
        rw [hS, stackIds_set, Array.toList_push]
        refine List.nodup_append.mpr ⟨p.nodup, by simp, ?_⟩
        intro a ha b hb e
        rw [List.mem_singleton.mp hb] at e
        rw [e] at ha
        exact hN ha
      memberSize := by
        rw [setMember_eq, data_set!, Array.size_setIfInBounds]; exact p.memberSize
      memberAgrees := fun y h1 h2 => by
        rw [hS, setMember_eq, data_set!, Array.getElem?_setIfInBounds, stackIds_set,
          Array.toList_push, List.mem_append, List.mem_singleton]
        split
        · next hj =>
          have hy : y = x := eq_of_offset_eq h1 h.1 hj.symm
          have hIn : x.toNat - p.base < p.member.data.size := by rw [p.memberSize]; omega
          rw [ite_eq_left hIn]
          simp [hy]
        · next hj =>
          have hy : y ≠ x := fun e => hj (by rw [e])
          rw [p.memberAgrees y h1 h2]
          simp [hy, count_def]
      stranded := p.stranded }
  else p

/-- A return the pool takes pushes the id. -/
theorem push_free (p : ObjIdPool) (x : SeLe4n.ObjId) :
    (p.push x).free = if p.pushable x then p.free.push x else p.free := by
  unfold push
  split
  · next hp =>
    have h := of_decide_eq_true hp
    have hC := p.count_lt_of_not_mem h.1 h.2.1 (not_mem_of_pushable h.1 h.2.1 h.2.2)
    show stackIds (p.stack.set p.count x.word hC) (p.countW + 1).toNat = p.free.push x
    rw [p.countW_succ_toNat hC]; exact stackIds_set _ _ _ _
  · rfl

/-- Draw the top `n` ids. -/
noncomputable def popN (p : ObjIdPool) : Nat → ObjIdPool
  | 0 => p
  | n + 1 => (p.pop).popN n

set_option compiler.extract_closed false in
/-- The ids of `[base, base + size)` that `present` does not hold, highest
first, so the stack's top is the lowest.  An id is a 64-bit word, so the range
stops below `2 ^ 64`. -/
noncomputable def rangeFreeIds (base size : Nat) (present : SeLe4n.ObjId → Bool) : List SeLe4n.ObjId :=
  (((List.range (min size (2 ^ 64 - base))).reverse.map fun i =>
    SeLe4n.ObjId.ofNat (base + i)).filter fun x => !present x)

theorem rangeFreeIds_inRange {base size : Nat} {present : SeLe4n.ObjId → Bool}
    {x : SeLe4n.ObjId} (h : x ∈ rangeFreeIds base size present) :
    base ≤ x.toNat ∧ x.toNat < base + size := by
  simp only [rangeFreeIds, List.mem_filter, List.mem_map, List.mem_reverse,
    List.mem_range] at h
  obtain ⟨⟨i, hi, rfl⟩, _⟩ := h
  rw [SeLe4n.ObjId.toNat_ofNat (by omega)]
  omega

theorem rangeFreeIds_length_le (base size : Nat) (present : SeLe4n.ObjId → Bool) :
    (rangeFreeIds base size present).length ≤ size := by
  unfold rangeFreeIds
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  simp; omega

theorem rangeFreeIds_nodup (base size : Nat) (present : SeLe4n.ObjId → Bool) :
    (rangeFreeIds base size present).Nodup := by
  unfold rangeFreeIds
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_map, List.pairwise_reverse]
  refine (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp_of_mem ?_
  intro a b ha hb hab h
  have ha := List.mem_range.mp ha
  have hb := List.mem_range.mp hb
  have := congrArg SeLe4n.ObjId.toNat h
  rw [SeLe4n.ObjId.toNat_ofNat (by omega), SeLe4n.ObjId.toNat_ofNat (by omega)] at this
  omega

/-- **The byte per id of `[base, base + size)`**: `1` for an id `present` does
not hold, `0` for one it does. -/
noncomputable def rangeMember (base size : Nat) (present : SeLe4n.ObjId → Bool) : ByteArray :=
  ⟨((List.range size).map fun i =>
    if present (SeLe4n.ObjId.ofNat (base + i)) then (0 : UInt8) else 1).toArray⟩

theorem rangeMember_agrees {base size : Nat} {present : SeLe4n.ObjId → Bool}
    {x : SeLe4n.ObjId} (h1 : base ≤ x.toNat) (h2 : x.toNat < base + size) :
    (rangeMember base size present).data[x.toNat - base]? = some 1 ↔
      x ∈ rangeFreeIds base size present := by
  have hlt : x.toNat < 2 ^ 64 := x.val_lt
  have hx : SeLe4n.ObjId.ofNat (base + (x.toNat - base)) = x := by
    rw [show base + (x.toNat - base) = x.toNat by omega]; exact SeLe4n.ObjId.ofNat_toNat x
  simp only [rangeMember, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_range (show x.toNat - base < size by omega), Option.map_some, hx,
    rangeFreeIds, List.mem_filter, List.mem_map, List.mem_reverse, List.mem_range]
  constructor
  · intro h
    refine ⟨⟨x.toNat - base, by omega, hx⟩, ?_⟩
    cases hp : present x <;> simp_all
  · rintro ⟨-, hp⟩
    cases hq : present x <;> simp_all

/-- A range's free ids number fewer than `2 ^ 32`, so their count is its word. -/
theorem toUInt32_size_toNat {base size : Nat} {present : SeLe4n.ObjId → Bool}
    {free : Array SeLe4n.ObjId} (fits : base + size < 2 ^ 32)
    (hF : free = (rangeFreeIds base size present).toArray) :
    free.size.toUInt32.toNat = free.size := by
  have hL : free.size ≤ size := by subst hF; simpa using rangeFreeIds_length_le _ _ _
  rw [Nat.toUInt32_eq, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- **The pool of the range `[base, base + size)`**, its stack and its bytes
handed in, each equal to the range's ids that `present` does not hold
(`rangeFreeIds`, `rangeMember`): what lets a builder compute them in loops. -/
def ofRangeWith (base size : Nat) (fits : base + size < 2 ^ 32) (hw : 8 * size < USize.size)
    (present : SeLe4n.ObjId → Bool) (free : Array SeLe4n.ObjId) (member : ByteArray)
    (hF : free = (rangeFreeIds base size present).toArray)
    (hM : member = rangeMember base size present) : ObjIdPool where
  base := base
  size := size
  countW := free.size.toUInt32
  fits := fits
  stack := stackOf size hw free
  member := member
  inRange x hx := rangeFreeIds_inRange (by
    rw [toUInt32_size_toNat fits hF] at hx
    rw [stackIds_stackOf _ _ (by subst hF; simpa using rangeFreeIds_length_le _ _ _)] at hx
    subst hF; simpa using hx)
  nodup := by
    rw [toUInt32_size_toNat fits hF,
      stackIds_stackOf _ _ (by subst hF; simpa using rangeFreeIds_length_le _ _ _)]
    subst hF; simpa using rangeFreeIds_nodup base size present
  memberSize := by subst hM; simp [rangeMember]
  memberAgrees x h1 h2 := by
    rw [toUInt32_size_toNat fits hF,
      stackIds_stackOf _ _ (by subst hF; simpa using rangeFreeIds_length_le _ _ _)]
    subst hF hM; rw [rangeMember_agrees h1 h2, List.toList_toArray]

theorem ofRangeWith_free (base size : Nat) (fits : base + size < 2 ^ 32) (hw : 8 * size < USize.size)
    (present : SeLe4n.ObjId → Bool) (free : Array SeLe4n.ObjId) (member : ByteArray)
    (hF : free = (rangeFreeIds base size present).toArray)
    (hM : member = rangeMember base size present) :
    (ofRangeWith base size fits hw present free member hF hM).free = free := by
  show stackIds _ free.size.toUInt32.toNat = _
  rw [toUInt32_size_toNat fits hF]
  exact stackIds_stackOf (n := size) _ _ (by subst hF; simpa using rangeFreeIds_length_le _ _ _)

/-- **The boot's pool of the range `[base, base + size)`**: every id of it the
boot's objects (`present`) do not hold, free, the lowest on top. -/
noncomputable def ofRange (base size : Nat) (fits : base + size < 2 ^ 32) (hw : 8 * size < USize.size)
    (present : SeLe4n.ObjId → Bool) : ObjIdPool :=
  ofRangeWith base size fits hw present _ _ rfl rfl

private theorem peek_injective_aux {p : ObjIdPool} {i j : Nat} {x : SeLe4n.ObjId}
    (hI : i < p.free.size) (hJ : j < p.free.size)
    (hi : p.free[p.free.size - 1 - i]? = some x) (hj : p.free[p.free.size - 1 - j]? = some x) :
    i = j := by
  rw [Array.getElem?_eq_getElem (by omega)] at hi hj
  have hEq : p.free[p.free.size - 1 - i] = p.free[p.free.size - 1 - j] :=
    (Option.some.inj hi).trans (Option.some.inj hj).symm
  have hN := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp p.nodup_free)
  rw [← Array.getElem_toList, ← Array.getElem_toList] at hEq
  rcases Nat.lt_trichotomy i j with hlt | heq | hlt
  · exact absurd hEq.symm (hN (p.free.size - 1 - j) (p.free.size - 1 - i)
      (by simp; omega) (by simp; omega) (by omega))
  · exact heq
  · exact absurd hEq (hN (p.free.size - 1 - i) (p.free.size - 1 - j)
      (by simp; omega) (by simp; omega) (by omega))

/-- **A drawn id is free.** -/
theorem peek_mem {p : ObjIdPool} {i : Nat} {x : SeLe4n.ObjId} (h : p.peek i = some x) :
    x ∈ p.free.toList := by
  rw [peek_eq_free] at h
  split at h
  · rw [Array.getElem?_eq_getElem (by omega)] at h
    rw [← Option.some.inj h]; exact Array.getElem_mem_toList _
  · cases h

/-- **A window's draws are distinct**: two positions drawing one id are one
position, because the free ids are distinct (`nodup`). -/
theorem peek_injective {p : ObjIdPool} {i j : Nat} {x : SeLe4n.ObjId}
    (hi : p.peek i = some x) (hj : p.peek j = some x) : i = j := by
  rw [peek_eq_free] at hi hj
  by_cases hI : i < p.free.size
  · by_cases hJ : j < p.free.size
    · rw [ite_eq_left hI] at hi
      rw [ite_eq_left hJ] at hj
      exact peek_injective_aux hI hJ hi hj
    · rw [ite_eq_right hJ] at hj; cases hj
  · rw [ite_eq_right hI] at hi; cases hi

@[simp] theorem popN_base (p : ObjIdPool) : ∀ n, (p.popN n).base = p.base
  | 0 => rfl
  | n + 1 => (popN_base p.pop n).trans (pop_base p)

@[simp] theorem popN_size (p : ObjIdPool) : ∀ n, (p.popN n).size = p.size
  | 0 => rfl
  | n + 1 => (popN_size p.pop n).trans (pop_size p)

/-- **`n` draws keep the stack's bottom**: the free ids below its top `n`. -/
theorem popN_free_toList (p : ObjIdPool) :
    ∀ n, (p.popN n).free.toList = p.free.toList.take (p.free.size - n)
  | 0 => by show p.free.toList = _; rw [← Array.length_toList, Nat.sub_zero, List.take_length]
  | n + 1 => by
    show (p.pop.popN n).free.toList = _
    rw [popN_free_toList p.pop n, pop_free, Array.toList_pop, List.dropLast_eq_take,
      List.take_take, Array.size_pop, Array.length_toList]
    congr 1; omega

/-- An id still free after `n` draws was free before them. -/
theorem mem_popN_free {p : ObjIdPool} {n : Nat} {x : SeLe4n.ObjId}
    (h : x ∈ (p.popN n).free.toList) : x ∈ p.free.toList := by
  rw [popN_free_toList] at h; exact List.mem_of_mem_take h

/-- **A drawn id is no longer free**: the `i`-th id below the top, `i < n`, is
not among the free ids `n` draws leave, because the free ids are distinct. -/
theorem peek_not_mem_popN {p : ObjIdPool} {n i : Nat} {x : SeLe4n.ObjId} (hi : i < n)
    (hx : p.peek i = some x) : x ∉ (p.popN n).free.toList := by
  rw [popN_free_toList]
  intro hm
  rw [peek_eq_free] at hx
  split at hx
  · next hI =>
    rw [Array.getElem?_eq_getElem (by omega)] at hx
    obtain ⟨j, hj, e⟩ := List.mem_take_iff_getElem.mp hm
    have hj' : j < p.free.size - n := by simp at hj; omega
    have hE : p.free.toList[j]'(by simp; omega) =
        p.free.toList[p.free.size - 1 - i]'(by simp; omega) := by
      rw [e, Array.getElem_toList]; exact (Option.some.inj hx).symm
    have hN := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp p.nodup_free)
    exact hN j (p.free.size - 1 - i) (by simp; omega) (by simp; omega) (by omega) hE
  · cases hx

@[simp] theorem push_base (p : ObjIdPool) (x : SeLe4n.ObjId) : (p.push x).base = p.base := by
  unfold push; split <;> rfl

@[simp] theorem push_size (p : ObjIdPool) (x : SeLe4n.ObjId) : (p.push x).size = p.size := by
  unfold push; split <;> rfl

@[simp] theorem pop_stranded (p : ObjIdPool) : p.pop.stranded = p.stranded := by
  unfold pop; split <;> rfl

@[simp] theorem popN_stranded (p : ObjIdPool) : ∀ n, (p.popN n).stranded = p.stranded
  | 0 => rfl
  | n + 1 => (popN_stranded p.pop n).trans (pop_stranded p)

/-- An empty pool pops to itself. -/
theorem pop_of_count_eq_zero {p : ObjIdPool} (h : p.count = 0) : p.pop = p := by
  unfold pop; rw [dite_eq_left h]

/-- A pop takes one from the count. -/
theorem pop_count (p : ObjIdPool) : p.pop.count = p.count - 1 := by
  unfold pop
  split
  · next h => rw [h]
  · next h => exact p.countW_pred_toNat h

/-- Popping an empty pool any number of times leaves it as it was. -/
theorem popN_of_count_eq_zero {p : ObjIdPool} (h : p.count = 0) : ∀ n, p.popN n = p
  | 0 => rfl
  | n + 1 => by
    show p.pop.popN n = p
    rw [pop_of_count_eq_zero h]; exact popN_of_count_eq_zero h n

/-- **A draw of more ids than are free draws them all.** -/
theorem popN_eq_min (p : ObjIdPool) : ∀ n, p.popN n = p.popN (min n p.count)
  | 0 => by simp
  | n + 1 => by
    by_cases h : p.count = 0
    · rw [popN_of_count_eq_zero h, popN_of_count_eq_zero h]
    · have hm : min (n + 1) p.count = min n p.pop.count + 1 := by rw [pop_count]; omega
      rw [hm]
      show p.pop.popN n = p.pop.popN (min n p.pop.count)
      exact popN_eq_min p.pop n

/-- **`popN` counted by a word** (WS-UC UC7): the draw counts down a word, so it
makes no number. -/
def popNW (p : ObjIdPool) (n : UInt32) : ObjIdPool :=
  if h : n = 0 then p else popNW p.pop (n - 1)
  termination_by n.toNat
  decreasing_by
    have : n.toNat ≠ 0 := fun e => h (UInt32.toNat_inj.mp (by simpa using e))
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega

theorem popNW_eq (p : ObjIdPool) (n : UInt32) : p.popNW n = p.popN n.toNat := by
  induction h : n.toNat generalizing p n with
  | zero =>
    have : n = 0 := UInt32.toNat_inj.mp (by simpa using h)
    subst this; unfold popNW; simp; rfl
  | succ k ih =>
    have hn : n ≠ 0 := fun e => by subst e; simp at h
    rw [popNW, dite_eq_right hn]
    have h1 : (n - 1).toNat = k := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
    rw [ih p.pop (n - 1) h1]; rfl

/-- **`popN` as compiled**: at most the free ids are drawn, so the count fits
the pool's word. -/
@[inline] def popNImpl (p : ObjIdPool) (n : Nat) : ObjIdPool :=
  if n ≤ p.count then p.popNW (UInt32.ofNat n) else p.popNW p.countW

@[csimp] theorem popN_eq_impl : @popN = @popNImpl := by
  funext p n
  unfold popNImpl
  rw [popN_eq_min]
  split
  · next h =>
    rw [popNW_eq, Nat.min_eq_left h, UInt32.toNat_ofNat', Nat.mod_eq_of_lt]
    have := p.countW.toNat_lt; unfold count at h; omega
  · next h =>
    rw [popNW_eq, Nat.min_eq_right (by omega)]; rfl

@[simp] theorem push_stranded (p : ObjIdPool) (x : SeLe4n.ObjId) :
    (p.push x).stranded = p.stranded := by
  unfold push; split <;> rfl

/-- **The pool with an object of its range left stranded.** -/
@[noinline] def strand (p : ObjIdPool) : ObjIdPool := { p with stranded := true }

@[simp] theorem strand_base (p : ObjIdPool) : p.strand.base = p.base := rfl
@[simp] theorem strand_size (p : ObjIdPool) : p.strand.size = p.size := rfl
@[simp] theorem strand_free (p : ObjIdPool) : p.strand.free = p.free := rfl
@[simp] theorem strand_stranded (p : ObjIdPool) : p.strand.stranded = true := rfl

/-- An id free after a return was free before it, or is the returned id. -/
theorem mem_push_free {p : ObjIdPool} {x y : SeLe4n.ObjId} (h : y ∈ (p.push x).free.toList) :
    y ∈ p.free.toList ∨ y = x := by
  rw [push_free] at h
  split at h
  · simpa only [Array.toList_push, List.mem_append, List.mem_singleton] using h
  · exact Or.inl h

end ObjIdPool

-- ============================================================================
-- The pools of every range
-- ============================================================================

/-- **The pools of every id range**, one per range the boot configuration
names (WS-UC UC7).  The array holds fewer than `2 ^ 32` pools, so a walk over
it counts its index in a 32-bit word (`poolIndexWord`) that never wraps; the
bound is carried with the array, as a table on the kernel heap carries its
bound in its type (`LabelMap.size_lt`), because the compiled walk is joined to
its specification for every value of this type (`poolIndexOf?_eq_code`).
Every pools value is made by the boot (`bootIdPools`, which stops at the
bound) or by a draw, a return or a mark, which keep the count. -/
structure IdPools where
  /-- The pools, by index. -/
  toArray : Array ObjIdPool
  /-- Fewer than `2 ^ 32` pools. -/
  size_lt : toArray.size < 2 ^ 32

namespace IdPools

/-- No pools. -/
def empty : IdPools := ⟨#[], by decide⟩

@[simp] theorem empty_toArray : empty.toArray = #[] := rfl

/-- **Pool `k` rewritten by `f`**, every other as it was; the count is kept.
`Array.modify` takes the pool out of the array before `f` runs, so a uniquely
held array and pool are updated in place. -/
@[inline] def modify (pools : IdPools) (k : Nat) (f : ObjIdPool → ObjIdPool) : IdPools :=
  ⟨pools.toArray.modify k f, by rw [Array.size_modify]; exact pools.size_lt⟩

@[simp] theorem modify_toArray (pools : IdPools) (k : Nat) (f : ObjIdPool → ObjIdPool) :
    (pools.modify k f).toArray = pools.toArray.modify k f := rfl

instance : GetElem? IdPools Nat ObjIdPool (fun p i => i < p.toArray.size) where
  getElem p i h := p.toArray[i]
  getElem? p i := p.toArray[i]?

/-- Pool `k` is the array's entry `k`. -/
@[simp] theorem getElem?_toArray (pools : IdPools) (k : Nat) : pools[k]? = pools.toArray[k]? := rfl

/-- Pool `k` is the array's entry `k`. -/
@[simp] theorem getElem_toArray (pools : IdPools) (k : Nat) (h : k < pools.toArray.size) :
    pools[k] = pools.toArray[k] := rfl

/-- Below the count, pool `k` is some pool. -/
theorem getElem?_eq_getElem (pools : IdPools) {k : Nat} (h : k < pools.toArray.size) :
    pools[k]? = some pools[k] := Array.getElem?_eq_getElem h

/-- **The pools after `modify`, pool by pool.** -/
theorem getElem?_modify (pools : IdPools) (k : Nat) (f : ObjIdPool → ObjIdPool) (j : Nat) :
    (pools.modify k f)[j]? = if k = j then (pools[j]?).map f else pools[j]? := by
  simp only [getElem?_toArray, modify_toArray, Array.getElem?_modify]

/-- Two pools values with one array are one value. -/
theorem ext {p q : IdPools} (h : p.toArray = q.toArray) : p = q := by
  cases p; cases q; cases h; rfl

end IdPools

/-- **The pool whose range holds `id`**, by its index: the first such, and the
boot checks that the ranges are disjoint, so the only one. -/
@[inline] def poolIndexOf? (pools : IdPools) (id : SeLe4n.ObjId) : Option Nat :=
  pools.toArray.findIdx? (·.holds id)

/-- **`poolIndexOf?` as compiled, as a word**: an explicit walk over the
indices from `i`, answering the first index whose range holds `id`, or the
pools' count for none.  The index is a 32-bit word: the pools number fewer than
`2 ^ 32` (`IdPools.size_lt`), so it never wraps and no number is made.
`Array.findIdx?`'s predicate captures `id`, so it allocates a closure on every
call, and an `Option` answer allocates its `some`; this loop reads each pool's
range in place and allocates nothing (`poolIndexOf?_eq_word`). -/
def poolIndexWord (pools : IdPools) (id : SeLe4n.ObjId) (i : UInt32) : Nat :=
  if h : i.toNat < pools.toArray.size then
    if pools.toArray[i.toNat].holds id then i.toNat else poolIndexWord pools id (i + 1)
  else pools.toArray.size
  termination_by pools.toArray.size - i.toNat
  decreasing_by
    have := pools.size_lt
    rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
    omega

theorem poolIndexWord_eq (pools : IdPools) (id : SeLe4n.ObjId) :
    ∀ (n : Nat) (i : UInt32), pools.toArray.size - i.toNat = n →
      i.toNat ≤ pools.toArray.size →
      (if poolIndexWord pools id i < pools.toArray.size
        then some (poolIndexWord pools id i) else none) =
        ((pools.toArray.toList.drop i.toNat).findIdx? (·.holds id)).map (· + i.toNat)
  | n, i, hn, hle => by
    by_cases hi : i.toNat < pools.toArray.size
    · have hl : i.toNat < pools.toArray.toList.length := by simpa using hi
      rw [poolIndexWord, dite_eq_left hi, List.drop_eq_getElem_cons hl, List.findIdx?_cons]
      simp only [Array.getElem_toList]
      split
      · simp
      · have hs := pools.size_lt
        have h1 : (i + 1).toNat = i.toNat + 1 := by
          rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
        have := poolIndexWord_eq pools id (pools.toArray.size - (i + 1).toNat) (i + 1) rfl
          (by omega)
        rw [this, h1, Option.map_map]
        congr 1; funext j; simp only [Function.comp_apply]; omega
    · have he : i.toNat = pools.toArray.size := by omega
      rw [poolIndexWord, dite_eq_right hi, he,
        show pools.toArray.size = pools.toArray.toList.length by simp, List.drop_length]
      simp
  termination_by n => n
  decreasing_by
    all_goals (have := pools.size_lt; subst hn
               rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]; omega)

/-- **`poolIndexOf?` is the word walk**: the index it answers, when below the
pools' count. -/
theorem poolIndexOf?_eq_word (pools : IdPools) (id : SeLe4n.ObjId) :
    poolIndexOf? pools id =
      if poolIndexWord pools id 0 < pools.toArray.size
        then some (poolIndexWord pools id 0) else none := by
  rw [poolIndexWord_eq pools id _ 0 rfl (by simp)]
  rcases pools with ⟨⟨l⟩, _⟩
  simp [poolIndexOf?]

/-- **`poolIndexOf?` as compiled**: the word walk, its answer wrapped, so
every body that still reads `poolIndexOf?` runs the closure-free walk
(`poolIndexOf?_eq_code`); the kernel's draws and returns read the word itself
(`windowObjIdCode` and its siblings below). -/
@[inline] def poolIndexOfCode (pools : IdPools) (id : SeLe4n.ObjId) : Option Nat :=
  let w := poolIndexWord pools id 0
  if w < pools.toArray.size then some w else none

@[csimp] theorem poolIndexOf?_eq_code : @poolIndexOf? = @poolIndexOfCode := by
  funext pools id; exact poolIndexOf?_eq_word pools id

/-- **A bound on every id a window carved out of `untypedId` draws**: the end
of the range of the pool that holds the untyped's id, and at least `1`, past
the sentinel (id 0) a window reads beyond the pool's free ids
(`windowObjId_lt_windowIdBound`).  It bounds every child id below `2 ^ 32`
(`windowIdBound_lt_two_pow_32`), the width a ring link stores.  Proofs read it;
nothing compiled does. -/
noncomputable def windowIdBound (pools : IdPools) (untypedId : SeLe4n.ObjId) : Nat :=
  match poolIndexOf? pools untypedId with
  | none => 1
  | some k => match pools[k]? with
    | none => 1
    | some p => max 1 (p.base + p.size)

/-- **The id object `i` of a window carved out of the untyped `untypedId`
draws**: entry `i` below the top of the pool whose range holds the untyped's
id, or `none` when no range holds it or the pool has fewer than `i + 1` free
ids. -/
noncomputable def drawnObjId? (pools : IdPools) (untypedId : SeLe4n.ObjId) (i : Nat) :
    Option SeLe4n.ObjId :=
  match poolIndexOf? pools untypedId with
  | none => none
  | some k => match pools[k]? with
    | none => none
    | some p => p.peek i

/-- **The pools once a window of `n` objects carved out of `untypedId` has
drawn its ids**: that pool popped `n` times, every other as it was.
`Array.modify` takes the pool out of the array before it pops it, so a
uniquely held array is updated in place. -/
noncomputable def drawObjIds (pools : IdPools) (untypedId : SeLe4n.ObjId) (n : Nat) :
    IdPools :=
  match poolIndexOf? pools untypedId with
  | none => pools
  | some k => pools.modify k (·.popN n)

/-- **The pools once the deleted object `x`'s id is returned**: pushed onto
the pool whose range holds it, when it is not already free there
(`ObjIdPool.push`, a constant-time membership read), every other pool as it
was.  `Array.modify` updates a uniquely held array in place. -/
noncomputable def returnObjId (pools : IdPools) (x : SeLe4n.ObjId) : IdPools :=
  match poolIndexOf? pools x with
  | none => pools
  | some k => pools.modify k (·.push x)

/-- **The pools once object `x` is left stranded** (`ObjIdPool.stranded`): the
pool whose range holds it is marked, every other as it was. -/
noncomputable def strandObjId (pools : IdPools) (x : SeLe4n.ObjId) : IdPools :=
  match poolIndexOf? pools x with
  | none => pools
  | some k => pools.modify k ObjIdPool.strand

/-- **Whether the range holding `id` has a stranded object**
(`ObjIdPool.stranded`); an id outside every range is in none that has. -/
noncomputable def strandedAt (pools : IdPools) (id : SeLe4n.ObjId) : Bool :=
  match poolIndexOf? pools id with
  | none => false
  | some k => match pools[k]? with
    | none => false
    | some p => p.stranded

/-- **A window's drawn ids are distinct**: two positions drawing one id are one
position. -/
theorem drawnObjId?_injective {pools : IdPools} {untypedId x : SeLe4n.ObjId}
    {i j : Nat} (hi : drawnObjId? pools untypedId i = some x)
    (hj : drawnObjId? pools untypedId j = some x) : i = j := by
  unfold drawnObjId? at hi hj
  split at hi
  · cases hi
  · rename_i k _
    split at hi
    · cases hi
    · rename_i p hp
      simp only [*] at hj
      exact ObjIdPool.peek_injective hi hj

/-- **How many ids a window carved out of `untypedId` can draw**: the free ids
of the pool whose range holds the untyped's id, `0` when no range holds it. -/
noncomputable def drawableObjIds (pools : IdPools) (untypedId : SeLe4n.ObjId) : Nat :=
  match poolIndexOf? pools untypedId with
  | none => 0
  | some k => match pools[k]? with
    | none => 0
    | some p => p.available

/-- **The id object `i` of a window carved out of `untypedId` takes**: its draw
(`drawnObjId?`), read only below `drawableObjIds`, where it is always some id
(`drawnObjId?_eq_windowObjId`). -/
noncomputable def windowObjId (pools : IdPools) (untypedId : SeLe4n.ObjId) (i : Nat) :
    SeLe4n.ObjId :=
  (drawnObjId? pools untypedId i).getD SeLe4n.ObjId.sentinel

/-- Below `drawableObjIds`, a window's draw is some id: `windowObjId`'s. -/
theorem drawnObjId?_eq_windowObjId {pools : IdPools} {untypedId : SeLe4n.ObjId}
    {i : Nat} (h : i < drawableObjIds pools untypedId) :
    drawnObjId? pools untypedId i = some (windowObjId pools untypedId i) := by
  unfold windowObjId
  unfold drawableObjIds at h
  unfold drawnObjId?
  split
  · rename_i hk; rw [hk] at h; exact absurd h (Nat.not_lt_zero _)
  · rename_i k hk
    rw [hk] at h
    simp only at h ⊢
    split
    · rename_i hp; rw [hp] at h; exact absurd h (Nat.not_lt_zero _)
    · rename_i p hp
      rw [hp] at h
      simp only [ObjIdPool.available] at h
      unfold ObjIdPool.peek
      rw [ite_eq_left h]
      rfl

/-- **A window's ids are distinct** below `drawableObjIds`. -/
theorem windowObjId_injective {pools : IdPools} {untypedId : SeLe4n.ObjId}
    {i j : Nat} (hi : i < drawableObjIds pools untypedId) (hj : j < drawableObjIds pools untypedId)
    (h : windowObjId pools untypedId i = windowObjId pools untypedId j) : i = j :=
  drawnObjId?_injective (drawnObjId?_eq_windowObjId hi)
    ((drawnObjId?_eq_windowObjId hj).trans (congrArg some h.symm))

/-- **Every id a window draws is below `windowIdBound`**: a draw is a free id
of the pool, inside its range (`ObjIdPool.inRange`); past the pool's free ids
the window reads the sentinel, id 0. -/
theorem windowObjId_lt_windowIdBound (pools : IdPools) (untypedId : SeLe4n.ObjId)
    (i : Nat) : (windowObjId pools untypedId i).toNat < windowIdBound pools untypedId := by
  have h0 : SeLe4n.ObjId.sentinel.toNat = 0 := rfl
  unfold windowObjId drawnObjId? windowIdBound
  split
  · simp only [Option.getD_none, h0]; omega
  · split
    · simp only [Option.getD_none, h0]; omega
    · next p _ =>
      cases hy : p.peek i with
      | none => simp only [Option.getD_none, h0]; omega
      | some y =>
        have hR := p.inRange y (ObjIdPool.peek_mem hy)
        simp only [Option.getD_some]
        omega

-- ============================================================================
-- The compiled forms: closure-free and `Option`-free
-- ============================================================================

/-- **`windowObjId` as compiled**: the word walk's pool, its entry `i` below
the top read in place, the sentinel past either end (`windowObjId_eq_code`). -/
@[inline] def windowObjIdCode (pools : IdPools) (untypedId : SeLe4n.ObjId)
    (i : Nat) : SeLe4n.ObjId :=
  let k := poolIndexWord pools untypedId 0
  if hk : k < pools.toArray.size then
    let p := pools[k]
    if i < p.count then stackId p.stack (p.topIndexW i.toUInt32) else SeLe4n.ObjId.sentinel
  else SeLe4n.ObjId.sentinel

@[csimp] theorem windowObjId_eq_code : @windowObjId = @windowObjIdCode := by
  funext pools u i
  unfold windowObjId windowObjIdCode drawnObjId?
  rw [poolIndexOf?_eq_word]
  by_cases hk : poolIndexWord pools u 0 < pools.toArray.size
  · simp only [ite_eq_left hk, dite_eq_left hk, IdPools.getElem?_eq_getElem pools hk, ObjIdPool.peek]
    split
    · next hi =>
      rw [ObjIdPool.topIndexW_eq _ (by rw [ObjIdPool.toUInt32_toNat_of_lt_count _ hi]; exact hi),
        ObjIdPool.toUInt32_toNat_of_lt_count _ hi]; rfl
    · rfl
  · simp only [ite_eq_right hk, dite_eq_right hk]; rfl

/-- **`windowObjId` at a word index** (WS-UC UC7): the window's loops count in
words, so the index is one and no number is made (`windowObjIdW_eq`). -/
@[inline] def windowObjIdW (pools : IdPools) (untypedId : SeLe4n.ObjId)
    (i : UInt64) : SeLe4n.ObjId :=
  let k := poolIndexWord pools untypedId 0
  if hk : k < pools.toArray.size then
    let p := pools[k]
    if i < p.countW.toUInt64 then stackId p.stack (p.topIndexW i.toUInt32)
    else SeLe4n.ObjId.sentinel
  else SeLe4n.ObjId.sentinel

theorem windowObjIdW_eq (pools : IdPools) (untypedId : SeLe4n.ObjId) (i : UInt64) :
    windowObjIdW pools untypedId i = windowObjId pools untypedId i.toNat := by
  rw [windowObjId_eq_code]
  unfold windowObjIdW windowObjIdCode
  dsimp only
  split
  · next hk =>
    have hc : pools[poolIndexWord pools untypedId 0].countW.toUInt64.toNat =
        pools[poolIndexWord pools untypedId 0].count := by
      rw [UInt32.toNat_toUInt64]; rfl
    by_cases hi : i.toNat < pools[poolIndexWord pools untypedId 0].count
    · have hi' : i < pools[poolIndexWord pools untypedId 0].countW.toUInt64 :=
        UInt64.lt_iff_toNat_lt.mpr (by rw [hc]; exact hi)
      have hj : i.toUInt32.toNat = i.toNat := by
        have hlt : pools[poolIndexWord pools untypedId 0].count < 2 ^ 32 :=
          UInt32.toNat_lt _
        rw [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (by omega)]
      have hj' : i.toNat.toUInt32 = i.toUInt32 := UInt32.toNat_inj.mp (by
        rw [hj, ObjIdPool.toUInt32_toNat_of_lt_count _ hi])
      rw [ite_eq_left hi', ite_eq_left hi, hj']
    · have hi' : ¬ i < pools[poolIndexWord pools untypedId 0].countW.toUInt64 :=
        fun h => hi (by have := UInt64.lt_iff_toNat_lt.mp h; rw [hc] at this; exact this)
      rw [ite_eq_right hi', ite_eq_right hi]
  · rfl

/-- **`drawableObjIds` as compiled.** -/
@[inline] def drawableObjIdsCode (pools : IdPools) (untypedId : SeLe4n.ObjId) : Nat :=
  let k := poolIndexWord pools untypedId 0
  if hk : k < pools.toArray.size then pools[k].count else 0

@[csimp] theorem drawableObjIds_eq_code : @drawableObjIds = @drawableObjIdsCode := by
  funext pools u
  unfold drawableObjIds drawableObjIdsCode
  rw [poolIndexOf?_eq_word]
  by_cases hk : poolIndexWord pools u 0 < pools.toArray.size
  · simp only [ite_eq_left hk, dite_eq_left hk, IdPools.getElem?_eq_getElem pools hk]; rfl
  · simp only [ite_eq_right hk, dite_eq_right hk]

/-- **`drawableObjIds` as a word** (WS-UC UC7): the pool's count word, compared
with the window's count word. -/
@[inline] def drawableObjIdsW (pools : IdPools) (untypedId : SeLe4n.ObjId) : UInt64 :=
  let k := poolIndexWord pools untypedId 0
  if hk : k < pools.toArray.size then pools[k].countW.toUInt64 else 0

theorem drawableObjIdsW_toNat (pools : IdPools) (untypedId : SeLe4n.ObjId) :
    (drawableObjIdsW pools untypedId).toNat = drawableObjIds pools untypedId := by
  rw [drawableObjIds_eq_code]
  unfold drawableObjIdsW drawableObjIdsCode
  dsimp only
  split
  · rw [UInt32.toNat_toUInt64]; rfl
  · rfl

/-- WS-WQ WQ3.2: **every window id bound fits a 32-bit code**: a pool's range
ends below `2^32` (`ObjIdPool.fits`). -/
theorem windowIdBound_lt_two_pow_32 (pools : IdPools) (untypedId : SeLe4n.ObjId) :
    windowIdBound pools untypedId < 2 ^ 32 := by
  unfold windowIdBound
  split
  · decide
  · split
    · decide
    · next p _ => have := p.fits; omega

/-- **`drawObjIds` as compiled.** -/
@[noinline] def drawObjIdsCode (pools : IdPools) (untypedId : SeLe4n.ObjId) (n : Nat) :
    IdPools :=
  let k := poolIndexWord pools untypedId 0
  if k < pools.toArray.size then pools.modify k (·.popN n) else pools

@[csimp] theorem drawObjIds_eq_code : @drawObjIds = @drawObjIdsCode := by
  funext pools u n
  unfold drawObjIds drawObjIdsCode
  rw [poolIndexOf?_eq_word]
  by_cases hk : poolIndexWord pools u 0 < pools.toArray.size
  · simp only [ite_eq_left hk]
  · simp only [ite_eq_right hk]

/-- **`returnObjId` as compiled.** -/
@[noinline] def returnObjIdCode (pools : IdPools) (x : SeLe4n.ObjId) : IdPools :=
  let k := poolIndexWord pools x 0
  if k < pools.toArray.size then pools.modify k (·.push x) else pools

@[csimp] theorem returnObjId_eq_code : @returnObjId = @returnObjIdCode := by
  funext pools x
  unfold returnObjId returnObjIdCode
  rw [poolIndexOf?_eq_word]
  by_cases hk : poolIndexWord pools x 0 < pools.toArray.size
  · simp only [ite_eq_left hk]
  · simp only [ite_eq_right hk]

/-- **`strandObjId` as compiled.** -/
@[noinline] def strandObjIdCode (pools : IdPools) (x : SeLe4n.ObjId) : IdPools :=
  let k := poolIndexWord pools x 0
  if k < pools.toArray.size then pools.modify k ObjIdPool.strand else pools

@[csimp] theorem strandObjId_eq_code : @strandObjId = @strandObjIdCode := by
  funext pools x
  unfold strandObjId strandObjIdCode
  rw [poolIndexOf?_eq_word]
  by_cases hk : poolIndexWord pools x 0 < pools.toArray.size
  · simp only [ite_eq_left hk]
  · simp only [ite_eq_right hk]

/-- **`strandedAt` as compiled.** -/
@[inline] def strandedAtCode (pools : IdPools) (id : SeLe4n.ObjId) : Bool :=
  let k := poolIndexWord pools id 0
  if hk : k < pools.toArray.size then pools[k].stranded else false

@[csimp] theorem strandedAt_eq_code : @strandedAt = @strandedAtCode := by
  funext pools id
  unfold strandedAt strandedAtCode
  rw [poolIndexOf?_eq_word]
  by_cases hk : poolIndexWord pools id 0 < pools.toArray.size
  · simp only [ite_eq_left hk, dite_eq_left hk, IdPools.getElem?_eq_getElem pools hk]
  · simp only [ite_eq_right hk, dite_eq_right hk]

-- ============================================================================
-- What a draw, a return and a mark change of the pools
-- ============================================================================

/-- **The pools after a draw, pool by pool**: the untyped's pool drawn `n`
times, every other as it was. -/
theorem drawObjIds_getElem? (pools : IdPools) (untypedId : SeLe4n.ObjId) (n k : Nat) :
    (drawObjIds pools untypedId n)[k]? =
      (pools[k]?).map fun p => if poolIndexOf? pools untypedId = some k then p.popN n else p := by
  unfold drawObjIds
  split
  · next h => simp [h]
  · next k' h =>
    rw [IdPools.getElem?_modify, h]
    by_cases e : k' = k
    · subst e; simp
    · simp [e]

/-- **The pools after a return, pool by pool**: the pool whose range holds
`x` with `x` pushed, every other as it was. -/
theorem returnObjId_getElem? (pools : IdPools) (x : SeLe4n.ObjId) (k : Nat) :
    (returnObjId pools x)[k]? =
      (pools[k]?).map fun p => if poolIndexOf? pools x = some k then p.push x else p := by
  unfold returnObjId
  split
  · next h => simp [h]
  · next k' h =>
    rw [IdPools.getElem?_modify, h]
    by_cases e : k' = k
    · subst e; simp
    · simp [e]

/-- **A pool's range**, `(base, size)`. -/
@[inline] def ObjIdPool.extent (p : ObjIdPool) : Nat × Nat := (p.base, p.size)

/-- **A draw keeps every pool's range.** -/
theorem drawObjIds_extent (pools : IdPools) (untypedId : SeLe4n.ObjId) (n k : Nat) :
    ((drawObjIds pools untypedId n)[k]?).map ObjIdPool.extent = (pools[k]?).map ObjIdPool.extent := by
  rw [drawObjIds_getElem?, Option.map_map]
  congr 1; funext p; simp only [Function.comp_apply, ObjIdPool.extent]; split <;> simp

/-- **A return keeps every pool's range.** -/
theorem returnObjId_extent (pools : IdPools) (x : SeLe4n.ObjId) (k : Nat) :
    ((returnObjId pools x)[k]?).map ObjIdPool.extent = (pools[k]?).map ObjIdPool.extent := by
  rw [returnObjId_getElem?, Option.map_map]
  congr 1; funext p; simp only [Function.comp_apply, ObjIdPool.extent]; split <;> simp

/-- **The pools after a mark, pool by pool**: the pool whose range holds `x`
marked, every other as it was. -/
theorem strandObjId_getElem? (pools : IdPools) (x : SeLe4n.ObjId) (k : Nat) :
    (strandObjId pools x)[k]? =
      (pools[k]?).map fun p => if poolIndexOf? pools x = some k then p.strand else p := by
  unfold strandObjId
  split
  · next h => simp [h]
  · next k' h =>
    rw [IdPools.getElem?_modify, h]
    by_cases e : k' = k
    · subst e; simp
    · simp [e]

/-- **A mark keeps every pool's range.** -/
theorem strandObjId_extent (pools : IdPools) (x : SeLe4n.ObjId) (k : Nat) :
    ((strandObjId pools x)[k]?).map ObjIdPool.extent = (pools[k]?).map ObjIdPool.extent := by
  rw [strandObjId_getElem?, Option.map_map]
  congr 1; funext p; simp only [Function.comp_apply, ObjIdPool.extent]; split <;> simp

/-- **A mark keeps every pool's free ids.** -/
theorem strandObjId_free (pools : IdPools) (x : SeLe4n.ObjId) (k : Nat) :
    ((strandObjId pools x)[k]?).map ObjIdPool.free = (pools[k]?).map ObjIdPool.free := by
  rw [strandObjId_getElem?, Option.map_map]
  congr 1; funext p; simp only [Function.comp_apply]; split <;> simp

-- ============================================================================
-- How many ids the pools hold free
-- ============================================================================

/-- **WS-SX SX53.1 part 3 (D87): how many ids the pools hold free**, all ranges
together: the objects a retype can still add. -/
noncomputable def idPoolsFreeCount (pools : IdPools) : Nat :=
  (pools.toArray.toList.map fun p => p.free.size).sum

/-- A sum over a list with one entry rewritten moves by that entry's change. -/
theorem sum_map_modify {α : Type} (g : α → Nat) (f : α → α) :
    ∀ (l : List α) (k : Nat) (p : α), l[k]? = some p →
      ((l.modify k f).map g).sum + g p = (l.map g).sum + g (f p)
  | [], _, _, h => by simp at h
  | a :: l, 0, p, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.modify_zero_cons, List.map_cons, List.sum_cons]
    omega
  | a :: l, k + 1, p, h => by
    simp only [List.getElem?_cons_succ] at h
    have := sum_map_modify g f l k p h
    simp only [List.modify_succ_cons, List.map_cons, List.sum_cons]
    omega

/-- Popping `n` ids leaves `n` fewer free, or none. -/
theorem ObjIdPool.popN_free_size (p : ObjIdPool) (n : Nat) :
    (p.popN n).free.size = p.free.size - n := by
  rw [← Array.length_toList, ObjIdPool.popN_free_toList, List.length_take,
    Array.length_toList]
  omega

/-- A return frees at most the one id it returns. -/
theorem ObjIdPool.push_free_size_le (p : ObjIdPool) (x : SeLe4n.ObjId) :
    (p.push x).free.size ≤ p.free.size + 1 := by
  rw [ObjIdPool.push_free]
  split
  · rw [Array.size_push]; exact Nat.le_refl _
  · omega

/-- **A window's draw takes exactly its ids out of the pools**: below
`drawableObjIds`, the pools hold `n` fewer free ids. -/
theorem drawObjIds_freeCount {pools : IdPools} {untypedId : SeLe4n.ObjId} {n : Nat}
    (h : n ≤ drawableObjIds pools untypedId) :
    idPoolsFreeCount (drawObjIds pools untypedId n) + n = idPoolsFreeCount pools := by
  unfold drawableObjIds at h
  unfold drawObjIds idPoolsFreeCount
  split
  · next hk => rw [hk] at h; simp only [Nat.le_zero] at h; subst h; rfl
  · next k hk =>
    rw [hk] at h
    simp only at h
    rw [IdPools.modify_toArray, Array.toList_modify]
    cases hp : pools[k]? with
    | none =>
      rw [hp] at h; simp only [Nat.le_zero] at h; subst h
      rw [List.modify_eq_self (by
        have := Array.getElem?_eq_none_iff.mp hp; simpa using this)]
      rfl
    | some p =>
      rw [hp] at h
      simp only [ObjIdPool.available, ← ObjIdPool.free_size] at h
      have hl : pools.toArray.toList[k]? = some p := by simpa using hp
      have := sum_map_modify (fun q : ObjIdPool => q.free.size) (·.popN n) pools.toArray.toList k p hl
      simp only [ObjIdPool.popN_free_size] at this
      omega

/-- **A return frees at most the id it returns.** -/
theorem returnObjId_freeCount_le (pools : IdPools) (x : SeLe4n.ObjId) :
    idPoolsFreeCount (returnObjId pools x) ≤ idPoolsFreeCount pools + 1 := by
  unfold returnObjId idPoolsFreeCount
  split
  · omega
  · next k _ =>
    rw [IdPools.modify_toArray, Array.toList_modify]
    cases hp : pools.toArray.toList[k]? with
    | none =>
      rw [List.modify_eq_self (by simpa using List.getElem?_eq_none_iff.mp hp)]
      omega
    | some p =>
      have h1 : ((pools.toArray.toList.modify k (·.push x)).map (fun q : ObjIdPool => q.free.size)).sum +
          p.free.size =
          (pools.toArray.toList.map (fun q : ObjIdPool => q.free.size)).sum + (p.push x).free.size :=
        sum_map_modify (fun q : ObjIdPool => q.free.size) (·.push x) pools.toArray.toList k p hp
      have := ObjIdPool.push_free_size_le p x
      omega

/-- **A mark frees no id.** -/
theorem strandObjId_freeCount (pools : IdPools) (x : SeLe4n.ObjId) :
    idPoolsFreeCount (strandObjId pools x) = idPoolsFreeCount pools := by
  have h : (strandObjId pools x).toArray.toList.map ObjIdPool.free =
      pools.toArray.toList.map ObjIdPool.free :=
    List.ext_getElem? fun k => by
      simpa only [List.getElem?_map, Array.getElem?_toList, IdPools.getElem?_toArray] using strandObjId_free pools x k
  have hf : ∀ l : List ObjIdPool, l.map (fun p => p.free.size) =
      (l.map ObjIdPool.free).map Array.size := fun l => by rw [List.map_map]; rfl
  unfold idPoolsFreeCount; rw [hf, hf, h]

end SeLe4n.Model
