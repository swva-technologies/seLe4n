-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Model.Object

/-!
# The object store

`SystemState.objects` has the type `ObjectStore`: an array indexed by object
id, whose slot `i` holds the object with id `i`, if any, beside the count of
occupied slots (WS-SX SX53.3 part 3.7.4.13).  A lookup reads one slot, a write
to a present id rewrites that slot's cell in place, and no write moves another
object, so there is no hashing, probing or displacement to reason about.

Readers and writers use this interface: a lookup `s[id]?`, a write
`s.insert id obj`, the store's well-formedness `s.invExt` (the count is the
number of occupied slots), and what a lookup reads after a write
(`getElem?_insert_self`, `getElem?_insert_ne`, the two together
`getElem?_insert`), that a write keeps the store well-formed (`invExt_insert`,
and `invExtK_insert` with room to spare), that an update in place of a present
object is the write of its new value (`modify_of_getElem?`), what a lookup reads
after one (`getElem?_mapValueAt`) and after a removal (`getElem?_erase_self`).

A write never refuses.  It grows the array only when the id lies past it, or
when the id is absent and the write would fill the last free slot: the boot
sizes the store past every id a deployed kernel stores
(`SystemState.objectIndexBounded`, `SystemState.tablesPresized`), so a kernel
write never grows it (`insert_eq_insertNoResize_of_room`).  The test harness
may build stores of any size holding any ids; a write there grows the array to
fit.

**Allocation.**  A lookup returns the slot's own `Option KernelObject` cell.  A
write to a present id, and every in-place update, rewrites that cell through
`Array.modify` and `Option.map`, which reuse the cell and the array when each is
the only reference.  Only a write to an empty slot builds a cell (the carve's
entry in the store), and only a growth builds an array.
-/

namespace SeLe4n.Model

/-- **No slot past the ids holds an object**: an id is a 64-bit word, so a slot
at `2^64` or above names no id, and every write lands below it. -/
def ObjectStore.HighNone (a : Array (Option KernelObject)) : Prop :=
  ∀ i (h : i < a.size), 2 ^ 32 ≤ i → a[i] = none

theorem ObjectStore.HighNone.set {a : Array (Option KernelObject)} (h : HighNone a) {i : Nat}
    (hi : i < 2 ^ 32) (v : Option KernelObject) (hs : i < a.size) : HighNone (a.set i v hs) := by
  intro j hj hle
  simp only [Array.getElem_set]
  split
  · omega
  · exact h j (by simpa using hj) hle

theorem ObjectStore.HighNone.modify {a : Array (Option KernelObject)} (h : HighNone a) {i : Nat}
    (hi : i < 2 ^ 32) (g : Option KernelObject → Option KernelObject) :
    HighNone (a.modify i g) := by
  intro j hj hle
  simp only [Array.getElem_modify]
  split
  · omega
  · exact h j (by simpa using hj) hle

theorem ObjectStore.HighNone.replicate (n : Nat) :
    HighNone (Array.replicate n (none : Option KernelObject)) := by
  intro j hj _; simp

theorem ObjectStore.HighNone.append_replicate {a : Array (Option KernelObject)} (h : HighNone a)
    (n : Nat) : HighNone (a ++ Array.replicate n none) := by
  intro j hj hle
  rw [Array.getElem_append]
  split
  · exact h j _ hle
  · simp

/-- The kernel's object store: slot `i` holds the object whose id is `i`. -/
structure ObjectStore where
  /-- The slots, one per id below the store's capacity. -/
  slots : Array (Option KernelObject)
  /-- The number of slots (the array's size, kept beside it so an in-place
  update keeps it definitionally). -/
  cap : Nat
  /-- The array has `cap` slots. -/
  hCap : slots.size = cap
  /-- No slot past the ids holds an object. -/
  hHigh : ObjectStore.HighNone slots

namespace ObjectStore

/-- The object stored at `id`, if any: the slot's own cell.  Irreducible, so a
reader reasons through the lemmas below and never unfolds the array. -/
@[inline, irreducible] def get? (s : ObjectStore) (id : SeLe4n.ObjId) : Option KernelObject :=
  if h : id.val < s.cap then s.slots[id.val]'(s.hCap ▸ h) else none

/-- An id's slot number, out of line.  The compiled store reads and writes
index the array by the id's machine word (`get?_eq_impl`, `mapValueAt_eq_impl`)
and come here only for an id that word does not place: one at or past the
array's end, or one wider than the platform's index word.  The conversion of a
64-bit word to a natural number is then written once, here, rather than at every
reader. -/
@[noinline] def slotIndex (id : SeLe4n.ObjId) : Nat := id.val

/-- `slotIndex` is the id's number. -/
theorem slotIndex_eq (id : SeLe4n.ObjId) : slotIndex id = id.val := rfl

/-- An id's machine word names slot `i` when it converts to the platform's
index word and back unchanged. -/
theorem usize_toNat_of_toUInt64 {id : SeLe4n.ObjId} (h : id.word64.toUSize.toUInt64 = id.word64) :
    id.word64.toUSize.toNat = id.val := by
  have := congrArg UInt64.toNat h
  have h2 : id.word64.toUSize.toNat = id.word64.toNat := by simp
  exact h2

/-- **`get?` as compiled**: the slot is read by the id's machine word
(`Array.uget`), so a lookup converts no word to a natural number; only an id the
word does not place goes through `slotIndex` (`get?_eq_impl`). -/
@[inline] def getImpl (s : ObjectStore) (id : SeLe4n.ObjId) : Option KernelObject :=
  let i := id.word64.toUSize
  if h : i.toUInt64 = id.word64 ∧ i < s.slots.usize then s.slots.uget i (usize_lt_array_size h.2)
  else
    let n := slotIndex id
    if h : n < s.slots.size then s.slots[n] else none

@[csimp] theorem get?_eq_impl : @get? = @getImpl := by
  funext s id
  unfold get? getImpl
  dsimp only
  by_cases h : id.word64.toUSize.toUInt64 = id.word64 ∧ id.word64.toUSize < s.slots.usize
  · rw [dite_eq_left h]
    have hv := usize_toNat_of_toUInt64 h.1
    have hl : id.val < s.cap := s.hCap ▸ hv ▸ usize_lt_array_size h.2
    rw [dite_eq_left hl]
    simp only [Array.uget, hv]
  · rw [dite_eq_right h, slotIndex_eq]
    by_cases hl : id.val < s.cap
    · rw [dite_eq_left hl, dite_eq_left (s.hCap ▸ hl)]
    · rw [dite_eq_right hl, dite_eq_right (s.hCap ▸ hl)]

/-- **A read by an id's zero-extended word**, out of line: the compiled form of
every typed read (`SystemState.objectEntry?`).  It takes the 64-bit word rather
than the id, so the zero extension happens where the id is loaded, which costs
nothing, and not on entry, where a 32-bit argument's upper half is undefined and
would cost an instruction on every read.  An id's word always converts to the
platform's index word and back, so only an id at or past the array's end
leaves the first arm (`getWord?_word64`). -/
@[noinline] def getWord? (s : ObjectStore) (w : UInt64) : Option KernelObject :=
  let i := w.toUSize
  if h : i.toUInt64 = w ∧ i < s.slots.usize then s.slots.uget i (usize_lt_array_size h.2)
  else if w < 0x100000000 then
    let n := slotIndex ⟨w.toUInt32⟩
    if h : n < s.slots.size then s.slots[n] else none
  else none

/-- `getWord?` at an id's word is `get?`. -/
theorem getWord?_word64 (s : ObjectStore) (id : SeLe4n.ObjId) : s.getWord? id.word64 = s.get? id := by
  rw [get?_eq_impl]
  unfold getWord? getImpl
  dsimp only
  by_cases h : id.word64.toUSize.toUInt64 = id.word64 ∧ id.word64.toUSize < s.slots.usize
  · rw [dite_eq_left h, dite_eq_left h]
  · rw [dite_eq_right h, dite_eq_right h]
    have hw : id.word64 < 0x100000000 := by
      rw [UInt64.lt_iff_toNat_lt]; simpa [SeLe4n.ObjId.word64] using id.word.toNat_lt_size
    have hid : (⟨id.word64.toUInt32⟩ : SeLe4n.ObjId) = id := by
      cases id; simp [SeLe4n.ObjId.word64]
    rw [ite_eq_left hw, hid]

/-- Proof-bounded lookup (required by `GetElem?`). -/
instance : GetElem ObjectStore SeLe4n.ObjId KernelObject (fun s id => (s.get? id).isSome) where
  getElem s id h := (s.get? id).get h

/-- The lookup `s[id]?`. -/
instance : GetElem? ObjectStore SeLe4n.ObjId KernelObject (fun s id => (s.get? id).isSome) where
  getElem? s id := s.get? id
  getElem! s id := (s.get? id).getD default

/-- The bracket lookup is `get?`. -/
theorem getElem?_eq_get? (s : ObjectStore) (id : SeLe4n.ObjId) : s[id]? = s.get? id := rfl

/-- Whether the store holds an object at `id`, asked without reading it. -/
@[inline] def findsKey (s : ObjectStore) (id : SeLe4n.ObjId) : Bool :=
  match s.get? id with
  | some _ => true
  | none => false

/-- Rewrite the object at `id` by `f` in its cell, if one is stored there.
Compiled as `mapValueAtImpl`; this form is the specification only. -/
noncomputable def mapValueAt (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : ObjectStore :=
  ⟨s.slots.modify id.val (Option.map f), s.cap, by simp [s.hCap],
    s.hHigh.modify id.val_lt32 _⟩

/-- `f o`, out of line but specialised to each `f`: `applyCellUpdate` calls it
between taking the object out of its cell and putting it back, so the cell's
rebuild follows no branch of `f` and reuses the cell (a join after an inlined
`f`'s branches made a fresh cell on every rewrite). -/
@[noinline, specialize] def applyObjectUpdate (f : KernelObject → KernelObject) (o : KernelObject) :
    KernelObject :=
  f o

/-- The cell `f` makes of `cell`, out of line but specialised to each `f`.
`mapValueAtImpl` calls it after emptying the slot, so the cell arrives holding
its only reference and is rebuilt in place.  Inline, the cell's `isShared` test
sat before the slot was emptied (the compiler moves the emptying past the
`match` into its arm) and found the slot's own reference, which made a fresh
`some` cell on every rewrite. -/
@[noinline, specialize] def applyCellUpdate (f : KernelObject → KernelObject)
    (cell : Option KernelObject) : Option KernelObject :=
  match cell with
  | some o => some (applyObjectUpdate f o)
  | none => none

/-- **`mapValueAt` as compiled**: the slot holds `none` while `f` runs, so `f`
receives the cell's only reference on an exclusively owned store and rewrites
it in place.  `Array.modify` would build a monadic closure around the update;
this applies it directly, and is specialised to each `f`, so a capturing `f`
builds no closure (`mapValueAt_eq_impl`). -/
@[specialize] def mapValueAtImpl (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : ObjectStore :=
  let i := id.word64.toUSize
  if h : i.toUInt64 = id.word64 ∧ i < s.slots.usize then
    have hs : i.toNat < s.slots.size := usize_lt_array_size h.2
    have hv : i.toNat < 2 ^ 32 := usize_toNat_of_toUInt64 h.1 ▸ id.val_lt32
    if (s.slots.uget i hs).isSome then
      let cell := s.slots.uget i hs
      let slots := s.slots.uset i none hs
      ⟨slots.uset i (applyCellUpdate f cell) (by simp [slots, hs]), s.cap,
        by simp [slots, s.hCap], (s.hHigh.set hv _ hs).set hv _ _⟩
    else s
  else
    let n := slotIndex id
    have hv : n < 2 ^ 32 := id.val_lt32
    if h : n < s.slots.size then
      if s.slots[n].isSome then
        let cell := s.slots[n]
        let slots := s.slots.set n none h
        ⟨slots.set n (applyCellUpdate f cell) (by simp [slots, h]), s.cap,
          by simp [slots, s.hCap], (s.hHigh.set hv _ h).set hv _ _⟩
      else s
    else s

/-- An array whose slot `i` already holds what `g` makes of it is its own
rewrite. -/
private theorem modify_eq_self {a : Array (Option KernelObject)} {i : Nat}
    {g : Option KernelObject → Option KernelObject}
    (h : ∀ hi : i < a.size, g a[i] = a[i]) : a.modify i g = a := by
  apply Array.ext
  · simp
  · intro j h1 h2
    simp only [Array.getElem_modify]
    split
    · next e => subst e; exact h h2
    · rfl

/-- `mapValueAtImpl`'s rewrite at slot number `n`, for its proof. -/
private noncomputable def mapValueAtSlot (s : ObjectStore) (n : Nat) (hv : n < 2 ^ 32)
    (f : KernelObject → KernelObject) : ObjectStore :=
  if h : n < s.slots.size then
    if s.slots[n].isSome then
      let cell := s.slots[n]
      let slots := s.slots.set n none h
      ⟨slots.set n (applyCellUpdate f cell) (by simp [slots, h]), s.cap,
        by simp [slots, s.hCap], (s.hHigh.set hv _ h).set hv _ _⟩
    else s
  else s

private theorem mapValueAtSlot_congr (s : ObjectStore) {n m : Nat} (e : n = m)
    (hn : n < 2 ^ 32) (hm : m < 2 ^ 32) (f : KernelObject → KernelObject) :
    s.mapValueAtSlot n hn f = s.mapValueAtSlot m hm f := by
  subst e; rfl

/-- The compiled rewrite is the rewrite at the id's slot number, whichever
index reaches it. -/
private theorem mapValueAtImpl_eq_slot (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) :
    s.mapValueAtImpl id f = s.mapValueAtSlot id.val id.val_lt32 f := by
  unfold mapValueAtImpl
  dsimp only
  by_cases h : id.word64.toUSize.toUInt64 = id.word64 ∧ id.word64.toUSize < s.slots.usize
  · rw [dite_eq_left h]
    have hv := usize_toNat_of_toUInt64 h.1
    rw [← mapValueAtSlot_congr s hv (hv ▸ id.val_lt32) id.val_lt32 f]
    unfold mapValueAtSlot
    rw [dite_eq_left (usize_lt_array_size h.2)]
    rfl
  · rw [dite_eq_right h]; rfl

/-- The out-of-line cell rewrite is `Option.map`. -/
private theorem applyCellUpdate_eq_map (f : KernelObject → KernelObject)
    (cell : Option KernelObject) : applyCellUpdate f cell = cell.map f := by
  cases cell <;> rfl

@[csimp] theorem mapValueAt_eq_impl : @mapValueAt = @mapValueAtImpl := by
  funext s id f
  rw [mapValueAtImpl_eq_slot]
  unfold mapValueAt mapValueAtSlot
  simp only [applyCellUpdate_eq_map]
  by_cases h : id.val < s.slots.size
  · simp only [dite_eq_left h]
    by_cases hs : s.slots[id.val].isSome = true
    · simp only [hs, ite_true]
      congr 1
      apply Array.ext
      · simp
      · intro j h1 h2
        simp only [Array.getElem_set, Array.getElem_modify]
        split <;> simp_all
    · simp only [hs, Bool.false_eq_true, ite_false]
      have := modify_eq_self (a := s.slots) (i := id.val) (g := Option.map f)
        (fun hi => by
          cases hc : s.slots[id.val] with
          | none => rfl
          | some _ => simp [hc] at hs)
      simp only [this]
  · simp only [dite_eq_right h]
    have := modify_eq_self (a := s.slots) (i := id.val) (g := Option.map f)
      (fun hi => absurd hi h)
    simp only [this]

/-- Rewrite the object at `id` by `f`, if one is stored there (`mapValueAt`). -/
@[inline] def modify (s : ObjectStore) (id : SeLe4n.ObjId) (f : KernelObject → KernelObject) :
    ObjectStore :=
  s.mapValueAt id f

/-- Write `obj` at `id` without growing the store: a present id's cell is
rewritten in place, an empty slot below the capacity takes a new cell, and an id
past the capacity is left unwritten (`insert_eq_insertNoResize_of_room` says
when a write is this one).  Compiled as `insertNoResizeImpl`; this form is the
specification only. -/
noncomputable def insertNoResize (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject) :
    ObjectStore :=
  if h : id.val < s.slots.size then
    match s.slots[id.val] with
    | some _ => ⟨s.slots.modify id.val (Option.map fun _ => obj), s.cap, by simp [s.hCap],
        s.hHigh.modify id.val_lt32 _⟩
    | none => ⟨s.slots.set id.val (some obj), s.cap, by simp [s.hCap],
        s.hHigh.set id.val_lt32 _ h⟩
  else s

/-- `insertNoResizeImpl`'s write where the id's word is no machine index: through
the slot number (`slotIndex`).  Out of line, so the indexed write is compiled
alone. -/
@[noinline] def insertNoResizeCold (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject) :
    ObjectStore :=
  let n := slotIndex id
  have hv : n < 2 ^ 32 := id.val_lt32
  if h : n < s.slots.size then
    let cell := s.slots[n]
    let slots := s.slots.set n none h
    match cell with
    | some _ =>
      ⟨slots.set n (some obj) (by simp [slots, h]), s.cap,
        by simp [slots, s.hCap], (s.hHigh.set hv _ h).set hv _ _⟩
    | none =>
      ⟨slots.set n (some obj) (by simp [slots, h]), s.cap,
        by simp [slots, s.hCap], (s.hHigh.set hv _ h).set hv _ _⟩
  else s

/-- **`insertNoResize` as compiled**: a present id's cell is taken out of its
slot (the slot holds `none` meanwhile) and rewritten, so on an exclusively
owned store the cell is reused; `Array.modify` would build a monadic closure
around the update (`insertNoResize_eq_impl`). -/
@[noinline] def insertNoResizeImpl (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject) :
    ObjectStore :=
  let i := id.word64.toUSize
  if h : i.toUInt64 = id.word64 ∧ i < s.slots.usize then
    have hs : i.toNat < s.slots.size := usize_lt_array_size h.2
    have hv : i.toNat < 2 ^ 32 := usize_toNat_of_toUInt64 h.1 ▸ id.val_lt32
    let cell := s.slots.uget i hs
    let slots := s.slots.uset i none hs
    match cell with
    | some _ =>
      ⟨slots.uset i (some obj) (by simp [slots, hs]), s.cap,
        by simp [slots, s.hCap], (s.hHigh.set hv _ hs).set hv _ _⟩
    | none =>
      ⟨slots.uset i (some obj) (by simp [slots, hs]), s.cap,
        by simp [slots, s.hCap], (s.hHigh.set hv _ hs).set hv _ _⟩
  else s.insertNoResizeCold id obj

/-- `insertNoResizeImpl`'s write at slot number `n`, for its proof. -/
private noncomputable def insertNoResizeSlot (s : ObjectStore) (n : Nat) (hv : n < 2 ^ 32)
    (obj : KernelObject) : ObjectStore :=
  if h : n < s.slots.size then
    let cell := s.slots[n]
    let slots := s.slots.set n none h
    match cell with
    | some _ =>
      ⟨slots.set n (some obj) (by simp [slots, h]), s.cap,
        by simp [slots, s.hCap], (s.hHigh.set hv _ h).set hv _ _⟩
    | none =>
      ⟨slots.set n (some obj) (by simp [slots, h]), s.cap,
        by simp [slots, s.hCap], (s.hHigh.set hv _ h).set hv _ _⟩
  else s

private theorem insertNoResizeSlot_congr (s : ObjectStore) {n m : Nat} (e : n = m)
    (hn : n < 2 ^ 32) (hm : m < 2 ^ 32) (obj : KernelObject) :
    s.insertNoResizeSlot n hn obj = s.insertNoResizeSlot m hm obj := by
  subst e; rfl

private theorem insertNoResizeImpl_eq_slot (s : ObjectStore) (id : SeLe4n.ObjId)
    (obj : KernelObject) :
    s.insertNoResizeImpl id obj = s.insertNoResizeSlot id.val id.val_lt32 obj := by
  unfold insertNoResizeImpl
  dsimp only
  by_cases h : id.word64.toUSize.toUInt64 = id.word64 ∧ id.word64.toUSize < s.slots.usize
  · rw [dite_eq_left h]
    have hv := usize_toNat_of_toUInt64 h.1
    rw [← insertNoResizeSlot_congr s hv (hv ▸ id.val_lt32) id.val_lt32 obj]
    unfold insertNoResizeSlot
    rw [dite_eq_left (usize_lt_array_size h.2)]
    rfl
  · rw [dite_eq_right h]; rfl

@[csimp] theorem insertNoResize_eq_impl : @insertNoResize = @insertNoResizeImpl := by
  funext s id obj
  rw [insertNoResizeImpl_eq_slot]
  unfold insertNoResize insertNoResizeSlot
  by_cases h : id.val < s.slots.size
  · simp only [dite_eq_left h]
    generalize hv : s.slots[id.val] = cell
    cases cell with
    | some o =>
      dsimp only
      congr 1
      apply Array.ext
      · simp
      · intro j h1 h2
        simp only [Array.getElem_set, Array.getElem_modify]
        split <;> simp_all
    | none =>
      dsimp only
      congr 1
      apply Array.ext
      · simp
      · intro j h1 h2
        simp only [Array.getElem_set]
        split <;> simp_all
  · simp only [dite_eq_right h]

/-- WS-UC UC9: **write the cell `cell` at `id`** without growing the store: the
slot takes the cell itself, so a cell built elsewhere (a carve's, in its
untyped's range) is stored without boxing its object again.  `none` writes
nothing.  Compiled as `insertCellNoResizeImpl`; this form is the
specification only, and `insertNoResize` is its `some` case
(`insertCellNoResize_some`). -/
noncomputable def insertCellNoResize (s : ObjectStore) (id : SeLe4n.ObjId)
    (cell : Option KernelObject) : ObjectStore :=
  match cell with
  | some obj => s.insertNoResize id obj
  | none => s

/-- A `some` cell's write is the object's. -/
@[simp] theorem insertCellNoResize_some (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject) :
    s.insertCellNoResize id (some obj) = s.insertNoResize id obj := rfl

/-- `insertCellNoResizeImpl`'s write where the id's word is no machine index:
through the slot number (`slotIndex`), out of line. -/
@[noinline] def insertCellNoResizeCold (s : ObjectStore) (id : SeLe4n.ObjId)
    (cell : Option KernelObject) : ObjectStore :=
  let n := slotIndex id
  have hv : n < 2 ^ 32 := id.val_lt32
  if h : n < s.slots.size then
    ⟨s.slots.set n cell h, s.cap, by simp [s.hCap], s.hHigh.set hv _ h⟩
  else s

/-- **`insertCellNoResize` as compiled**: the slot is set to the cell it is
handed, which is never rebuilt (`insertCellNoResize_eq_impl`). -/
@[noinline] def insertCellNoResizeImpl (s : ObjectStore) (id : SeLe4n.ObjId)
    (cell : Option KernelObject) : ObjectStore :=
  match cell with
  | none => s
  | some _ =>
    let i := id.word64.toUSize
    if h : i.toUInt64 = id.word64 ∧ i < s.slots.usize then
      have hs : i.toNat < s.slots.size := usize_lt_array_size h.2
      have hv : i.toNat < 2 ^ 32 := usize_toNat_of_toUInt64 h.1 ▸ id.val_lt32
      ⟨s.slots.uset i cell hs, s.cap, by simp [s.hCap], s.hHigh.set hv _ hs⟩
    else s.insertCellNoResizeCold id cell

@[csimp] theorem insertCellNoResize_eq_impl :
    @insertCellNoResize = @insertCellNoResizeImpl := by
  funext s id cell
  cases cell with
  | none => rfl
  | some obj =>
    show s.insertNoResize id obj = _
    unfold insertNoResize insertCellNoResizeImpl
    dsimp only
    by_cases h : id.word64.toUSize.toUInt64 = id.word64 ∧ id.word64.toUSize < s.slots.usize
    · have hv := usize_toNat_of_toUInt64 h.1
      have hs : id.val < s.slots.size := hv ▸ usize_lt_array_size h.2
      rw [dite_eq_left h, dite_eq_left hs]
      generalize hc : s.slots[id.val] = old
      cases old with
      | some o =>
        dsimp only
        congr 1
        apply Array.ext
        · simp
        · intro j h1 h2
          simp only [Array.getElem_modify, Array.uset, Array.getElem_set, hv]
          split <;> simp_all
      | none =>
        dsimp only
        congr 1
        apply Array.ext
        · simp
        · intro j h1 h2
          simp only [Array.uset, Array.getElem_set, hv]
    · rw [dite_eq_right h]
      unfold insertCellNoResizeCold slotIndex
      dsimp only
      by_cases hs : id.val < s.slots.size
      · rw [dite_eq_left hs, dite_eq_left hs]
        generalize hc : s.slots[id.val] = old
        cases old with
        | some o =>
          dsimp only
          congr 1
          apply Array.ext
          · simp
          · intro j h1 h2
            simp only [Array.getElem_modify, Array.getElem_set]
            split <;> simp_all
        | none => rfl
      · rw [dite_eq_right hs, dite_eq_right hs]

/-- `a` followed by `k` empty slots. -/
noncomputable def appendNones (a : Array (Option KernelObject)) (k : Nat) : Array (Option KernelObject) :=
  a ++ Array.replicate k none

/-- `appendNones` as pushes onto the array it owns: no second array is built and
appended. -/
def appendNonesImpl (a : Array (Option KernelObject)) : Nat → Array (Option KernelObject)
  | 0 => a
  | k + 1 => appendNonesImpl (a.push none) k

theorem appendNonesImpl_eq (a : Array (Option KernelObject)) (k : Nat) :
    appendNonesImpl a k = a ++ Array.replicate k none := by
  induction k generalizing a with
  | zero => simp [appendNonesImpl]
  | succ k ih =>
    rw [appendNonesImpl, ih]
    apply Array.ext'
    simp only [Array.toList_append, Array.toList_push, Array.toList_replicate, List.append_assoc,
      List.singleton_append]
    rw [← List.replicate_succ, List.replicate_succ']

@[csimp] theorem appendNones_eq_impl : @appendNones = @appendNonesImpl := by
  funext a k
  rw [appendNonesImpl_eq]
  rfl

/-- The store with its array extended to `n` slots (no shorter than it was). -/
def grow (s : ObjectStore) (n : Nat) : ObjectStore :=
  ⟨appendNones s.slots (n - s.cap), s.cap + (n - s.cap), by simp [appendNones, s.hCap],
    s.hHigh.append_replicate _⟩

/-- Whether a write at `id` fits the store as it is: the id is below the
capacity.  An id's slot is its own, so a write below the capacity never needs
another. -/
@[inline] def fits (s : ObjectStore) (id : SeLe4n.ObjId) : Bool :=
  decide (id.val < s.cap)

/-- Whether `id` is below the capacity, asked of the id's machine word
(`fits_eq_impl`); only an id the word does not place goes through
`slotIndex`. -/
@[inline] def belowCapacity (s : ObjectStore) (id : SeLe4n.ObjId) : Bool :=
  let i := id.word64.toUSize
  if i.toUInt64 = id.word64 ∧ i < s.slots.usize then true else decide (slotIndex id < s.cap)

theorem belowCapacity_eq (s : ObjectStore) (id : SeLe4n.ObjId) :
    s.belowCapacity id = decide (id.val < s.cap) := by
  unfold belowCapacity
  dsimp only
  by_cases h : id.word64.toUSize.toUInt64 = id.word64 ∧ id.word64.toUSize < s.slots.usize
  · rw [ite_eq_left h]
    have hv := usize_toNat_of_toUInt64 h.1
    have hl : id.val < s.cap := s.hCap ▸ hv ▸ usize_lt_array_size h.2
    simp [hl]
  · rw [ite_eq_right h, slotIndex_eq]

/-- **`fits` as compiled**: the capacity test asks the id's machine word. -/
@[inline] def fitsImpl (s : ObjectStore) (id : SeLe4n.ObjId) : Bool :=
  s.belowCapacity id

@[csimp] theorem fits_eq_impl : @fits = @fitsImpl := by
  funext s id
  unfold fits fitsImpl
  rw [belowCapacity_eq]

/-- The capacity a write at `id` that does not fit grows the store to. -/
def grownCapacity (s : ObjectStore) (id : SeLe4n.ObjId) : Nat :=
  max (2 * s.cap) (slotIndex id + 1)

/-- Write `obj` at `id`, growing the store first when the write does not fit
(`fits`).  Out of line, as `insertNoResize` is. -/
@[noinline] def insert (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject) : ObjectStore :=
  if s.fits id then s.insertNoResize id obj
  else (s.grow (s.grownCapacity id)).insertNoResize id obj

/-- `erase` where the id's word is no machine index: through the slot number
(`slotIndex`), out of line as `insertNoResizeCold` is. -/
@[noinline] def eraseCold (s : ObjectStore) (id : SeLe4n.ObjId) : ObjectStore :=
  let n := slotIndex id
  have hv : n < 2 ^ 32 := id.val_lt32
  if h : n < s.slots.size then
    match s.slots[n] with
    | some _ => ⟨s.slots.set n none, s.cap, by simp [s.hCap], s.hHigh.set hv _ h⟩
    | none => s
  else s

/-- Remove the object at `id`, if one is stored there.  Out of line, as
`insertNoResize` is. -/
@[noinline] def erase (s : ObjectStore) (id : SeLe4n.ObjId) : ObjectStore :=
  let i := id.word64.toUSize
  if h : i.toUInt64 = id.word64 ∧ i < s.slots.usize then
    have hs : i.toNat < s.slots.size := usize_lt_array_size h.2
    have hv : i.toNat < 2 ^ 32 := usize_toNat_of_toUInt64 h.1 ▸ id.val_lt32
    match s.slots.uget i hs with
    | some _ => ⟨s.slots.uset i none hs, s.cap, by simp [s.hCap],
        s.hHigh.set hv _ hs⟩
    | none => s
  else s.eraseCold id

/-- `erase` at slot number `n`, for its proofs. -/
private noncomputable def eraseSlot (s : ObjectStore) (n : Nat) (hv : n < 2 ^ 32) : ObjectStore :=
  if h : n < s.slots.size then
    match s.slots[n] with
    | some _ => ⟨s.slots.set n none, s.cap, by simp [s.hCap], s.hHigh.set hv _ h⟩
    | none => s
  else s

private theorem eraseSlot_congr (s : ObjectStore) {n m : Nat} (e : n = m)
    (hn : n < 2 ^ 32) (hm : m < 2 ^ 32) : s.eraseSlot n hn = s.eraseSlot m hm := by
  subst e; rfl

/-- A removal is the removal at the id's slot number, whichever index reaches it. -/
private theorem erase_eq_slot (s : ObjectStore) (id : SeLe4n.ObjId) :
    s.erase id = s.eraseSlot id.val id.val_lt32 := by
  unfold erase
  dsimp only
  by_cases h : id.word64.toUSize.toUInt64 = id.word64 ∧ id.word64.toUSize < s.slots.usize
  · rw [dite_eq_left h]
    have hv := usize_toNat_of_toUInt64 h.1
    rw [← eraseSlot_congr s hv (hv ▸ id.val_lt32) id.val_lt32]
    unfold eraseSlot
    rw [dite_eq_left (usize_lt_array_size h.2)]
    rfl
  · rw [dite_eq_right h]; rfl

/-- The number of ids the store has slots for. -/
@[inline] def capacity (s : ObjectStore) : Nat := s.cap

/-- The step a walk over the slots takes at slot `i`. -/
@[inline] def foldStep {γ : Type} (s : ObjectStore) (f : γ → SeLe4n.ObjId → KernelObject → γ)
    (acc : γ) (i : Fin s.slots.size) : γ :=
  match s.slots[i] with
  | some o => f acc (SeLe4n.ObjId.ofNat i.val) o
  | none => acc

/-- Fold `f` over the stored objects, in id order (an index loop: no list is
built). -/
@[inline] def fold {γ : Type} (s : ObjectStore) (init : γ)
    (f : γ → SeLe4n.ObjId → KernelObject → γ) : γ :=
  Fin.foldl s.slots.size (s.foldStep f) init

/-- The stored objects with their ids, in descending id order (the walk's
order reversed: `fold_eq_toList_reverse_foldl`). -/
@[inline] def toList (s : ObjectStore) : List (SeLe4n.ObjId × KernelObject) :=
  s.fold [] (fun acc k v => (k, v) :: acc)

/-- The stored objects with their ids, in id order: what a walk visits. -/
noncomputable def entries (s : ObjectStore) : List (SeLe4n.ObjId × KernelObject) :=
  (List.range s.slots.size).filterMap fun i =>
    if i < 2 ^ 32 then (s.get? (SeLe4n.ObjId.ofNat i)).map fun o => (SeLe4n.ObjId.ofNat i, o)
    else none

/-- The ids of the stored objects, in id order. -/
noncomputable def keys (s : ObjectStore) : List SeLe4n.ObjId := s.entries.map Prod.fst

/-- The number of occupied slots, for proofs: the stored objects counted. -/
noncomputable def count (s : ObjectStore) : Nat := s.entries.length

/-- The number of objects stored. -/
noncomputable def size (s : ObjectStore) : Nat := s.count

/-- The store's well-formedness: the count is the number of occupied slots.
It holds of every store (`invExt_holds`): the count is that number by
definition. -/
def invExt (s : ObjectStore) : Prop := s.count = s.entries.length

/-- Every store is well-formed: its count is its stored objects counted. -/
theorem invExt_holds (s : ObjectStore) : s.invExt := rfl

/-- The store's well-formedness with its slots counted: no more objects than
slots, and at least four slots. -/
def invExtK (s : ObjectStore) : Prop := s.invExt ∧ s.size ≤ s.capacity ∧ 4 ≤ s.capacity

/-- An empty store with `cap` slots. -/
def empty (cap : Nat) (_h : 4 ≤ cap) : ObjectStore :=
  ⟨Array.replicate cap none, cap, Array.size_replicate, ObjectStore.HighNone.replicate cap⟩

/-- An empty store with `cap` slots built where it is called, never a module
constant: the compiler would lift a closed `empty cap` into a constant the
module's initializer builds, and the first write into a constant copies its
whole array.  `never_extract` keeps each call where it is written.  The boot's
empty state is built through it (`SystemState.bootEmpty`). -/
@[noinline, never_extract]
def emptyFresh (cap : Nat) (h : 4 ≤ cap) : ObjectStore := empty cap h

/-- The empty store (sixteen slots). -/
instance : EmptyCollection ObjectStore := ⟨empty 16 (by decide)⟩

end ObjectStore

namespace ObjectStore

/-- A lookup reads the id's slot. -/
private theorem getElem?_slots (s : ObjectStore) (id : SeLe4n.ObjId) :
    s[id]? = if h : id.val < s.slots.size then s.slots[id.val] else none := by
  rw [getElem?_eq_get?]; unfold get?
  by_cases h : id.val < s.cap
  · rw [dite_eq_left h, dite_eq_left (s.hCap ▸ h)]
  · rw [dite_eq_right h, dite_eq_right (s.hCap ▸ h)]

/-- The capacity is the array's size. -/
private theorem capacity_eq (s : ObjectStore) : s.capacity = s.slots.size := s.hCap.symm

/-- A lookup after an in-place update maps the updated id's object and reads
every other id unchanged. -/
theorem getElem?_mapValueAt (s : ObjectStore) (id id' : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) :
    (s.mapValueAt id f)[id']? = if id == id' then s[id']?.map f else s[id']? := by
  rw [getElem?_slots, getElem?_slots]
  unfold mapValueAt
  by_cases hlt : id'.val < s.slots.size
  · rw [dite_eq_left (by simpa using hlt), dite_eq_left hlt]
    by_cases e : id = id'
    · subst e; simp [Array.getElem_modify]
    · have hv : id.val ≠ id'.val := fun h => e (SeLe4n.ObjId.val_inj.1 h)
      simp [Array.getElem_modify, hv, e]
  · rw [dite_eq_right (by simpa using hlt), dite_eq_right hlt]
    split <;> rfl

/-- A write to a present id is the in-place update to the written object. -/
theorem insertNoResize_of_some {s : ObjectStore} {id : SeLe4n.ObjId} {v : KernelObject}
    (h : s[id]? = some v) (obj : KernelObject) :
    s.insertNoResize id obj = s.mapValueAt id (fun _ => obj) := by
  rw [getElem?_slots] at h
  unfold insertNoResize mapValueAt
  split
  · next hl => rw [dite_eq_left hl] at h; rw [h]
  · next hl => rw [dite_eq_right hl] at h; cases h

/-- A write to an empty slot below the capacity fills it and counts it. -/
theorem insertNoResize_of_none {s : ObjectStore} {id : SeLe4n.ObjId}
    (hl : id.val < s.capacity) (h : s[id]? = none) (obj : KernelObject) :
    s.insertNoResize id obj =
      ⟨s.slots.set id.val (some obj) (s.hCap ▸ hl), s.cap, by simp [s.hCap],
        s.hHigh.set id.val_lt32 _ _⟩ := by
  have hl' : id.val < s.slots.size := s.capacity_eq ▸ hl
  rw [getElem?_slots, dite_eq_left hl'] at h
  unfold insertNoResize
  rw [dite_eq_left hl']; rw [h]

/-- A lookup after a write below the capacity: the written object at its own
id, and what it read before at any other. -/
theorem getElem?_insertNoResize (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject)
    (hl : id.val < s.capacity) (id' : SeLe4n.ObjId) :
    (s.insertNoResize id obj)[id']? = if id == id' then some obj else s[id']? := by
  cases hk : s[id]? with
  | some v =>
    rw [insertNoResize_of_some hk, getElem?_mapValueAt]
    by_cases e : id = id'
    · subst e; simp [hk]
    · simp [e]
  | none =>
    rw [insertNoResize_of_none hl hk, getElem?_slots, getElem?_slots]
    simp only [Array.size_set]
    have hl' : id.val < s.slots.size := s.capacity_eq ▸ hl
    by_cases e : id = id'
    · subst e; simp [hl']
    · have hv : id.val ≠ id'.val := fun h => e (SeLe4n.ObjId.val_inj.1 h)
      simp [Array.getElem_set, hv, e]

end ObjectStore

namespace ObjectStore

/-- What the walk lists at index `i`. -/
private noncomputable def entryAt (s : ObjectStore) (i : Nat) :
    Option (SeLe4n.ObjId × KernelObject) :=
  if i < 2 ^ 32 then (s.get? (SeLe4n.ObjId.ofNat i)).map fun o => (SeLe4n.ObjId.ofNat i, o)
  else none

/-- What the walk lists at index `i`, read off the slot: no slot past the ids
holds an object (`hHigh`). -/
private theorem entryAt_eq (s : ObjectStore) (i : Nat) :
    s.entryAt i =
      if h : i < s.slots.size then s.slots[i].map (fun o => (SeLe4n.ObjId.ofNat i, o)) else none := by
  unfold entryAt
  by_cases hWord : i < 2 ^ 32
  · rw [ite_eq_left hWord, ← getElem?_eq_get?, getElem?_slots, SeLe4n.ObjId.val_ofNat hWord]
    split <;> rfl
  · rw [ite_eq_right hWord]
    split
    · next h => rw [s.hHigh i h (by omega)]; rfl
    · rfl

/-- A listed entry's id is its index. -/
private theorem entryAt_fst {s : ObjectStore} {i : Nat} {p : SeLe4n.ObjId × KernelObject}
    (h : s.entryAt i = some p) : p.1.val = i := by
  unfold entryAt at h
  split at h
  · next hWord =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    exact SeLe4n.ObjId.val_ofNat hWord
  · cases h

private theorem entries_eq (s : ObjectStore) :
    s.entries = (List.range s.capacity).filterMap s.entryAt := by
  rw [capacity_eq]; rfl

/-- A store lists no more objects than it has slots. -/
theorem entries_length_le_capacity (s : ObjectStore) : s.entries.length ≤ s.capacity := by
  rw [entries_eq]
  exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)

/-- Past the capacity the walk lists nothing. -/
private theorem entryAt_of_le {s : ObjectStore} {i : Nat} (h : s.capacity ≤ i) :
    s.entryAt i = none := by
  have : ¬ i < s.slots.size := Nat.not_lt.2 (s.capacity_eq ▸ h)
  rw [entryAt_eq, dite_eq_right this]

/-- Listing past the capacity lists the same. -/
private theorem entries_eq_range {s : ObjectStore} {N : Nat} (hN : s.capacity ≤ N) :
    s.entries = (List.range N).filterMap s.entryAt := by
  rw [entries_eq]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [List.range_add, List.filterMap_append]
  suffices h : (List.map (s.capacity + ·) (List.range d)).filterMap s.entryAt = [] by
    rw [h, List.append_nil]
  rw [List.filterMap_eq_nil_iff]
  intro a ha
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
  exact entryAt_of_le (Nat.le_add_right _ _)

/-- Two stores that read alike list alike. -/
theorem entries_eq_of_getElem? {s s' : ObjectStore} (h : ∀ k : SeLe4n.ObjId, s[k]? = s'[k]?) :
    s.entries = s'.entries := by
  rw [entries_eq_range (Nat.le_max_left s.capacity s'.capacity),
    entries_eq_range (Nat.le_max_right s.capacity s'.capacity)]
  congr 1
  funext i
  unfold entryAt
  split
  · exact congrArg (Option.map _) (h _)
  · rfl

/-- An entry is listed exactly when the store holds it. -/
theorem mem_entries {s : ObjectStore} {k : SeLe4n.ObjId} {v : KernelObject} :
    (k, v) ∈ s.entries ↔ s[k]? = some v := by
  rw [entries_eq, List.mem_filterMap]
  constructor
  · rintro ⟨i, -, hi⟩
    unfold entryAt at hi
    split at hi
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hi
      obtain ⟨o, ho, rfl, rfl⟩ := hi
      rw [getElem?_eq_get?]; exact ho
    · cases hi
  · intro h
    refine ⟨k.val, ?_, ?_⟩
    · rw [List.mem_range, capacity_eq]
      rw [getElem?_slots] at h
      split at h
      · assumption
      · cases h
    · unfold entryAt
      rw [ite_eq_left k.val_lt32, SeLe4n.ObjId.ofNat_val, ← getElem?_eq_get?, h]; rfl

/-- The listed ids rise strictly. -/
theorem entries_keys_lt (s : ObjectStore) :
    s.entries.Pairwise (fun a b => a.1.val < b.1.val) := by
  rw [entries_eq]
  apply List.Pairwise.filterMap (R := (· < ·))
  · intro a a' hlt b hb b' hb'
    rw [entryAt_fst hb, entryAt_fst hb']; exact hlt
  · exact List.pairwise_lt_range

/-- The listed ids are distinct. -/
theorem entries_keys_nodup (s : ObjectStore) : (s.entries.map Prod.fst).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact (s.entries_keys_lt).imp fun h e => Nat.ne_of_lt h (congrArg SeLe4n.ObjId.val e)

/-- A fold is the left fold of the listed objects. -/
theorem fold_eq_foldl_entries {γ : Type} (s : ObjectStore) (init : γ)
    (f : γ → SeLe4n.ObjId → KernelObject → γ) :
    s.fold init f = s.entries.foldl (fun acc p => f acc p.1 p.2) init := by
  unfold fold
  rw [Fin.foldl_eq_finRange_foldl]
  have hstep : s.foldStep f = fun acc (i : Fin s.slots.size) =>
      match s.entryAt i.val with
      | some p => f acc p.1 p.2
      | none => acc := by
    funext acc i
    unfold foldStep
    rw [entryAt_eq, dite_eq_left i.isLt]
    cases s.slots[i] <;> rfl
  rw [hstep, entries_eq, capacity_eq]
  have hmap : (List.finRange s.slots.size).map Fin.val = List.range s.slots.size := by
    apply List.ext_getElem <;> simp
  show _ = (List.filterMap s.entryAt (List.range s.slots.size)).foldl _ init
  rw [← hmap]
  generalize List.finRange s.slots.size = l
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.filterMap_cons]
    cases s.entryAt a.val <;> simp [ih]

end ObjectStore

namespace ObjectStore

/-! ### Duplicate-free lists -/

private theorem count_of_nodup {α : Type} [DecidableEq α] {l : List α} (h : l.Nodup) (a : α) :
    l.count a = if a ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons b t ih =>
    rw [List.nodup_cons] at h
    rw [List.count_cons, ih h.2]
    by_cases hab : a = b
    · subst hab; simp [h.1]
    · have : (b == a) = false := by simp [Ne.symm hab]
      simp [hab, this]

/-- Two duplicate-free lists with the same members are permutations. -/
theorem _root_.SeLe4n.Model.perm_of_nodup_of_mem_iff {α : Type} [DecidableEq α] {l l' : List α}
    (h : l.Nodup) (h' : l'.Nodup) (hm : ∀ a, a ∈ l ↔ a ∈ l') : l.Perm l' := by
  rw [List.perm_iff_count]
  intro a
  rw [count_of_nodup h, count_of_nodup h']
  by_cases ha : a ∈ l
  · rw [ite_eq_left ha, ite_eq_left ((hm a).1 ha)]
  · rw [ite_eq_right ha, ite_eq_right (fun e => ha ((hm a).2 e))]

/-! ### The stored ids -/

/-- An id is listed exactly when the store holds it. -/
theorem mem_keys_iff {s : ObjectStore} {k : SeLe4n.ObjId} : k ∈ s.keys ↔ s[k]? ≠ none := by
  unfold keys
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨k', v⟩, hm, rfl⟩
    rw [mem_entries.1 hm]; simp
  · intro h
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h
    exact ⟨(k, v), mem_entries.2 hv, rfl⟩

/-- Each id is listed once. -/
theorem keys_nodup' (s : ObjectStore) : s.keys.Nodup := s.entries_keys_nodup

/-- Two stores holding the same ids list them as permutations. -/
private theorem keys_perm_of_present {s s' : ObjectStore}
    (h : ∀ k : SeLe4n.ObjId, s[k]? ≠ none ↔ s'[k]? ≠ none) : s.keys.Perm s'.keys :=
  perm_of_nodup_of_mem_iff s.keys_nodup' s'.keys_nodup' fun k => by
    rw [mem_keys_iff, mem_keys_iff]; exact h k

private theorem entries_length_eq_keys (s : ObjectStore) : s.entries.length = s.keys.length := by
  simp [keys]

/-- Two stores holding the same ids list as many. -/
private theorem entries_length_of_present {s s' : ObjectStore}
    (h : ∀ k : SeLe4n.ObjId, s[k]? ≠ none ↔ s'[k]? ≠ none) :
    s.entries.length = s'.entries.length := by
  rw [entries_length_eq_keys, entries_length_eq_keys]
  exact (keys_perm_of_present h).length_eq

/-- A store holding one id more than another lists one more. -/
private theorem entries_length_of_present_add {s s' : ObjectStore} {id : SeLe4n.ObjId}
    (hAbs : s[id]? = none)
    (h : ∀ k : SeLe4n.ObjId, s'[k]? ≠ none ↔ (k = id ∨ s[k]? ≠ none)) :
    s'.entries.length = s.entries.length + 1 := by
  rw [entries_length_eq_keys, entries_length_eq_keys]
  have hnd : (id :: s.keys).Nodup := by
    rw [List.nodup_cons]
    exact ⟨fun hm => mem_keys_iff.1 hm hAbs, s.keys_nodup'⟩
  have hp : s'.keys.Perm (id :: s.keys) :=
    perm_of_nodup_of_mem_iff s'.keys_nodup' hnd fun k => by
      rw [mem_keys_iff, h, List.mem_cons, mem_keys_iff]
  rw [hp.length_eq, List.length_cons]

end ObjectStore

namespace ObjectStore

/-! ### Growth -/

/-- A grown store reads as it did. -/
private theorem getElem?_grow (s : ObjectStore) (n : Nat) (k : SeLe4n.ObjId) :
    (s.grow n)[k]? = s[k]? := by
  rw [getElem?_slots, getElem?_slots]
  unfold grow appendNones
  by_cases hk : k.val < s.slots.size
  · rw [dite_eq_left (by simp; omega), dite_eq_left hk, Array.getElem_append_left hk]
  · rw [dite_eq_right hk]
    split
    · rw [Array.getElem_append_right (by omega)]; simp
    · rfl

private theorem capacity_grow (s : ObjectStore) (n : Nat) :
    (s.grow n).capacity = s.capacity + (n - s.capacity) := rfl

/-- What a write is: a write below the capacity of a store that reads as the
original, with its count and at least its capacity. -/
private theorem insert_spec (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject) :
    ∃ t : ObjectStore, (∀ k : SeLe4n.ObjId, t[k]? = s[k]?) ∧ t.count = s.count ∧ s.capacity ≤ t.capacity ∧
      id.val < t.capacity ∧ s.insert id obj = t.insertNoResize id obj ∧
      (s.fits id = true → t = s) ∧
      (s.fits id = false → 2 * s.capacity ≤ t.capacity) := by
  unfold insert
  by_cases hf : s.fits id = true
  · refine ⟨s, fun _ => rfl, rfl, Nat.le_refl _, ?_, by rw [ite_eq_left hf], fun _ => rfl,
      fun h => by rw [hf] at h; cases h⟩
    unfold fits at hf
    simpa only [decide_eq_true_eq, capacity] using hf
  · refine ⟨s.grow (s.grownCapacity id), getElem?_grow _ _,
      congrArg List.length (entries_eq_of_getElem? (getElem?_grow _ _)), ?_, ?_, by rw [ite_eq_right hf],
      fun h => absurd h hf, fun _ => ?_⟩
    · rw [capacity_grow]; omega
    · rw [capacity_grow]; unfold grownCapacity capacity; rw [slotIndex_eq]; omega
    · rw [capacity_grow]; unfold grownCapacity capacity; rw [slotIndex_eq]; omega

/-! ### Lookups after a write -/

/-- A lookup after a write: the written object at its own id, and what it
read before at any other. -/
theorem getElem?_insert' (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject)
    (id' : SeLe4n.ObjId) :
    (s.insert id obj)[id']? = if id == id' then some obj else s[id']? := by
  obtain ⟨t, hr, -, -, hl, he, -, -⟩ := insert_spec s id obj
  rw [he, getElem?_insertNoResize t id obj hl, hr]

/-- A lookup after a write: the written object at its own id, and what it
read before at any other. -/
theorem getElem?_insert (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject)
    (_hExt : s.invExt) (id' : SeLe4n.ObjId) :
    (s.insert id obj)[id']? = if id == id' then some obj else s[id']? :=
  s.getElem?_insert' id obj id'

/-- A lookup after a write to the same id reads the written object. -/
theorem getElem?_insert_self (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject)
    (_hExt : s.invExt) : (s.insert id obj)[id]? = some obj := by
  rw [getElem?_insert', ite_eq_left (beq_self_eq_true id)]

/-- A lookup after a write to a different id reads what it read before. -/
theorem getElem?_insert_ne (s : ObjectStore) {id id' : SeLe4n.ObjId} (obj : KernelObject)
    (hNe : id' ≠ id) (_hExt : s.invExt) : (s.insert id obj)[id']? = s[id']? := by
  rw [getElem?_insert', ite_eq_right (fun e => hNe (eq_of_beq e).symm)]

/-- A present id is one the store finds. -/
theorem findsKey_iff {s : ObjectStore} {id : SeLe4n.ObjId} : s.findsKey id = true ↔ s[id]? ≠ none := by
  show (match s.get? id with | some _ => true | none => false) = true ↔ s.get? id ≠ none
  cases s.get? id <;> simp

/-- A present id is one the store finds. -/
theorem findsKey_of_getElem? {s : ObjectStore} {id : SeLe4n.ObjId} {obj : KernelObject}
    (h : s[id]? = some obj) : s.findsKey id = true :=
  findsKey_iff.2 (by rw [h]; simp)

/-- A write to a present id fits the store. -/
private theorem fits_of_findsKey {s : ObjectStore} {id : SeLe4n.ObjId} (h : s.findsKey id = true) :
    s.fits id = true := by
  have hp := findsKey_iff.1 h
  rw [getElem?_slots] at hp
  unfold fits
  simp only [decide_eq_true_eq]
  rw [← s.hCap]
  split at hp
  · assumption
  · exact absurd rfl hp

/-- A write to a present id is the in-place update to the written object. -/
theorem insert_eq_mapValueAt_of_findsKey {s : ObjectStore} {id : SeLe4n.ObjId}
    (obj : KernelObject) (h : s.findsKey id = true) :
    s.insert id obj = s.mapValueAt id (fun _ => obj) := by
  have hp := findsKey_iff.1 h
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hp
  unfold insert
  rw [ite_eq_left (fits_of_findsKey h), insertNoResize_of_some hv]

end ObjectStore

namespace ObjectStore

/-- Two stores with the same slots are equal. -/
private theorem ext' {s s' : ObjectStore} (hs : s.slots.size = s'.slots.size)
    (hg : ∀ i (h : i < s.slots.size), s.slots[i] = s'.slots[i]'(hs ▸ h)) :
    s = s' := by
  have hcap : s.cap = s'.cap := by rw [← s.hCap, ← s'.hCap, hs]
  cases s; cases s'
  simp only [mk.injEq]
  exact ⟨Array.ext hs fun i h _ => hg i h, hcap⟩

/-- A write below the capacity counts the id when it was absent. -/
private theorem count_insertNoResize (t : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject)
    (hl : id.val < t.capacity) :
    (t.insertNoResize id obj).count = if t[id]? = none then t.count + 1 else t.count := by
  unfold count
  have hread := getElem?_insertNoResize t id obj hl
  split
  · next hAbs =>
    exact entries_length_of_present_add hAbs (fun k => by
      rw [hread]; by_cases e : id = k
      · subst e; simp
      · simp [e, Ne.symm e])
  · next hPres =>
    exact entries_length_of_present fun k => by
      rw [hread]; by_cases e : id = k
      · subst e; simp [hPres]
      · simp [e]

/-- A write keeps the store well-formed. -/
theorem invExt_insert (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject)
    (_hExt : s.invExt) : (s.insert id obj).invExt := invExt_holds _

/-- A write keeps the store well-formed with room to spare. -/
theorem invExtK_insert (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject)
    (hK : s.invExtK) : (s.insert id obj).invExtK := by
  refine ⟨invExt_insert s id obj hK.1, ?_, ?_⟩
  · show (s.insert id obj).count ≤ _
    rw [invExt_insert s id obj hK.1]
    exact entries_length_le_capacity _
  · obtain ⟨t, -, -, hcap, -, he, -, -⟩ := insert_spec s id obj
    rw [he]
    have hcapEq : (t.insertNoResize id obj).capacity = t.capacity := by
      unfold insertNoResize capacity; split
      · split <;> simp
      · rfl
    rw [hcapEq]; exact Nat.le_trans hK.2.2 hcap

end ObjectStore

namespace ObjectStore

/-- An in-place update keeps the store's capacity. -/
@[simp] theorem mapValueAt_capacity (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : (s.mapValueAt id f).capacity = s.capacity := by
  simp [mapValueAt, capacity]

/-- An in-place update keeps the store's count. -/
@[simp] theorem mapValueAt_size (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : (s.mapValueAt id f).size = s.size :=
  entries_length_of_present fun k => by rw [getElem?_mapValueAt]; split <;> simp

/-- Two in-place updates at different ids commute. -/
theorem mapValueAt_comm (s : ObjectStore) {id id' : SeLe4n.ObjId}
    (f g : KernelObject → KernelObject) (hNe : id ≠ id') :
    (s.mapValueAt id' g).mapValueAt id f = (s.mapValueAt id f).mapValueAt id' g := by
  have hv : id.val ≠ id'.val := fun h => hNe (SeLe4n.ObjId.val_inj.1 h)
  refine ext' (by simp [mapValueAt]) ?_
  intro i h
  simp only [mapValueAt, Array.getElem_modify]
  by_cases h1 : id.val = i <;> by_cases h2 : id'.val = i <;> simp_all

/-- Two in-place updates at one id are the update by their composition. -/
theorem mapValueAt_mapValueAt (s : ObjectStore) (id : SeLe4n.ObjId)
    (f g : KernelObject → KernelObject) :
    (s.mapValueAt id g).mapValueAt id f = s.mapValueAt id (f ∘ g) := by
  refine ext' (by simp [mapValueAt]) ?_
  intro i h
  simp only [mapValueAt, Array.getElem_modify]
  split <;> simp [Option.map_map]

/-- An in-place update at an absent id changes nothing. -/
theorem mapValueAt_of_getElem?_none {s : ObjectStore} {id : SeLe4n.ObjId}
    (h : s[id]? = none) (f : KernelObject → KernelObject) : s.mapValueAt id f = s := by
  rw [getElem?_slots] at h
  refine ext' (by simp [mapValueAt]) ?_
  intro i hi
  simp only [mapValueAt, Array.getElem_modify]
  split
  · next e => subst e; rw [dite_eq_left (by simpa [mapValueAt] using hi)] at h; rw [h]; rfl
  · rfl

/-- Two in-place updates agreeing on the present object are one update. -/
theorem mapValueAt_congr {s : ObjectStore} {id : SeLe4n.ObjId} {v : KernelObject}
    (h : s[id]? = some v) {F G : KernelObject → KernelObject} (hv : F v = G v) :
    s.mapValueAt id F = s.mapValueAt id G := by
  rw [getElem?_slots] at h
  refine ext' (by simp [mapValueAt]) ?_
  intro i hi
  simp only [mapValueAt, Array.getElem_modify]
  split
  · next e => subst e; rw [dite_eq_left (by simpa [mapValueAt] using hi)] at h; rw [h]; simp [hv]
  · rfl

/-- The identity update changes nothing. -/
theorem mapValueAt_id (s : ObjectStore) (k : SeLe4n.ObjId) : s.mapValueAt k id = s := by
  refine ext' (by simp [mapValueAt]) ?_
  intro i hi
  simp only [mapValueAt, Array.getElem_modify]
  split <;> simp

/-- An update is the in-place update. -/
theorem modify_eq_mapValueAt {s : ObjectStore} (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : s.modify id f = s.mapValueAt id f := rfl

/-- An update of a present object in place is the write of its new value. -/
theorem modify_of_getElem? {s : ObjectStore} {id : SeLe4n.ObjId} {obj : KernelObject}
    (h : s[id]? = some obj) (f : KernelObject → KernelObject) :
    s.modify id f = s.insert id (f obj) := by
  rw [insert_eq_mapValueAt_of_findsKey _ (findsKey_of_getElem? h), modify_eq_mapValueAt]
  exact mapValueAt_congr h rfl

/-- An update of an absent id changes nothing. -/
theorem modify_of_getElem?_none {s : ObjectStore} {id : SeLe4n.ObjId}
    (h : s[id]? = none) (f : KernelObject → KernelObject) : s.modify id f = s :=
  mapValueAt_of_getElem?_none h f

/-- Writing an id the object it already holds changes nothing. -/
theorem insert_eq_self_of_getElem? {s : ObjectStore} {id : SeLe4n.ObjId}
    {obj : KernelObject} (h : s[id]? = some obj) : s.insert id obj = s := by
  rw [insert_eq_mapValueAt_of_findsKey _ (findsKey_of_getElem? h)]
  exact (mapValueAt_congr h (F := fun _ => obj) (G := _root_.id) rfl).trans (mapValueAt_id s id)

/-- An in-place update keeps the store well-formed. -/
theorem invExt_mapValueAt (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) (_hExt : s.invExt) : (s.mapValueAt id f).invExt :=
  invExt_holds _

/-- An in-place update keeps the store well-formed with room to spare. -/
theorem invExtK_mapValueAt (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) (hK : s.invExtK) : (s.mapValueAt id f).invExtK :=
  ⟨invExt_mapValueAt s id f hK.1, by simpa using hK.2.1, by simpa using hK.2.2⟩

/-- An in-place update keeps every id found or not found as before. -/
theorem findsKey_mapValueAt (s : ObjectStore) (id id' : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : (s.mapValueAt id f).findsKey id' = s.findsKey id' := by
  apply Bool.eq_iff_iff.2
  rw [findsKey_iff, findsKey_iff, getElem?_mapValueAt]
  split <;> simp

/-- A write to a present id reads the written object there. -/
theorem getElem?_insert_self_of_findsKey {s : ObjectStore} {id : SeLe4n.ObjId}
    (obj : KernelObject) (_h : s.findsKey id = true) : (s.insert id obj)[id]? = some obj := by
  rw [getElem?_insert', ite_eq_left (beq_self_eq_true id)]

/-- A write to a present id reads every other id unchanged. -/
theorem getElem?_insert_ne_of_findsKey {s : ObjectStore} {id : SeLe4n.ObjId}
    (id' : SeLe4n.ObjId) (obj : KernelObject) (_h : s.findsKey id = true) (hNe : id ≠ id') :
    (s.insert id obj)[id']? = s[id']? := by
  rw [getElem?_insert', ite_eq_right (fun e => hNe (eq_of_beq e))]

/-- A write to a present id keeps every id found or not found as before. -/
theorem findsKey_insert_of_findsKey {s : ObjectStore} {id : SeLe4n.ObjId}
    (id' : SeLe4n.ObjId) (obj : KernelObject) (h : s.findsKey id = true) :
    (s.insert id obj).findsKey id' = s.findsKey id' := by
  rw [insert_eq_mapValueAt_of_findsKey obj h, findsKey_mapValueAt]

end ObjectStore

namespace ObjectStore

/-- A write to a present id commutes with an in-place update that keeps the
written object. -/
theorem insert_mapValueAt_comm (s : ObjectStore) (x k : SeLe4n.ObjId)
    (F : KernelObject → KernelObject) {v : KernelObject} (obj : KernelObject)
    (hk : s[k]? = some v) (hF : F obj = obj) :
    (s.mapValueAt x F).insert k obj = (s.insert k obj).mapValueAt x F := by
  have hk' : (s.mapValueAt x F)[k]? = some (if x == k then F v else v) := by
    rw [getElem?_mapValueAt, hk]; split <;> rfl
  rw [insert_eq_mapValueAt_of_findsKey _ (findsKey_of_getElem? hk),
    insert_eq_mapValueAt_of_findsKey _ (findsKey_of_getElem? hk')]
  by_cases hx : x = k
  · subst hx
    rw [mapValueAt_mapValueAt, mapValueAt_mapValueAt]
    congr 1; funext _; simp [hF]
  · exact (mapValueAt_comm _ _ _ hx).symm

/-- A write to a present id commutes with an in-place update at another id. -/
theorem insert_mapValueAt_comm_ne (s : ObjectStore) (x k : SeLe4n.ObjId)
    (F : KernelObject → KernelObject) {v : KernelObject} (obj : KernelObject)
    (hk : s[k]? = some v) (hx : x ≠ k) :
    (s.mapValueAt x F).insert k obj = (s.insert k obj).mapValueAt x F := by
  have hk' : (s.mapValueAt x F)[k]? = some v := by
    rw [getElem?_mapValueAt, hk, ite_eq_right (fun e => hx (eq_of_beq e))]
  rw [insert_eq_mapValueAt_of_findsKey _ (findsKey_of_getElem? hk),
    insert_eq_mapValueAt_of_findsKey _ (findsKey_of_getElem? hk')]
  exact (mapValueAt_comm _ _ _ hx).symm

private theorem capacity_insertNoResize (t : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject) :
    (t.insertNoResize id obj).capacity = t.capacity := by
  unfold insertNoResize capacity; split
  · split <;> simp
  · rfl

/-- A write never shrinks the store's capacity. -/
theorem capacity_le_insert (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject) :
    s.capacity ≤ (s.insert id obj).capacity := by
  obtain ⟨t, -, -, hcap, -, he, -, -⟩ := insert_spec s id obj
  rw [he, capacity_insertNoResize]; exact hcap

/-- A lower bound on the capacity survives a write. -/
@[simp] theorem le_capacity_insert {n : Nat} (s : ObjectStore) (id : SeLe4n.ObjId)
    (obj : KernelObject) (h : n ≤ s.capacity) : n ≤ (s.insert id obj).capacity :=
  Nat.le_trans h (s.capacity_le_insert id obj)

/-- A lower bound on the capacity survives an update. -/
@[simp] theorem le_capacity_modify {n : Nat} (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) (h : n ≤ s.capacity) : n ≤ (s.modify id f).capacity := by
  rw [modify_eq_mapValueAt, mapValueAt_capacity]; exact h

/-- A write to a store with a slot for the id does not grow the store. -/
theorem insert_eq_insertNoResize_of_room (s : ObjectStore) (id : SeLe4n.ObjId)
    (obj : KernelObject) (hId : id.val < s.capacity) :
    s.insert id obj = s.insertNoResize id obj := by
  unfold insert
  rw [ite_eq_left]
  unfold fits
  simpa only [decide_eq_true_eq, capacity] using hId

/-- A write to a present id does not grow the store. -/
theorem insert_eq_insertNoResize_of_getElem? {s : ObjectStore} {id : SeLe4n.ObjId}
    {v : KernelObject} (h : s[id]? = some v) (obj : KernelObject) :
    s.insert id obj = s.insertNoResize id obj := by
  rw [insert_eq_mapValueAt_of_findsKey obj (findsKey_of_getElem? h), insertNoResize_of_some h]

/-- A write adds at most one object to the count. -/
theorem size_insert_le (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject)
    (_hExt : s.invExt) : (s.insert id obj).size ≤ s.size + 1 := by
  obtain ⟨t, -, hc, -, hl, he, -, -⟩ := insert_spec s id obj
  rw [he]
  show (t.insertNoResize id obj).count ≤ s.count + 1
  rw [count_insertNoResize t id obj hl, hc]
  split <;> omega

/-- A write over a present object does not grow the count. -/
theorem size_insert_le_of_getElem? (s : ObjectStore) (id : SeLe4n.ObjId)
    (obj old : KernelObject) (_hExt : s.invExt) (h : s[id]? = some old) :
    (s.insert id obj).size ≤ s.size := by
  rw [insert_eq_mapValueAt_of_findsKey _ (findsKey_of_getElem? h), mapValueAt_size]
  exact Nat.le_refl _

end ObjectStore

namespace ObjectStore

/-- A lookup after a removal: nothing at the removed id, and what it read
before at any other. -/
theorem getElem?_erase (s : ObjectStore) (id id' : SeLe4n.ObjId) :
    (s.erase id)[id']? = if id == id' then none else s[id']? := by
  rw [erase_eq_slot]; unfold eraseSlot
  split
  · next hl =>
    split
    · next v hv =>
      rw [getElem?_slots, getElem?_slots]
      simp only [Array.size_set]
      by_cases e : id = id'
      · subst e; simp [hl]
      · have hv' : id.val ≠ id'.val := fun h => e (SeLe4n.ObjId.val_inj.1 h)
        simp [Array.getElem_set, hv', e]
    · next hv =>
      by_cases e : id = id'
      · subst e; rw [ite_eq_left (beq_self_eq_true _), getElem?_slots, dite_eq_left hl, hv]
      · rw [ite_eq_right (fun h => e (eq_of_beq h))]
  · next hl =>
    by_cases e : id = id'
    · subst e; rw [ite_eq_left (beq_self_eq_true _), getElem?_slots, dite_eq_right hl]
    · rw [ite_eq_right (fun h => e (eq_of_beq h))]

/-- A lookup after a removal of the same id reads nothing. -/
theorem getElem?_erase_self (s : ObjectStore) (id : SeLe4n.ObjId)
    (_hExt : s.invExt) : (s.erase id)[id]? = none := by
  rw [getElem?_erase, ite_eq_left (beq_self_eq_true _)]

/-- A lookup after a removal of another id reads what it read before. -/
theorem getElem?_erase_ne (s : ObjectStore) (id id' : SeLe4n.ObjId)
    (hNe : ¬(id == id') = true) (_hExt : s.invExt) :
    (s.erase id)[id']? = s[id']? := by
  rw [getElem?_erase, ite_eq_right hNe]

/-- A removal keeps the store's capacity. -/
@[simp] theorem erase_capacity (s : ObjectStore) (id : SeLe4n.ObjId) :
    (s.erase id).capacity = s.capacity := by
  rw [erase_eq_slot]; unfold eraseSlot capacity; split
  · split <;> simp
  · rfl

/-- A removal keeps the store well-formed. -/
theorem invExt_erase (s : ObjectStore) (id : SeLe4n.ObjId) (_hExt : s.invExt) :
    (s.erase id).invExt := invExt_holds _

/-! ### The empty store -/

/-- An empty store holds no object. -/
theorem getElem?_empty (cap : Nat) (h : 4 ≤ cap) (k : SeLe4n.ObjId) :
    (ObjectStore.empty cap h)[k]? = none := by
  rw [getElem?_slots]; simp [empty]

/-- An empty store has the slots it was made with. -/
theorem capacity_empty (cap : Nat) (h : 4 ≤ cap) : (ObjectStore.empty cap h).capacity = cap :=
  rfl

/-- The empty store holds no object. -/
theorem getElem?_emptyCollection (k : SeLe4n.ObjId) : ({} : ObjectStore)[k]? = none :=
  getElem?_empty 16 (by decide) k

private theorem entries_empty (cap : Nat) (h : 4 ≤ cap) : (ObjectStore.empty cap h).entries = [] := by
  rw [entries_eq, List.filterMap_eq_nil_iff]
  intro i _
  unfold entryAt
  split
  · show ((ObjectStore.empty cap h)[SeLe4n.ObjId.ofNat i]?).map _ = none
    rw [getElem?_empty]; rfl
  · rfl

/-- An empty store holds no object. -/
@[simp] theorem size_empty (cap : Nat) (h : 4 ≤ cap) : (ObjectStore.empty cap h).size = 0 := by
  unfold size count; rw [entries_empty]; rfl

/-- The empty store holds no object. -/
@[simp] theorem size_emptyCollection : ({} : ObjectStore).size = 0 := size_empty 16 (by decide)

/-- An empty store is well-formed with its slots counted. -/
theorem invExtK_empty (cap : Nat) (h : 4 ≤ cap) : (ObjectStore.empty cap h).invExtK := by
  refine ⟨?_, ?_, ?_⟩
  · exact invExt_holds _
  · show (empty cap h).count ≤ cap; unfold count; rw [entries_empty]; exact Nat.zero_le _
  · exact h

end ObjectStore

namespace ObjectStore

/-! ### Folds over the stored objects -/

end ObjectStore

namespace ObjectStore

/-- A fold that ors a test over the stored objects holds exactly when some
stored object passes it. -/
theorem fold_or_false_iff (s : ObjectStore) (f : SeLe4n.ObjId → KernelObject → Bool)
    (_hExt : s.invExt) :
    s.fold false (fun acc k v => acc || f k v) = true ↔ ∃ k v, s[k]? = some v ∧ f k v = true := by
  rw [fold_eq_foldl_entries]
  have key : ∀ (l : List (SeLe4n.ObjId × KernelObject)) (b : Bool),
      l.foldl (fun acc p => acc || f p.1 p.2) b = true ↔ b = true ∨ ∃ p ∈ l, f p.1 p.2 = true := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih => intro b; rw [List.foldl_cons, ih]; simp [or_assoc]
  rw [key]
  simp only [Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨⟨k, v⟩, hm, h⟩; exact ⟨k, v, mem_entries.1 hm, h⟩
  · rintro ⟨k, v, hk, h⟩; exact ⟨(k, v), mem_entries.2 hk, h⟩

private theorem foldl_and_true_iff (f : SeLe4n.ObjId → KernelObject → Bool) :
    ∀ (l : List (SeLe4n.ObjId × KernelObject)) (b : Bool),
      l.foldl (fun acc p => acc && f p.1 p.2) b = true ↔ b = true ∧ ∀ p ∈ l, f p.1 p.2 = true := by
  intro l
  induction l with
  | nil => simp
  | cons p l ih => intro b; rw [List.foldl_cons, ih]; simp [and_assoc]

/-- A fold that ands a test over the stored objects, when it holds, holds of
each stored object. -/
theorem fold_and_true_of_getElem? (s : ObjectStore)
    (f : SeLe4n.ObjId → KernelObject → Bool)
    (hFold : s.fold true (fun acc k v => acc && f k v) = true)
    {k : SeLe4n.ObjId} {v : KernelObject} (hGet : s[k]? = some v) : f k v = true := by
  rw [fold_eq_foldl_entries, foldl_and_true_iff] at hFold
  exact hFold.2 (k, v) (mem_entries.2 hGet)

/-- A fold that ands a test holding of every stored object holds. -/
theorem fold_and_true_of_forall_getElem? (s : ObjectStore)
    (f : SeLe4n.ObjId → KernelObject → Bool) (_hExt : s.invExt)
    (h : ∀ k v, s[k]? = some v → f k v = true) :
    s.fold true (fun acc k v => acc && f k v) = true := by
  rw [fold_eq_foldl_entries, foldl_and_true_iff]
  exact ⟨rfl, fun p hp => h p.1 p.2 (mem_entries.1 hp)⟩

private theorem mem_foldl_elim_cons {β : Type} (g : SeLe4n.ObjId → KernelObject → Option β) (x : β) :
    ∀ (l : List (SeLe4n.ObjId × KernelObject)) (acc : List β),
      x ∈ l.foldl (fun acc p => (g p.1 p.2).elim acc (· :: acc)) acc ↔
        x ∈ acc ∨ ∃ p ∈ l, g p.1 p.2 = some x := by
  intro l
  induction l with
  | nil => simp
  | cons p l ih =>
    intro acc
    rw [List.foldl_cons, ih]
    cases hg : g p.1 p.2 with
    | none => simp [hg]
    | some y =>
      have hc : (∃ q, q ∈ p :: l ∧ g q.1 q.2 = some x) ↔
          g p.1 p.2 = some x ∨ ∃ q, q ∈ l ∧ g q.1 q.2 = some x := by
        constructor
        · rintro ⟨q, hq, h⟩
          rcases List.mem_cons.1 hq with rfl | hq
          · exact Or.inl h
          · exact Or.inr ⟨q, hq, h⟩
        · rintro (h | ⟨q, hq, h⟩)
          · exact ⟨p, List.mem_cons_self .., h⟩
          · exact ⟨q, List.mem_cons_of_mem _ hq, h⟩
      rw [hc, hg]
      simp only [Option.elim_some, List.mem_cons, Option.some.injEq]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h.symm)
        · exact Or.inr h

/-- A collecting fold lists exactly what some stored object yields. -/
theorem mem_fold_elim_cons_iff {β : Type} (s : ObjectStore) (_hExt : s.invExt)
    (g : SeLe4n.ObjId → KernelObject → Option β) (x : β) :
    x ∈ s.fold [] (fun acc k v => (g k v).elim acc (· :: acc)) ↔
      ∃ k v, s[k]? = some v ∧ g k v = some x := by
  rw [fold_eq_foldl_entries, mem_foldl_elim_cons]
  simp only [List.not_mem_nil, false_or]
  constructor
  · rintro ⟨⟨k, v⟩, hm, h⟩; exact ⟨k, v, mem_entries.1 hm, h⟩
  · rintro ⟨k, v, hk, h⟩; exact ⟨(k, v), mem_entries.2 hk, h⟩

/-- Whatever a collecting fold lists, some object yielded (with no
well-formedness premise). -/
theorem exists_of_mem_fold_elim_cons {β : Type} (s : ObjectStore)
    (g : SeLe4n.ObjId → KernelObject → Option β) (x : β)
    (h : x ∈ s.fold [] (fun acc k v => (g k v).elim acc (· :: acc))) :
    ∃ k v, g k v = some x := by
  rw [fold_eq_foldl_entries, mem_foldl_elim_cons] at h
  rcases h with h | ⟨p, -, hp⟩
  · cases h
  · exact ⟨p.1, p.2, hp⟩

end ObjectStore

namespace ObjectStore

/-- The list is the walk's entries, last first. -/
theorem toList_eq_entries_reverse (s : ObjectStore) : s.toList = s.entries.reverse := by
  unfold toList
  rw [fold_eq_foldl_entries]
  have : ∀ (l : List (SeLe4n.ObjId × KernelObject)) acc,
      l.foldl (fun acc p => (p.1, p.2) :: acc) acc = l.reverse ++ acc := by
    intro l; induction l with
    | nil => simp
    | cons p l ih => intro acc; simp [ih]
  rw [this, List.append_nil]

/-- The empty store lists nothing. -/
theorem toList_emptyCollection : ({} : ObjectStore).toList = [] := by
  rw [toList_eq_entries_reverse, show ({} : ObjectStore) = empty 16 (by decide) from rfl,
    entries_empty]; rfl

/-- The listed ids are distinct. -/
theorem toList_keys_nodup (s : ObjectStore) (_hExt : s.invExt) :
    (s.toList.map Prod.fst).Nodup := by
  rw [toList_eq_entries_reverse, List.map_reverse, List.Nodup, List.pairwise_reverse]
  exact s.entries_keys_nodup.imp Ne.symm

/-- An id is listed exactly when the store holds it. -/
theorem mem_toList_keys_iff (s : ObjectStore) (_hExt : s.invExt) (k : SeLe4n.ObjId) :
    k ∈ s.toList.map Prod.fst ↔ s[k]? ≠ none := by
  rw [toList_eq_entries_reverse, List.map_reverse, List.mem_reverse]
  exact mem_keys_iff

/-- The list has one entry per stored object. -/
theorem toList_length (s : ObjectStore) (hExt : s.invExt) : s.toList.length = s.size := by
  rw [toList_eq_entries_reverse, List.length_reverse]; exact hExt.symm

/-- There are as many ids as the store holds objects. -/
theorem keys_length (s : ObjectStore) (hInv : s.invExt) : s.keys.length = s.size := by
  rw [← entries_length_eq_keys]; exact hInv.symm

/-- Every stored object's id is listed. -/
theorem mem_keys {s : ObjectStore} {x : SeLe4n.ObjId} {o : KernelObject}
    (h : s[x]? = some o) : x ∈ s.keys :=
  mem_keys_iff.2 (by rw [h]; simp)

/-- Each id is listed once. -/
theorem keys_nodup {s : ObjectStore} (_hInv : s.invExt) : s.keys.Nodup := s.keys_nodup'

/-- Distinct ids the store holds number at most its count. -/
theorem length_le_size_of_nodup_present (s : ObjectStore) (hExt : s.invExt)
    (L : List SeLe4n.ObjId) (hL : L.Nodup) (hP : ∀ k ∈ L, s[k]? ≠ none) : L.length ≤ s.size := by
  rw [← s.keys_length hExt]
  exact nodup_length_le hL fun k hk => mem_keys_iff.2 (hP k hk)

/-- The count is at most the length of a duplicate-free list naming (through an
injective `f`) every stored id. -/
theorem size_le_length_of_keys_mem (f : SeLe4n.ObjId → Nat)
    (hf : ∀ a b, f a = f b → a = b) (S : List Nat) (_hS : S.Nodup) (s : ObjectStore)
    (hExt : s.invExt) (hKeys : ∀ k v, s[k]? = some v → f k ∈ S) :
    s.size ≤ S.length := by
  rw [← s.keys_length hExt, ← List.length_map (f := f)]
  refine nodup_length_le ?_ ?_
  · rw [List.Nodup, List.pairwise_map]
    exact s.keys_nodup'.imp fun hne e => hne (hf _ _ e)
  · intro n hn
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hn
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (mem_keys_iff.1 hk)
    exact hKeys k v hv

/-- Two stores holding the same ids hold as many objects. -/
theorem size_eq_of_present_iff (s s' : ObjectStore) (hExt : s.invExt)
    (hExt' : s'.invExt) (h : ∀ k : SeLe4n.ObjId, s[k]? ≠ none ↔ s'[k]? ≠ none) : s.size = s'.size := by
  show s.count = s'.count
  rw [hExt, hExt']; exact entries_length_of_present h

/-! ### What a walk sees, slot by slot -/

/-- What a walk over the store sees through `view`, in id order: for each slot,
the id and the view of its object.  Two stores with one slot view fold alike
under any step that reads only the view (`fold_eq_foldl_slotView`). -/
noncomputable def slotView {δ : Type} (s : ObjectStore) (view : KernelObject → δ) :
    List (Option (SeLe4n.ObjId × δ)) :=
  (List.range s.capacity).map fun i => (s.entryAt i).map fun p => (p.1, view p.2)

/-- A fold whose step reads only the view is the left fold of the slot view. -/
theorem fold_eq_foldl_slotView {γ δ : Type} (s : ObjectStore)
    (view : KernelObject → δ) (g : γ → SeLe4n.ObjId → δ → γ) (init : γ) :
    s.fold init (fun acc k o => g acc k (view o)) =
      (s.slotView view).foldl (fun acc slot =>
        match slot with
        | some (k, d) => g acc k d
        | none => acc) init := by
  rw [fold_eq_foldl_entries, entries_eq]
  unfold slotView
  rw [List.foldl_map]
  generalize List.range s.capacity = l
  induction l generalizing init with
  | nil => rfl
  | cons i l ih =>
    simp only [List.filterMap_cons, List.foldl_cons]
    cases s.entryAt i <;> simp [ih]

end ObjectStore

end SeLe4n.Model
