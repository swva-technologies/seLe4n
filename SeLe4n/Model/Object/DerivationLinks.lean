-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Model.Object.Structures

/-!
# Derivation links (WS-ZA ZA5.3 part 4)

Each slot holds the slot addresses of its first and last children and of its
next and previous siblings; a last child's next link and a first child's previous
link name the parent (a threaded tree).  So a slot's place among the others is
spelled by its neighbours alone, as in seL4's mapping database, and every tree
operation writes a fixed number of links however many children a slot has.  This
module states, over any link reading `L : SlotRef → LinkField → Option SlotRef`,
what it means for the links to encode a derivation tree (`LinksAgree`), and
proves that each tree operation's link writes keep the agreement.  The proofs go
through the tree's own five relations of a slot (`TreeView`, `TreeAgrees`), which
name every parent; the stored links are that reading threaded
(`TreeView.thread`).  A CNode holds its slots' links
as words (`CNode.linkAt`, `CNode.setLinkWords`); the state-level reading
(`SystemState.slotLinkAt`) instantiates `L`.
-/

namespace SeLe4n.Model

/-- **The four derivation links a slot holds**: its first and its last child, and
its next and its previous sibling, where a last child's next link and a first
child's previous link name the parent.  No slot but those two names its parent,
so no step has to rewrite every child of a slot to give them another. -/
inductive LinkField where
  | lastChild | firstChild | next | prev

/-- `LinkField`'s equality, for proofs only: no kernel code compares two of them,
so it compiles to nothing (WS-KI KI2). -/
noncomputable instance : DecidableEq LinkField :=
  decEqVia LinkField.ctorIdx fun a b h => by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- A reading of every slot's links. -/
abbrev LinkView := SlotRef → LinkField → Option SlotRef

namespace LinkView

/-- `L` with link `f` of slot `r` replaced by `v`. -/
noncomputable def set (L : LinkView) (r : SlotRef) (f : LinkField) (v : Option SlotRef) : LinkView :=
  fun r' f' => if r' = r ∧ f' = f then v else L r' f'

@[simp] theorem set_same (L : LinkView) (r : SlotRef) (f : LinkField) (v : Option SlotRef) :
    L.set r f v r f = v := by simp [set]

theorem set_ne (L : LinkView) {r r' : SlotRef} {f f' : LinkField} (v : Option SlotRef)
    (h : r' ≠ r ∨ f' ≠ f) : L.set r f v r' f' = L r' f' := by
  unfold set; rw [ite_eq_right]; rintro ⟨h1, h2⟩; rcases h with h | h <;> contradiction

theorem set_ne_slot (L : LinkView) {r r' : SlotRef} (f f' : LinkField) (v : Option SlotRef)
    (h : r' ≠ r) : L.set r f v r' f' = L r' f' := L.set_ne v (.inl h)

theorem set_ne_field (L : LinkView) (r r' : SlotRef) {f f' : LinkField} (v : Option SlotRef)
    (h : f' ≠ f) : L.set r f v r' f' = L r' f' := L.set_ne v (.inr h)

end LinkView

namespace LinkField

/-- The word offset of a link within its slot's `slotLinkWords` words. -/
@[inline] def offset : LinkField → Nat
  | .lastChild => 0 | .firstChild => 2 | .next => 4 | .prev => 6

end LinkField

/-- The cell a link holds for its target's CNode: 0 for no target, else the
CNode's id word itself (seL4's mapping-database pointer; no object sits at id 0). -/
@[inline] def linkNodeCode : Option SlotRef → UInt32
  | none => 0
  | some r => r.cnode.word

/-- The word a link holds for its target's slot: the slot's own word (0 for no
target). -/
@[inline] def linkSlotCode : Option SlotRef → UInt64
  | none => 0
  | some r => r.slot.word

/-- The link two words hold: none when the CNode word is 0, else the slot those
words name. -/
noncomputable def decodeLink (c : UInt32) (w : UInt64) : Option SlotRef :=
  if c = 0 then none else some ⟨⟨c⟩, ⟨w⟩⟩

/-- A link's words read back as the link, for a target at a nonzero id. -/
theorem decodeLink_codes (v : Option SlotRef) (hv : ∀ r, v = some r → r.cnode.word ≠ 0) :
    decodeLink (linkNodeCode v) (linkSlotCode v) = v := by
  cases v with
  | none => rfl
  | some r =>
    have h := hv r rfl
    rw [decodeLink, ite_eq_right (show linkNodeCode (some r) ≠ 0 from h)] <;> rfl

/-- A slot's words read back as the slot, at a nonzero id. -/
theorem decodeLink_ref (r : SlotRef) (h : r.cnode.word ≠ 0) :
    decodeLink r.cnode.word r.slot.word = some r :=
  decodeLink_codes (some r) (fun _ e => by cases e; exact h)

@[simp] theorem decodeLink_zero (w : UInt64) : decodeLink 0 w = none := rfl

namespace CNode

/-- The index of the first of link `f`'s two words for slot `s`. -/
@[inline] def linkBase (s : SeLe4n.Slot) (f : LinkField) : Nat :=
  slotLinkWords * s.toNat + f.offset

/-- Word `k` of slot `s`'s eight link words, read in place (`linkWordAt_eq`). -/
@[inline] def linkWordAt (a : WordArray) (s : SeLe4n.Slot) (k : Nat) (kw : UInt64)
    (hkw : kw.toNat = 8 * k) (hk : k < 8) : UInt64 :=
  a.getRecW 3 6 kw k (by decide) (by decide) hkw hk s.word

theorem linkWordAt_eq (a : WordArray) (s : SeLe4n.Slot) (k : Nat) (kw : UInt64)
    (hkw : kw.toNat = 8 * k) (hk : k < 8) :
    linkWordAt a s k kw hkw hk = a.get (slotLinkWords * s.toNat + k) := by
  unfold linkWordAt
  rw [WordArray.getRecW_eq]
  unfold WordArray.getRec slotLinkWords
  congr 1
  simp only [SeLe4n.Slot.toNat, SeLe4n.Slot.val]
  omega

/-- Write word `k` of slot `s`'s link words in place (`setLinkWordAt_eq`). -/
@[inline] def setLinkWordAt (a : WordArray) (s : SeLe4n.Slot) (k : Nat) (kw : UInt64)
    (hkw : kw.toNat = 8 * k) (hk : k < 8) (v : UInt64) : WordArray :=
  a.setRecW 3 6 kw k (by decide) (by decide) hkw hk s.word v

theorem setLinkWordAt_eq (a : WordArray) (s : SeLe4n.Slot) (k : Nat) (kw : UInt64)
    (hkw : kw.toNat = 8 * k) (hk : k < 8) (v : UInt64) :
    setLinkWordAt a s k kw hkw hk v = a.set (slotLinkWords * s.toNat + k) v := by
  unfold setLinkWordAt
  rw [WordArray.setRecW_eq]
  unfold WordArray.setRec slotLinkWords
  congr 1
  simp only [SeLe4n.Slot.toNat, SeLe4n.Slot.val]
  omega

/-- The CNode word of link `f` of slot `s` in link words `a` (0 when it has no
target): a 32-bit cell, an id's word, held zero-extended in its 64-bit word
(`writeLinkIn`) and read back as the cell. -/
@[inline] def nodeWordIn (a : WordArray) (s : SeLe4n.Slot) : LinkField → UInt32
  | .lastChild => (linkWordAt a s 0 0 rfl (by decide)).toUInt32
  | .firstChild => (linkWordAt a s 2 16 rfl (by decide)).toUInt32
  | .next => (linkWordAt a s 4 32 rfl (by decide)).toUInt32
  | .prev => (linkWordAt a s 6 48 rfl (by decide)).toUInt32

/-- The slot word of link `f` of slot `s` in link words `a`. -/
@[inline] def slotWordIn (a : WordArray) (s : SeLe4n.Slot) : LinkField → UInt64
  | .lastChild => linkWordAt a s 1 8 rfl (by decide)
  | .firstChild => linkWordAt a s 3 24 rfl (by decide)
  | .next => linkWordAt a s 5 40 rfl (by decide)
  | .prev => linkWordAt a s 7 56 rfl (by decide)

/-- Write link `f` of slot `s` in link words `a`, as its CNode cell `c`
(zero-extended) and its slot word `w`. -/
@[inline] def writeLinkIn (a : WordArray) (s : SeLe4n.Slot) (f : LinkField) (c : UInt32)
    (w : UInt64) : WordArray :=
  match f with
  | .lastChild => setLinkWordAt (setLinkWordAt a s 0 0 rfl (by decide) c.toUInt64) s 1 8 rfl (by decide) w
  | .firstChild => setLinkWordAt (setLinkWordAt a s 2 16 rfl (by decide) c.toUInt64) s 3 24 rfl (by decide) w
  | .next => setLinkWordAt (setLinkWordAt a s 4 32 rfl (by decide) c.toUInt64) s 5 40 rfl (by decide) w
  | .prev => setLinkWordAt (setLinkWordAt a s 6 48 rfl (by decide) c.toUInt64) s 7 56 rfl (by decide) w

theorem nodeWordIn_eq (a : WordArray) (s : SeLe4n.Slot) (f : LinkField) :
    nodeWordIn a s f = (a.get (linkBase s f)).toUInt32 := by
  cases f <;> simp only [nodeWordIn, linkWordAt_eq, linkBase, LinkField.offset, Nat.add_zero]

theorem slotWordIn_eq (a : WordArray) (s : SeLe4n.Slot) (f : LinkField) :
    slotWordIn a s f = a.get (linkBase s f + 1) := by
  cases f <;> simp only [slotWordIn, linkWordAt_eq, linkBase, LinkField.offset]

theorem writeLinkIn_eq (a : WordArray) (s : SeLe4n.Slot) (f : LinkField) (c : UInt32) (w : UInt64) :
    writeLinkIn a s f c w = (a.set (linkBase s f) c.toUInt64).set (linkBase s f + 1) w := by
  cases f <;> simp only [writeLinkIn, setLinkWordAt_eq, linkBase, LinkField.offset, Nat.add_zero]

@[simp] theorem bytes_size_writeLinkIn (a : WordArray) (s : SeLe4n.Slot) (f : LinkField)
    (c : UInt32) (w : UInt64) : (writeLinkIn a s f c w).bytes.size = a.bytes.size := by
  rw [writeLinkIn_eq]; simp

/-- Reading back a write: the link written, for a slot whose words lie inside the
array; every other link as before. -/
theorem get_writeLinkIn (a : WordArray) {s : SeLe4n.Slot} {f : LinkField} (c : UInt32) (w : UInt64)
    (hb : 8 * (linkBase s f + 1) + 8 ≤ a.bytes.size) (i : Nat) :
    (writeLinkIn a s f c w).get i =
      if i = linkBase s f + 1 then w else if i = linkBase s f then c.toUInt64 else a.get i := by
  have h1 : linkBase s f + 1 < (a.set (linkBase s f) c.toUInt64).size := by
    simp only [WordArray.size, WordArray.bytes_size_set]; omega
  have h0 : linkBase s f < a.size := by simp only [WordArray.size]; omega
  rw [writeLinkIn_eq]
  by_cases e1 : i = linkBase s f + 1
  · subst e1; rw [ite_eq_left rfl, WordArray.get_set_self _ h1]
  · rw [ite_eq_right e1, WordArray.get_set_ne _ (Ne.symm e1)]
    by_cases e0 : i = linkBase s f
    · subst e0; rw [ite_eq_left rfl, WordArray.get_set_self _ h0]
    · rw [ite_eq_right e0, WordArray.get_set_ne _ (Ne.symm e0)]

/-- The CNode word of link `f` of slot `s` (0 when it has no target). -/
@[inline] def linkNodeWord (node : CNode) (s : SeLe4n.Slot) (f : LinkField) : UInt32 :=
  nodeWordIn node.links s f

/-- The slot word of link `f` of slot `s`. -/
@[inline] def linkSlotWord (node : CNode) (s : SeLe4n.Slot) (f : LinkField) : UInt64 :=
  slotWordIn node.links s f

/-- Link `f` of slot `s`, decoded from its two words (`decodeLink`). -/
noncomputable def linkAt (node : CNode) (s : SeLe4n.Slot) (f : LinkField) : Option SlotRef :=
  decodeLink (node.linkNodeWord s f) (node.linkSlotWord s f)

/-- Write link `f` of slot `s` in place, as its two words `c` and `w`. -/
@[inline] def setLinkWords (node : CNode) (s : SeLe4n.Slot) (f : LinkField) (c : UInt32) (w : UInt64) :
    CNode :=
  { node with
    links := writeLinkIn node.links s f c w
    links_size := by rw [bytes_size_writeLinkIn]; exact node.links_size }

@[simp] theorem lookup_setLinkWords (node : CNode) (s : SeLe4n.Slot) (f : LinkField) (c : UInt32) (w : UInt64)
    (s' : SeLe4n.Slot) : (node.setLinkWords s f c w).lookup s' = node.lookup s' := rfl

@[simp] theorem radixWidth_setLinkWords (node : CNode) (s : SeLe4n.Slot) (f : LinkField)
    (c : UInt32) (w : UInt64) : (node.setLinkWords s f c w).radixWidth = node.radixWidth := rfl

/-- **Every link word is 0**: the CNode holds no derivation link.  The boot check
reads it (a boot CNode derives nothing), and so does every fresh CNode. -/
def linksClear (node : CNode) : Bool := node.links.allZero

theorem linkAt_of_linksClear {node : CNode} (h : node.linksClear = true)
    (s : SeLe4n.Slot) (f : LinkField) : node.linkAt s f = none := by
  have hz : node.linkNodeWord s f = 0 := by
    unfold linkNodeWord; rw [nodeWordIn_eq, WordArray.get_of_allZero h _]; rfl
  unfold linkAt; rw [hz]; rfl

theorem linkBase_ne {s s' : SeLe4n.Slot} {f f' : LinkField} (h : ¬ (s' = s ∧ f' = f)) :
    linkBase s f ≠ linkBase s' f' ∧ linkBase s f + 1 ≠ linkBase s' f' ∧
      linkBase s f ≠ linkBase s' f' + 1 ∧ linkBase s f + 1 ≠ linkBase s' f' + 1 := by
  have key : s'.toNat ≠ s.toNat ∨ f' ≠ f := by
    by_cases e : s'.toNat = s.toNat
    · exact .inr fun hf => h ⟨SeLe4n.Slot.ext e, hf⟩
    · exact .inl e
  unfold linkBase slotLinkWords
  cases f <;> cases f' <;>
    simp only [LinkField.offset, ne_eq, not_true_eq_false, or_false, reduceCtorEq,
      not_false_eq_true, or_true] at key ⊢ <;> omega

/-- **Writing a link's words** in link words `a` sets that link, for a slot whose
words lie inside the array, and leaves every other link. -/
theorem decode_writeLinkIn (a : WordArray) {s : SeLe4n.Slot} {f : LinkField} (c : UInt32) (w : UInt64)
    (hb : 8 * (linkBase s f + 1) + 8 ≤ a.bytes.size) (s' : SeLe4n.Slot) (f' : LinkField) :
    decodeLink (nodeWordIn (writeLinkIn a s f c w) s' f') (slotWordIn (writeLinkIn a s f c w) s' f') =
      if s' = s ∧ f' = f then decodeLink c w
      else decodeLink (nodeWordIn a s' f') (slotWordIn a s' f') := by
  simp only [nodeWordIn_eq, slotWordIn_eq, get_writeLinkIn a c w hb]
  by_cases he : s' = s ∧ f' = f
  · obtain ⟨rfl, rfl⟩ := he
    have hne : linkBase s' f' ≠ linkBase s' f' + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
    simp only [hne, ite_false, ite_true, and_self, UInt32.toUInt32_toUInt64]
  · have ⟨n1, n2, n3, n4⟩ := linkBase_ne he
    simp only [Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, ite_false, he]

/-- The link words of a slot below `2 ^ rw` lie inside `8 * (slotLinkWords * 2 ^ rw)`
bytes. -/
theorem linkBytes_lt {s : SeLe4n.Slot} {rw : Nat} (hs : s.toNat < 2 ^ rw) (f : LinkField) :
    8 * (linkBase s f + 1) + 8 ≤ 8 * (slotLinkWords * 2 ^ rw) := by
  have h1 : slotLinkWords * (s.toNat + 1) ≤ slotLinkWords * 2 ^ rw := Nat.mul_le_mul_left _ hs
  unfold linkBase slotLinkWords at *
  cases f <;> simp only [LinkField.offset] <;> omega

/-- `linkBytes_lt` for a store of `n` slots, any count: a thread's five. -/
theorem linkBytes_lt_count {s : SeLe4n.Slot} {n : Nat} (hs : s.toNat < n) (f : LinkField) :
    8 * (linkBase s f + 1) + 8 ≤ 8 * (slotLinkWords * n) := by
  have h1 : slotLinkWords * (s.toNat + 1) ≤ slotLinkWords * n := Nat.mul_le_mul_left _ hs
  unfold linkBase slotLinkWords at *
  cases f <;> simp only [LinkField.offset] <;> omega

/-- **Writing a link's words** sets that link, for a slot inside the CNode, and
leaves every other link. -/
theorem linkAt_setLinkWords (node : CNode) {s : SeLe4n.Slot} (hs : s.toNat < 2 ^ node.radixWidth)
    (f : LinkField) (c : UInt32) (w : UInt64) (s' : SeLe4n.Slot) (f' : LinkField) :
    (node.setLinkWords s f c w).linkAt s' f' =
      if s' = s ∧ f' = f then decodeLink c w else node.linkAt s' f' :=
  decode_writeLinkIn node.links c w (node.links_size ▸ linkBytes_lt hs f) s' f'

end CNode
/-! ### Neighbours in a list -/

namespace SlotList

/-- The element after `w` in `l`. -/
noncomputable def succIn : List SlotRef → SlotRef → Option SlotRef
  | [], _ => none
  | a :: l, w => if a = w then l.head? else succIn l w

/-- The element before `w` in `l`, given the one before `l` (`prev`). -/
noncomputable def predAux : Option SlotRef → List SlotRef → SlotRef → Option SlotRef
  | _, [], _ => none
  | prev, a :: l, w => if a = w then prev else predAux (some a) l w

/-- The element before `w` in `l`. -/
noncomputable def predIn (l : List SlotRef) (w : SlotRef) : Option SlotRef := predAux none l w

theorem succIn_of_not_mem : ∀ {l : List SlotRef} {w : SlotRef}, w ∉ l → succIn l w = none
  | [], _, _ => rfl
  | a :: l, w, h => by
    have ha : a ≠ w := fun e => h (e ▸ List.mem_cons_self ..)
    simp only [succIn, ite_eq_right ha]
    exact succIn_of_not_mem (fun hm => h (List.mem_cons_of_mem _ hm))

theorem predAux_of_not_mem : ∀ {l : List SlotRef} {prev : Option SlotRef} {w : SlotRef},
    w ∉ l → predAux prev l w = none
  | [], _, _, _ => rfl
  | a :: l, prev, w, h => by
    have ha : a ≠ w := fun e => h (e ▸ List.mem_cons_self ..)
    simp only [predAux, ite_eq_right ha]
    exact predAux_of_not_mem (fun hm => h (List.mem_cons_of_mem _ hm))

theorem predIn_of_not_mem {l : List SlotRef} {w : SlotRef} (h : w ∉ l) : predIn l w = none :=
  predAux_of_not_mem h

/-- Past the head, the element before `w` does not depend on what precedes the list. -/
theorem predAux_irrel : ∀ {l : List SlotRef} {prev prev' : Option SlotRef} {w : SlotRef},
    l.head? ≠ some w → predAux prev l w = predAux prev' l w
  | [], _, _, _, _ => rfl
  | a :: l, prev, prev', w, h => by
    have ha : a ≠ w := fun e => h (by simp [e])
    simp only [predAux, ite_eq_right ha]

theorem predIn_cons (c : SlotRef) (l : List SlotRef) (w : SlotRef) :
    predIn (c :: l) w = if c = w then none else if l.head? = some w then some c else predIn l w := by
  unfold predIn
  simp only [predAux]
  by_cases hc : c = w
  · simp [hc]
  · rw [ite_eq_right hc, ite_eq_right hc]
    by_cases hh : l.head? = some w
    · rw [ite_eq_left hh]
      cases l with
      | nil => cases hh
      | cons a l => simp at hh; subst hh; simp [predAux]
    · rw [ite_eq_right hh]; exact predAux_irrel hh

theorem succIn_cons (c : SlotRef) (l : List SlotRef) (w : SlotRef) :
    succIn (c :: l) w = if c = w then l.head? else succIn l w := rfl

/-- The list without `n`. -/
abbrev drop (l : List SlotRef) (n : SlotRef) : List SlotRef := l.filter (fun x => decide (x ≠ n))

theorem drop_cons (a : SlotRef) (l : List SlotRef) (n : SlotRef) :
    drop (a :: l) n = if a = n then drop l n else a :: drop l n := by
  by_cases h : a = n <;> simp [drop, h]

theorem drop_of_not_mem : ∀ {l : List SlotRef} {n : SlotRef}, n ∉ l → drop l n = l
  | [], _, _ => rfl
  | a :: l, n, h => by
    have ha : a ≠ n := fun e => h (e ▸ List.mem_cons_self ..)
    rw [drop_cons, ite_eq_right ha, drop_of_not_mem (fun hm => h (List.mem_cons_of_mem _ hm))]

/-- Unlinking `n` from a duplicate-free list: the head becomes `n`'s successor
when `n` was the head. -/
theorem head_drop {l : List SlotRef} {n : SlotRef} (hnd : l.Nodup) :
    (drop l n).head? = if l.head? = some n then succIn l n else l.head? := by
  cases l with
  | nil => rfl
  | cons a l =>
    rw [drop_cons]
    by_cases ha : a = n
    · subst ha
      simp only [ite_true, List.head?_cons, succIn]
      rw [drop_of_not_mem (List.nodup_cons.mp hnd).1]
    · simp [ha]

theorem succIn_mem : ∀ {l : List SlotRef} {w x : SlotRef}, succIn l w = some x → x ∈ l
  | [], _, _, h => by cases h
  | a :: l, w, x, h => by
    simp only [succIn] at h
    split at h
    · cases l with
      | nil => cases h
      | cons b l => simp at h; subst h; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem _ (succIn_mem h)

/-- Unlinking `n`: the element whose successor was `n` takes `n`'s successor. -/
theorem succIn_drop : ∀ {l : List SlotRef} {n w : SlotRef}, l.Nodup → w ≠ n →
    succIn (drop l n) w = if succIn l w = some n then succIn l n else succIn l w
  | [], _, _, _, _ => rfl
  | a :: l, n, w, hnd, hw => by
    have ⟨haL, hnd'⟩ := List.nodup_cons.mp hnd
    rw [drop_cons]
    by_cases ha : a = n
    · subst ha
      have hwl : succIn (a :: l) w = succIn l w := by simp [succIn, Ne.symm hw]
      rw [ite_eq_left rfl, hwl, succIn_drop hnd' hw]
      simp only [succIn]
      by_cases hs : succIn l w = some a
      · exact absurd (succIn_mem hs) haL
      · rw [ite_eq_right hs, ite_eq_right hs]
    · rw [ite_eq_right ha]
      show (if a = w then (drop l n).head? else succIn (drop l n) w) =
        if (if a = w then l.head? else succIn l w) = some n then
          (if a = n then l.head? else succIn l n)
        else (if a = w then l.head? else succIn l w)
      rw [ite_eq_right ha]
      by_cases haw : a = w
      · simp only [ite_eq_left haw]; exact head_drop hnd'
      · simp only [ite_eq_right haw]; exact succIn_drop hnd' hw

theorem predAux_mem : ∀ {l : List SlotRef} {prev : Option SlotRef} {w x : SlotRef},
    predAux prev l w = some x → some x = prev ∨ x ∈ l
  | [], _, _, _, h => by cases h
  | a :: l, prev, w, x, h => by
    simp only [predAux] at h
    split at h
    · exact .inl h.symm
    · rcases predAux_mem h with h' | h'
      · cases h'; exact .inr (List.mem_cons_self ..)
      · exact .inr (List.mem_cons_of_mem _ h')

theorem predAux_drop : ∀ {l : List SlotRef} {prev : Option SlotRef} {n w : SlotRef},
    l.Nodup → w ≠ n → prev ≠ some n →
    predAux prev (drop l n) w =
      if predAux prev l w = some n then predAux prev l n else predAux prev l w
  | [], _, _, _, _, _, _ => rfl
  | a :: l, prev, n, w, hnd, hw, hp => by
    have ⟨haL, hnd'⟩ := List.nodup_cons.mp hnd
    rw [drop_cons]
    by_cases ha : a = n
    · subst ha
      rw [ite_eq_left rfl, drop_of_not_mem haL]
      simp only [predAux, ite_eq_right (Ne.symm hw)]
      by_cases hh : l.head? = some w
      · cases l with
        | nil => cases hh
        | cons b l =>
          simp at hh; subst hh
          simp [predAux]
      · have : predAux prev l w ≠ some a := fun e => by
          rw [predAux_irrel (prev' := none) hh] at e
          rcases predAux_mem e with e | e
          · cases e
          · exact haL e
        rw [predAux_irrel (prev := some a) (prev' := prev) hh, ite_eq_right this]
    · rw [ite_eq_right ha]
      simp only [predAux]
      by_cases haw : a = w
      · simp only [ite_eq_left haw, ite_eq_right ha]
        rw [ite_eq_right hp]
      · simp only [ite_eq_right haw, ite_eq_right ha]
        exact predAux_drop hnd' hw (fun e => ha (Option.some.inj e))

/-- Unlinking `n`: the element whose predecessor was `n` takes `n`'s predecessor. -/
theorem predIn_drop {l : List SlotRef} {n w : SlotRef} (hnd : l.Nodup) (hw : w ≠ n) :
    predIn (drop l n) w = if predIn l w = some n then predIn l n else predIn l w :=
  predAux_drop hnd hw (by simp)

theorem predIn_mem {l : List SlotRef} {w x : SlotRef} (h : predIn l w = some x) : x ∈ l := by
  rcases predAux_mem h with h | h
  · cases h
  · exact h

private theorem succIn_ne_head : ∀ {h : SlotRef} {t : List SlotRef} {a : SlotRef},
    (h :: t).Nodup → succIn (h :: t) a ≠ some h := by
  intro h t a hnd e
  have ⟨hT, _⟩ := List.nodup_cons.mp hnd
  rw [succIn_cons] at e
  split at e
  · exact hT (List.mem_of_mem_head? e)
  · exact hT (succIn_mem e)

/-- In a duplicate-free list, `b` follows `a` exactly when `a` precedes `b`. -/
theorem succIn_eq_iff_predIn : ∀ {l : List SlotRef} {a b : SlotRef}, l.Nodup →
    (succIn l a = some b ↔ predIn l b = some a)
  | [], _, _, _ => by simp [succIn, predIn, predAux]
  | c :: l, a, b, hnd => by
    have ⟨hcL, hnd'⟩ := List.nodup_cons.mp hnd
    rw [succIn_cons, predIn_cons]
    by_cases hca : c = a
    · subst hca
      rw [ite_eq_left rfl]
      by_cases hh : l.head? = some b
      · have hcb : c ≠ b := fun e => hcL (e ▸ List.mem_of_mem_head? hh)
        rw [ite_eq_right hcb, ite_eq_left hh]; simp [hh]
      · rw [ite_eq_right hh]
        by_cases hcb : c = b
        · rw [ite_eq_left hcb]
          exact ⟨fun e => absurd e hh, fun e => by cases e⟩
        · rw [ite_eq_right hcb]
          exact ⟨fun e => absurd e hh, fun e => absurd (predIn_mem e) hcL⟩
    · rw [ite_eq_right hca]
      by_cases hcb : c = b
      · subst hcb
        rw [ite_eq_left rfl]
        exact ⟨fun e => absurd (succIn_mem e) hcL, fun e => by cases e⟩
      · rw [ite_eq_right hcb]
        by_cases hh : l.head? = some b
        · rw [ite_eq_left hh]
          constructor
          · intro e
            cases l with
            | nil => cases hh
            | cons d l =>
              simp at hh; subst hh
              exact absurd e (succIn_ne_head hnd')
          · intro e; exact absurd (Option.some.inj e) hca
        · rw [ite_eq_right hh]; exact succIn_eq_iff_predIn hnd'

private theorem predAux_some_ne_none : ∀ {l : List SlotRef} {x n : SlotRef},
    n ∈ l → predAux (some x) l n ≠ none
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: l, x, n, h => by
    simp only [predAux]
    split
    · simp
    · exact predAux_some_ne_none ((List.mem_cons.mp h).resolve_left (Ne.symm ‹_›))

/-- A member has no predecessor exactly when it is the head. -/
theorem predIn_eq_none_iff {l : List SlotRef} {n : SlotRef} (h : n ∈ l) :
    predIn l n = none ↔ l.head? = some n := by
  cases l with
  | nil => exact absurd h List.not_mem_nil
  | cons a l =>
    rw [predIn_cons]
    by_cases ha : a = n
    · simp [ha]
    · rw [ite_eq_right ha]
      have hl : n ∈ l := (List.mem_cons.mp h).resolve_left (Ne.symm ha)
      simp only [List.head?_cons, Option.some.injEq, ha, iff_false]
      split
      · simp
      · unfold predIn
        rw [← predAux_irrel (prev := some a) ‹_›]
        exact predAux_some_ne_none hl


/-- The element after `r` in `x ++ y`: after its first place in `x` when it is
in `x` (the head of `y` when that place is `x`'s last), else after it in `y`. -/
theorem succIn_append : ∀ (x y : List SlotRef) (r : SlotRef),
    succIn (x ++ y) r = if r ∈ x then (succIn x r).or y.head? else succIn y r
  | [], y, r => by simp
  | a :: x, y, r => by
    rw [List.cons_append, succIn_cons, succIn_cons]
    by_cases ha : a = r
    · subst ha; simp [List.head?_append]
    · rw [ite_eq_right ha, ite_eq_right ha, succIn_append x y r]
      have : (r ∈ a :: x) ↔ r ∈ x := by simp [Ne.symm ha]
      simp only [this]

/-- The element before `r` in `x ++ y`, given the one before the list. -/
theorem predAux_append : ∀ (p : Option SlotRef) (x y : List SlotRef) (r : SlotRef),
    predAux p (x ++ y) r = if r ∈ x then predAux p x r else predAux (x.getLast?.or p) y r
  | p, [], y, r => by simp
  | p, a :: x, y, r => by
    rw [List.cons_append]; simp only [predAux]
    by_cases ha : a = r
    · subst ha; simp
    · rw [ite_eq_right ha, ite_eq_right ha, predAux_append (some a) x y r]
      have : (r ∈ a :: x) ↔ r ∈ x := by simp [Ne.symm ha]
      simp only [this]
      congr 1
      rw [List.getLast?_cons]
      cases x.getLast? <;> rfl

theorem predIn_append (x y : List SlotRef) (r : SlotRef) :
    predIn (x ++ y) r = if r ∈ x then predIn x r else predAux x.getLast? y r := by
  unfold predIn; rw [predAux_append]; simp

/-- Past a list whose head is not `r`, the element before `r` is its own. -/
theorem predAux_of_head_ne {l : List SlotRef} {r : SlotRef} (p : Option SlotRef)
    (h : l.head? ≠ some r) : predAux p l r = predIn l r :=
  predAux_irrel h

theorem predAux_of_head {l : List SlotRef} {r : SlotRef} (p : Option SlotRef)
    (h : l.head? = some r) : predAux p l r = p := by
  cases l with
  | nil => cases h
  | cons a l => simp at h; subst h; simp [predAux]

/-- The neighbours of `n` in `a ++ n :: b`, when `n` is not in `a`. -/
theorem succIn_mid {a b : List SlotRef} {n : SlotRef} (h : n ∉ a) :
    succIn (a ++ n :: b) n = b.head? := by
  rw [succIn_append, ite_eq_right h, succIn_cons, ite_eq_left rfl]

theorem predIn_mid {a b : List SlotRef} {n : SlotRef} (h : n ∉ a) :
    predIn (a ++ n :: b) n = a.getLast? := by
  rw [predIn_append, ite_eq_right h]; simp [predAux]

/-- A member has no successor only at the end. -/
theorem succIn_eq_none_iff : ∀ {l : List SlotRef} {r : SlotRef}, l.Nodup → r ∈ l →
    (succIn l r = none ↔ l.getLast? = some r)
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: l, r, hnd, h => by
    have ⟨haL, hnd'⟩ := List.nodup_cons.mp hnd
    rw [succIn_cons, List.getLast?_cons]
    by_cases ha : a = r
    · subst ha
      rw [ite_eq_left rfl]
      cases l with
      | nil => simp
      | cons b l =>
        simp only [List.head?_cons, reduceCtorEq, false_iff]
        intro e
        obtain ⟨z, hz⟩ : ∃ z, (b :: l).getLast? = some z := ⟨_, List.getLast?_cons⟩
        rw [hz] at e; simp only [Option.getD_some, Option.some.injEq] at e; subst e
        exact haL (List.mem_of_getLast? hz)
    · rw [ite_eq_right ha]
      have hl : r ∈ l := (List.mem_cons.mp h).resolve_left (Ne.symm ha)
      rw [succIn_eq_none_iff hnd' hl]
      cases hL : l.getLast? with
      | none => rw [List.getLast?_eq_none_iff] at hL; subst hL; cases hl
      | some z => simp

/-- Renaming the members of a list, injectively at `r`, renames `r`'s successor. -/
theorem succIn_map (f : SlotRef → SlotRef) : ∀ {l : List SlotRef} {r : SlotRef},
    (∀ x ∈ l, f x = f r → x = r) → succIn (l.map f) (f r) = (succIn l r).map f
  | [], _, _ => rfl
  | a :: l, r, h => by
    rw [List.map_cons, succIn_cons, succIn_cons]
    by_cases ha : a = r
    · subst ha; simp [List.head?_map]
    · have hf : f a ≠ f r := fun e => ha (h a (List.mem_cons_self ..) e)
      rw [ite_eq_right hf, ite_eq_right ha]
      exact succIn_map f (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem predAux_map (f : SlotRef → SlotRef) : ∀ {l : List SlotRef} {p : Option SlotRef} {r : SlotRef},
    (∀ x ∈ l, f x = f r → x = r) → predAux (p.map f) (l.map f) (f r) = (predAux p l r).map f
  | [], _, _, _ => rfl
  | a :: l, p, r, h => by
    rw [List.map_cons]; simp only [predAux]
    by_cases ha : a = r
    · subst ha; simp
    · have hf : f a ≠ f r := fun e => ha (h a (List.mem_cons_self ..) e)
      rw [ite_eq_right hf, ite_eq_right ha]
      exact predAux_map f (p := some a) (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem predIn_map (f : SlotRef → SlotRef) {l : List SlotRef} {r : SlotRef}
    (h : ∀ x ∈ l, f x = f r → x = r) : predIn (l.map f) (f r) = (predIn l r).map f :=
  predAux_map f (p := none) h

/-- In a duplicate-free list nothing follows or precedes itself. -/
theorem succIn_ne_self : ∀ {l : List SlotRef} {r : SlotRef}, l.Nodup → succIn l r ≠ some r
  | [], _, _ => by simp [succIn]
  | a :: l, r, hnd => by
    have ⟨haL, hnd'⟩ := List.nodup_cons.mp hnd
    rw [succIn_cons]
    split
    · next ha => subst ha; exact fun e => haL (List.mem_of_mem_head? e)
    · exact succIn_ne_self hnd'

theorem predIn_ne_self {l : List SlotRef} {r : SlotRef} (hnd : l.Nodup) : predIn l r ≠ some r :=
  fun e => succIn_ne_self hnd ((succIn_eq_iff_predIn hnd).mpr e)

end SlotList
namespace CapDerivationTree

/-- Each slot is the child of at most one edge: a slot holds one parent link. -/
def childrenUnique (cdt : CapDerivationTree) : Prop :=
  (cdt.edges.map (·.child)).Nodup

end CapDerivationTree

namespace CapDerivationTree

private theorem nodup_map_inj {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => absurd hx List.not_mem_nil
  | a :: l, h, x, y, hx, hy, hf => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with hxa | hxl <;> rcases List.mem_cons.mp hy with hya | hyl
    · exact hxa.trans hya.symm
    · subst hxa; exact (h.1 (List.mem_map.mpr ⟨y, hyl, hf.symm⟩)).elim
    · subst hya; exact (h.1 (List.mem_map.mpr ⟨x, hxl, hf⟩)).elim
    · exact nodup_map_inj h.2 hxl hyl hf

theorem parentOf_eq_none_iff (cdt : CapDerivationTree) (r : SlotRef) :
    cdt.parentOf r = none ↔ ∀ e ∈ cdt.edges, e.child ≠ r := by
  unfold parentOf
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  simp [CapDerivationEdge.isChildOf]

theorem parentOf_of_edge {cdt : CapDerivationTree} (hU : cdt.childrenUnique)
    {e : CapDerivationEdge} (he : e ∈ cdt.edges) : cdt.parentOf e.child = some e.parent := by
  unfold parentOf
  cases hF : cdt.edges.find? (·.isChildOf e.child) with
  | none =>
    rw [List.find?_eq_none] at hF
    exact absurd (by simp [CapDerivationEdge.isChildOf]) (hF e he)
  | some e' =>
    have hm := List.mem_of_find?_eq_some hF
    have hc : e'.child = e.child := by
      have := List.find?_some hF; simpa [CapDerivationEdge.isChildOf] using this
    simp only [Option.map_some]
    congr 1
    -- two edges with one child are one edge
    unfold childrenUnique at hU
    rw [nodup_map_inj hU hm he hc]

theorem mem_childrenOf_iff_parentOf {cdt : CapDerivationTree} (hU : cdt.childrenUnique)
    (p c : SlotRef) : c ∈ cdt.childrenOf p ↔ cdt.parentOf c = some p := by
  rw [mem_childrenOf]
  constructor
  · rintro ⟨e, he, rfl, rfl⟩; exact parentOf_of_edge hU he
  · intro h
    unfold parentOf at h
    cases hF : cdt.edges.find? (·.isChildOf c) with
    | none => rw [hF] at h; cases h
    | some e =>
      rw [hF] at h; cases h
      refine ⟨e, List.mem_of_find?_eq_some hF, rfl, ?_⟩
      have := List.find?_some hF; simpa [CapDerivationEdge.isChildOf] using this

end CapDerivationTree

namespace CapDerivationTree

theorem childrenOf_nodup {cdt : CapDerivationTree} (hU : cdt.childrenUnique) (p : SlotRef) :
    (cdt.childrenOf p).Nodup := by
  unfold childrenOf
  exact hU.sublist ((List.filter_sublist).map _)

theorem parentOf_addEdge (cdt : CapDerivationTree) (p c r : SlotRef) (op : DerivationOp) :
    (cdt.addEdge p c op).parentOf r = if r = c then some p else cdt.parentOf r := by
  unfold parentOf; rw [addEdge_edges]
  by_cases h : r = c
  · subst h; simp [CapDerivationEdge.isChildOf]
  · have h' : ¬ (c = r) := fun e => h e.symm
    simp [CapDerivationEdge.isChildOf, h, h']

theorem childrenOf_addEdge (cdt : CapDerivationTree) (p c q : SlotRef) (op : DerivationOp) :
    (cdt.addEdge p c op).childrenOf q = if q = p then c :: cdt.childrenOf q else cdt.childrenOf q := by
  unfold childrenOf; rw [addEdge_edges]
  by_cases h : q = p
  · subst h; simp [CapDerivationEdge.isParentOf]
  · have h' : ¬ (p = q) := fun e => h e.symm
    simp [CapDerivationEdge.isParentOf, h, h']

theorem parentOf_of_not_mentions {cdt : CapDerivationTree} {c : SlotRef} (h : ¬ cdt.mentions c) :
    cdt.parentOf c = none :=
  (parentOf_eq_none_iff cdt c).mpr fun e he hc => h (.inl ⟨e, he, .inr hc⟩)

theorem childrenOf_of_not_mentions {cdt : CapDerivationTree} {c : SlotRef} (h : ¬ cdt.mentions c) :
    cdt.childrenOf c = [] := by
  rcases hL : cdt.childrenOf c with _ | ⟨x, l⟩
  · rfl
  · obtain ⟨e, he, hp, -⟩ := childrenOf_to_edge cdt c x (hL ▸ List.mem_cons_self ..)
    exact absurd (.inl ⟨e, he, .inl hp⟩) h

theorem not_mem_childrenOf_of_not_mentions {cdt : CapDerivationTree} {c : SlotRef}
    (h : ¬ cdt.mentions c) (q : SlotRef) : c ∉ cdt.childrenOf q := fun hm => by
  obtain ⟨e, he, -, hc⟩ := childrenOf_to_edge cdt q c hm
  exact h (.inl ⟨e, he, .inr hc⟩)

end CapDerivationTree


namespace CapDerivationTree

theorem childrenUnique_sublist {cdt cdt' : CapDerivationTree} (h : cdt.childrenUnique)
    (hs : cdt'.edges.Sublist cdt.edges) : cdt'.childrenUnique :=
  h.sublist (hs.map _)

/-- Under unique children, the parent read is the edge relation. -/
theorem parentOf_eq_some_iff {cdt : CapDerivationTree} (hU : cdt.childrenUnique) (p r : SlotRef) :
    cdt.parentOf r = some p ↔ ∃ e ∈ cdt.edges, e.parent = p ∧ e.child = r := by
  rw [← mem_childrenOf_iff_parentOf hU, mem_childrenOf]

end CapDerivationTree


/-! ### Sibling chains

A slot with a parent has its parent's children for siblings; a slot with no
parent has the root chain that lists it, or itself alone when no chain does. -/

namespace SlotList

/-- The chain of `cs` that holds `r`, or `[r]` when none does. -/
noncomputable def chainOf (cs : List (List SlotRef)) (r : SlotRef) : List SlotRef :=
  (cs.find? fun c => decide (r ∈ c)).getD [r]

/-- Two chains of a duplicate-free family that share a member are one chain. -/
theorem chain_eq_of_mem : ∀ {cs : List (List SlotRef)}, cs.flatten.Nodup →
    ∀ {C D : List SlotRef} {x : SlotRef}, C ∈ cs → D ∈ cs → x ∈ C → x ∈ D → C = D
  | [], _, _, _, _, hC, _, _, _ => absurd hC List.not_mem_nil
  | F :: cs, hnd, C, D, x, hC, hD, hxC, hxD => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    obtain ⟨-, hnd', hdis⟩ := hnd
    rcases List.mem_cons.mp hC with hCF | hC' <;> rcases List.mem_cons.mp hD with hDF | hD'
    · rw [hCF, hDF]
    · rw [hCF] at hxC; exact absurd rfl (hdis x hxC x (List.mem_flatten.mpr ⟨D, hD', hxD⟩))
    · rw [hDF] at hxD; exact absurd rfl (hdis x hxD x (List.mem_flatten.mpr ⟨C, hC', hxC⟩))
    · exact chain_eq_of_mem hnd' hC' hD' hxC hxD

theorem chainOf_of_mem {cs : List (List SlotRef)} (hnd : cs.flatten.Nodup) {C : List SlotRef}
    {r : SlotRef} (hC : C ∈ cs) (hr : r ∈ C) : chainOf cs r = C := by
  unfold chainOf
  cases hF : cs.find? (fun c => decide (r ∈ c)) with
  | none =>
    rw [List.find?_eq_none] at hF
    exact absurd (decide_eq_true hr) (hF C hC)
  | some D =>
    have hD := List.mem_of_find?_eq_some hF
    have hrD : r ∈ D := by have := List.find?_some hF; simpa using this
    exact chain_eq_of_mem hnd hD hC hrD hr

theorem chainOf_of_not_mem {cs : List (List SlotRef)} {r : SlotRef} (h : r ∉ cs.flatten) :
    chainOf cs r = [r] := by
  unfold chainOf
  rw [show cs.find? (fun c => decide (r ∈ c)) = none from List.find?_eq_none.mpr fun C hC hr =>
    h (List.mem_flatten.mpr ⟨C, hC, of_decide_eq_true hr⟩)]
  rfl

theorem chainOf_cases (cs : List (List SlotRef)) (r : SlotRef) :
    (∃ C ∈ cs, r ∈ C ∧ chainOf cs r = C) ∨ (r ∉ cs.flatten ∧ chainOf cs r = [r]) := by
  unfold chainOf
  cases hF : cs.find? (fun c => decide (r ∈ c)) with
  | none =>
    refine .inr ⟨fun hm => ?_, rfl⟩
    obtain ⟨C, hC, hr⟩ := List.mem_flatten.mp hm
    exact absurd (decide_eq_true hr) (List.find?_eq_none.mp hF C hC)
  | some D =>
    exact .inl ⟨D, List.mem_of_find?_eq_some hF, by have := List.find?_some hF; simpa using this, rfl⟩

theorem mem_chainOf_self (cs : List (List SlotRef)) (r : SlotRef) : r ∈ chainOf cs r := by
  rcases chainOf_cases cs r with ⟨C, -, hr, e⟩ | ⟨-, e⟩ <;> rw [e]
  · exact hr
  · exact List.mem_singleton_self r

theorem chainOf_nodup {cs : List (List SlotRef)} (hnd : cs.flatten.Nodup) (r : SlotRef) :
    (chainOf cs r).Nodup := by
  rcases chainOf_cases cs r with ⟨C, hC, -, e⟩ | ⟨-, e⟩ <;> rw [e]
  · exact hnd.sublist (List.sublist_flatten_of_mem hC)
  · simp

theorem mem_chainOf {cs : List (List SlotRef)} {r x : SlotRef} (h : x ∈ chainOf cs r) :
    x ∈ cs.flatten ∨ x = r := by
  rcases chainOf_cases cs r with ⟨C, hC, -, e⟩ | ⟨-, e⟩ <;> rw [e] at h
  · exact .inl (List.mem_flatten.mpr ⟨C, hC, h⟩)
  · exact .inr (List.mem_singleton.mp h)

theorem chainOf_eq_of_mem {cs : List (List SlotRef)} (hnd : cs.flatten.Nodup) {r x : SlotRef}
    (h : x ∈ chainOf cs r) : chainOf cs x = chainOf cs r := by
  rcases chainOf_cases cs r with ⟨C, hC, -, e⟩ | ⟨-, e⟩ <;> rw [e] at h ⊢
  · exact chainOf_of_mem hnd hC h
  · rw [List.mem_singleton.mp h]; exact e

end SlotList

namespace CapDerivationTree

/-- **The root chain holding `r`**: the chain of `rootChains` that lists it, or
`[r]` when none does. -/
noncomputable def rootChain (cdt : CapDerivationTree) (r : SlotRef) : List SlotRef :=
  SlotList.chainOf cdt.rootChains r

/-- **The siblings of `r`, `r` among them**, in link order: its parent's
children, or its root chain when it has no parent. -/
noncomputable def siblingsOf (cdt : CapDerivationTree) (r : SlotRef) : List SlotRef :=
  match cdt.parentOf r with
  | some p => cdt.childrenOf p
  | none => cdt.rootChain r

theorem siblingsOf_of_parent {cdt : CapDerivationTree} {r p : SlotRef}
    (h : cdt.parentOf r = some p) : cdt.siblingsOf r = cdt.childrenOf p := by
  unfold siblingsOf; rw [h]

theorem siblingsOf_of_root {cdt : CapDerivationTree} {r : SlotRef}
    (h : cdt.parentOf r = none) : cdt.siblingsOf r = cdt.rootChain r := by
  unfold siblingsOf; rw [h]

/-- No slot of a root chain has a parent. -/
def rootsParentless (cdt : CapDerivationTree) : Prop :=
  ∀ r ∈ cdt.rootChains.flatten, cdt.parentOf r = none

theorem mem_siblingsOf_self {cdt : CapDerivationTree} (hU : cdt.childrenUnique) (r : SlotRef) :
    r ∈ cdt.siblingsOf r := by
  unfold siblingsOf
  cases hP : cdt.parentOf r with
  | some p => exact (mem_childrenOf_iff_parentOf hU p r).mpr hP
  | none => exact SlotList.mem_chainOf_self _ r

theorem siblingsOf_nodup {cdt : CapDerivationTree} (hU : cdt.childrenUnique)
    (hnd : cdt.rootChains.flatten.Nodup) (r : SlotRef) : (cdt.siblingsOf r).Nodup := by
  unfold siblingsOf
  cases cdt.parentOf r with
  | some p => exact childrenOf_nodup hU p
  | none => exact SlotList.chainOf_nodup hnd r

/-- A sibling's siblings are one's own. -/
theorem siblingsOf_eq_of_mem {cdt : CapDerivationTree} (hU : cdt.childrenUnique)
    (hnd : cdt.rootChains.flatten.Nodup) (hR : cdt.rootsParentless) {r x : SlotRef}
    (h : x ∈ cdt.siblingsOf r) : cdt.siblingsOf x = cdt.siblingsOf r := by
  unfold siblingsOf at h ⊢
  cases hP : cdt.parentOf r with
  | some p =>
    rw [hP] at h
    rw [(mem_childrenOf_iff_parentOf hU p x).mp h]
  | none =>
    rw [hP] at h
    have hx : cdt.parentOf x = none := by
      rcases SlotList.mem_chainOf h with hm | rfl
      · exact hR x hm
      · exact hP
    rw [hx]; exact SlotList.chainOf_eq_of_mem hnd h

end CapDerivationTree


/-- The five relations of a slot in the tree: its parent, its first and last
children, and its neighbours among its siblings. -/
inductive TreeField where
  | parent | firstChild | lastChild | next | prev

/-- `TreeField`'s equality, for proofs only: no kernel code compares two of them,
so it compiles to nothing (WS-KI KI2). -/
noncomputable instance : DecidableEq TreeField :=
  decEqVia TreeField.ctorIdx fun a b h => by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- A reading of every slot's place in the tree. -/
abbrev TreeView := SlotRef → TreeField → Option SlotRef

/-- **`T` reads the tree, in seL4's order.**  Each slot's parent is its parent in
the tree, its first child the newest of its children and its last child the
oldest, and its next and previous siblings its neighbours among its siblings
(`siblingsOf`): its parent's children, newest first, or, for a slot with no
parent, its root chain.  No slot is the child of two edges, the root chains list
each slot at most once, and none of them has a parent.  A slot the tree does not
name therefore has no place at all. -/
structure TreeAgrees (T : TreeView) (cdt : CapDerivationTree) : Prop where
  childrenUnique : cdt.childrenUnique
  rootsNodup : cdt.rootChains.flatten.Nodup
  rootsParentless : cdt.rootsParentless
  parent : ∀ r, T r .parent = cdt.parentOf r
  firstChild : ∀ p, T p .firstChild = (cdt.childrenOf p).head?
  lastChild : ∀ p, T p .lastChild = (cdt.childrenOf p).getLast?
  next : ∀ r, T r .next = SlotList.succIn (cdt.siblingsOf r) r
  prev : ∀ r, T r .prev = SlotList.predIn (cdt.siblingsOf r) r

theorem CapDerivationTree.childrenOf_length_le (cdt : CapDerivationTree) (p : SlotRef) :
    (cdt.childrenOf p).length ≤ cdt.edges.length := by
  unfold childrenOf; rw [List.length_map]; exact List.length_filter_le _ _

namespace TreeAgrees

open CapDerivationTree

variable {T : TreeView} {cdt : CapDerivationTree}

theorem siblingsOf_nodup (h : TreeAgrees T cdt) (r : SlotRef) : (cdt.siblingsOf r).Nodup :=
  CapDerivationTree.siblingsOf_nodup h.childrenUnique h.rootsNodup r

theorem mem_siblingsOf_self (h : TreeAgrees T cdt) (r : SlotRef) : r ∈ cdt.siblingsOf r :=
  CapDerivationTree.mem_siblingsOf_self h.childrenUnique r

theorem siblingsOf_eq_of_mem (h : TreeAgrees T cdt) {r x : SlotRef} (hx : x ∈ cdt.siblingsOf r) :
    cdt.siblingsOf x = cdt.siblingsOf r :=
  CapDerivationTree.siblingsOf_eq_of_mem h.childrenUnique h.rootsNodup h.rootsParentless hx

/-- A child's siblings are its parent's children. -/
theorem siblingsOf_of_mem_children (h : TreeAgrees T cdt) {p r : SlotRef}
    (hr : r ∈ cdt.childrenOf p) : cdt.siblingsOf r = cdt.childrenOf p :=
  siblingsOf_of_parent ((mem_childrenOf_iff_parentOf h.childrenUnique p r).mp hr)

/-- **`x` follows `r` exactly when `r` precedes `x`.** -/
theorem next_eq_some_iff (h : TreeAgrees T cdt) (r x : SlotRef) :
    T r .next = some x ↔ T x .prev = some r := by
  rw [h.next, h.prev]
  constructor
  · intro e
    rw [h.siblingsOf_eq_of_mem (SlotList.succIn_mem e)]
    exact (SlotList.succIn_eq_iff_predIn (h.siblingsOf_nodup r)).mp e
  · intro e
    rw [h.siblingsOf_eq_of_mem (SlotList.predIn_mem e)]
    exact (SlotList.succIn_eq_iff_predIn (h.siblingsOf_nodup x)).mpr e

/-- **`x` is `p`'s first child** exactly when `p` is its parent and nothing precedes it. -/
theorem firstChild_eq_some_iff (h : TreeAgrees T cdt) (p x : SlotRef) :
    T p .firstChild = some x ↔ T x .parent = some p ∧ T x .prev = none := by
  rw [h.firstChild, h.parent, h.prev]
  constructor
  · intro e
    have hx := List.mem_of_mem_head? e
    refine ⟨(mem_childrenOf_iff_parentOf h.childrenUnique p x).mp hx, ?_⟩
    rw [h.siblingsOf_of_mem_children hx]
    exact (SlotList.predIn_eq_none_iff hx).mpr e
  · rintro ⟨e1, e2⟩
    have hx := (mem_childrenOf_iff_parentOf h.childrenUnique p x).mpr e1
    rw [h.siblingsOf_of_mem_children hx] at e2
    exact (SlotList.predIn_eq_none_iff hx).mp e2

/-- **`x` is `p`'s last child** exactly when `p` is its parent and nothing follows it. -/
theorem lastChild_eq_some_iff (h : TreeAgrees T cdt) (p x : SlotRef) :
    T p .lastChild = some x ↔ T x .parent = some p ∧ T x .next = none := by
  rw [h.lastChild, h.parent, h.next]
  have hnd := childrenOf_nodup h.childrenUnique p
  constructor
  · intro e
    have hx := List.mem_of_getLast? e
    refine ⟨(mem_childrenOf_iff_parentOf h.childrenUnique p x).mp hx, ?_⟩
    rw [h.siblingsOf_of_mem_children hx]
    exact (SlotList.succIn_eq_none_iff hnd hx).mpr e
  · rintro ⟨e1, e2⟩
    have hx := (mem_childrenOf_iff_parentOf h.childrenUnique p x).mpr e1
    rw [h.siblingsOf_of_mem_children hx] at e2
    exact (SlotList.succIn_eq_none_iff hnd hx).mp e2

/-- Siblings have one parent. -/
theorem parent_of_next (h : TreeAgrees T cdt) {r x : SlotRef} (e : T r .next = some x) :
    T x .parent = T r .parent := by
  rw [h.next] at e
  have hx := SlotList.succIn_mem e
  rw [h.parent, h.parent]
  unfold siblingsOf at hx
  cases hP : cdt.parentOf r with
  | some p => rw [hP] at hx; exact (mem_childrenOf_iff_parentOf h.childrenUnique p x).mp hx
  | none =>
    rw [hP] at hx
    rcases SlotList.mem_chainOf hx with hm | rfl
    · exact h.rootsParentless x hm
    · exact hP

/-- A slot has a first child exactly when it has a last one. -/
theorem firstChild_eq_none_iff (h : TreeAgrees T cdt) (p : SlotRef) :
    T p .firstChild = none ↔ T p .lastChild = none := by
  rw [h.firstChild, h.lastChild, List.head?_eq_none_iff, List.getLast?_eq_none_iff]

theorem parent_eq_some_iff (h : TreeAgrees T cdt) (r p : SlotRef) :
    T r .parent = some p ↔ r ∈ cdt.childrenOf p := by
  rw [h.parent, mem_childrenOf_iff_parentOf h.childrenUnique]

/-- A slot outside the tree has itself alone for siblings. -/
theorem siblingsOf_of_not_mentions {r : SlotRef} (hn : ¬ cdt.mentions r) :
    cdt.siblingsOf r = [r] := by
  rw [siblingsOf_of_root (parentOf_of_not_mentions hn)]
  exact SlotList.chainOf_of_not_mem (not_root_of_not_mentions hn)

/-- **A slot the tree does not name holds no link.** -/
theorem none_of_not_mentions (h : TreeAgrees T cdt) {r : SlotRef} (hn : ¬ cdt.mentions r)
    (f : TreeField) : T r f = none := by
  cases f
  · rw [h.parent r, parentOf_of_not_mentions hn]
  · rw [h.firstChild r, childrenOf_of_not_mentions hn]; rfl
  · rw [h.lastChild r, childrenOf_of_not_mentions hn]; rfl
  · rw [h.next r, siblingsOf_of_not_mentions hn]; simp [SlotList.succIn]
  · rw [h.prev r, siblingsOf_of_not_mentions hn]; simp [SlotList.predIn, SlotList.predAux]

/-- A slot's sibling other than itself is a slot the tree names. -/
theorem mentions_of_sibling {r x : SlotRef} (hx : x ∈ cdt.siblingsOf r) (hxr : x ≠ r) :
    cdt.mentions x := by
  unfold siblingsOf at hx
  cases hP : cdt.parentOf r with
  | some p =>
    rw [hP] at hx
    obtain ⟨e, he, -, hc⟩ := (mem_childrenOf cdt p x).mp hx
    exact .inl ⟨e, he, .inr hc⟩
  | none =>
    rw [hP] at hx
    rcases SlotList.mem_chainOf hx with hm | e
    · exact .inr hm
    · exact absurd e hxr

/-- A slot's successor or predecessor is not itself. -/
theorem next_ne_self (h : TreeAgrees T cdt) (r : SlotRef) : T r .next ≠ some r := by
  rw [h.next]; exact SlotList.succIn_ne_self (h.siblingsOf_nodup r)

theorem prev_ne_self (h : TreeAgrees T cdt) (r : SlotRef) : T r .prev ≠ some r := by
  rw [h.prev]; exact SlotList.predIn_ne_self (h.siblingsOf_nodup r)

/-- **Every link names a slot the tree names.** -/
theorem target_mentions (h : TreeAgrees T cdt) {r : SlotRef} {f : TreeField} {x : SlotRef}
    (hx : T r f = some x) : cdt.mentions x := by
  cases f
  · rw [h.parent r] at hx
    obtain ⟨e, he, hp, -⟩ := (parentOf_eq_some_iff h.childrenUnique x r).mp hx
    exact .inl ⟨e, he, .inl hp⟩
  · rw [h.firstChild r] at hx
    obtain ⟨e, he, -, hc⟩ := (mem_childrenOf cdt r x).mp (List.mem_of_mem_head? hx)
    exact .inl ⟨e, he, .inr hc⟩
  · rw [h.lastChild r] at hx
    obtain ⟨e, he, -, hc⟩ := (mem_childrenOf cdt r x).mp (List.mem_of_getLast? hx)
    exact .inl ⟨e, he, .inr hc⟩
  · have hne : x ≠ r := fun e => h.next_ne_self r (e ▸ hx)
    rw [h.next r] at hx
    exact mentions_of_sibling (SlotList.succIn_mem hx) hne
  · have hne : x ≠ r := fun e => h.prev_ne_self r (e ▸ hx)
    rw [h.prev r] at hx
    exact mentions_of_sibling (SlotList.predIn_mem hx) hne

/-- **An empty tree agrees with links that are all empty**: the state the
default state starts from. -/
theorem of_empty {T' : TreeView} {t : CapDerivationTree} (hE : t.edges = [])
    (hR : t.rootChains = []) (hL : ∀ r f, T' r f = none) : TreeAgrees T' t := by
  have hn : ∀ r, ¬ t.mentions r := by
    rintro r (⟨e, he, -⟩ | hr)
    · rw [hE] at he; cases he
    · rw [hR] at hr; cases hr
  refine ⟨by unfold CapDerivationTree.childrenUnique; rw [hE]; exact List.nodup_nil,
    (by rw [hR]; exact List.nodup_nil), (fun r hr => by rw [hR] at hr; cases hr),
    fun r => ?_, fun p => ?_, fun p => ?_, fun r => ?_, fun r => ?_⟩
  · rw [hL, parentOf_of_not_mentions (hn r)]
  · rw [hL, childrenOf_of_not_mentions (hn p)]; rfl
  · rw [hL, childrenOf_of_not_mentions (hn p)]; rfl
  · rw [hL, siblingsOf_of_not_mentions (hn r)]; simp [SlotList.succIn]
  · rw [hL, siblingsOf_of_not_mentions (hn r)]; simp [SlotList.predIn, SlotList.predAux]

/-- An acyclic tree has no node that is its own parent. -/
theorem parentOf_ne_self_of_wf (h : TreeAgrees T cdt) (hWF : cdt.edgeWellFounded) (n : SlotRef) :
    cdt.parentOf n ≠ some n := fun hp => by
  obtain ⟨e, he, hpe, hce⟩ := (parentOf_eq_some_iff h.childrenUnique n n).mp hp
  exact edgeWellFounded_no_self_edge hWF he (hpe.trans hce.symm)

end TreeAgrees

namespace TreeView

/-- **The places after `addEdge p c`**: `c` is `p`'s first child, before the old
first one, and `p`'s last child too when it had none. -/
noncomputable def addChild (T : TreeView) (p c : SlotRef) : TreeView := fun r f =>
  match f with
  | .parent => if r = c then some p else T r .parent
  | .firstChild => if r = p then some c else T r .firstChild
  | .lastChild => if r = p then (T p .lastChild).or (some c) else T r .lastChild
  | .next => if r = c then T p .firstChild else T r .next
  | .prev => if T p .firstChild = some r then some c else if r = c then none else T r .prev

theorem addChild_parent (T : TreeView) (p c r : SlotRef) :
    T.addChild p c r .parent = if r = c then some p else T r .parent := rfl

theorem addChild_firstChild (T : TreeView) (p c r : SlotRef) :
    T.addChild p c r .firstChild = if r = p then some c else T r .firstChild := rfl

theorem addChild_lastChild (T : TreeView) (p c r : SlotRef) :
    T.addChild p c r .lastChild =
      if r = p then (T p .lastChild).or (some c) else T r .lastChild := rfl

theorem addChild_next (T : TreeView) (p c r : SlotRef) :
    T.addChild p c r .next = if r = c then T p .firstChild else T r .next := rfl

theorem addChild_prev (T : TreeView) (p c r : SlotRef) :
    T.addChild p c r .prev =
      if T p .firstChild = some r then some c else if r = c then none else T r .prev := rfl

end TreeView

namespace TreeAgrees

open CapDerivationTree TreeView

variable {T : TreeView} {cdt : CapDerivationTree}

/-- **Adding an edge to a slot outside the tree** gives `addChild`'s places: the new slot becomes its source's first
child, which is right after the source in the tree's preorder. -/
theorem addChild (h : TreeAgrees T cdt) {p c : SlotRef} (op : DerivationOp)
    (hc : ¬ cdt.mentions c) (hpc : p ≠ c) :
    TreeAgrees (T.addChild p c) (cdt.addEdge p c op) := by
  have hU := h.childrenUnique
  have hcN : cdt.parentOf c = none := parentOf_of_not_mentions hc
  have hNotChild : ∀ q, c ∉ cdt.childrenOf q := not_mem_childrenOf_of_not_mentions hc
  have hcR : c ∉ cdt.rootChains.flatten := not_root_of_not_mentions hc
  have hcp : c ≠ p := fun e => hpc e.symm
  have hU' : (cdt.addEdge p c op).childrenUnique := by
    unfold CapDerivationTree.childrenUnique; rw [CapDerivationTree.addEdge_edges]
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, hU⟩
    obtain ⟨e, he, hec⟩ := List.mem_map.mp hm
    exact hNotChild e.parent ((mem_childrenOf cdt _ _).mpr ⟨e, he, rfl, hec⟩)
  -- the siblings after the add
  have hRC : ∀ r, (cdt.addEdge p c op).rootChain r = cdt.rootChain r := fun r => rfl
  have hSibC : (cdt.addEdge p c op).siblingsOf c = c :: cdt.childrenOf p := by
    rw [siblingsOf_of_parent (by rw [parentOf_addEdge, ite_eq_left rfl]), childrenOf_addEdge, ite_eq_left rfl]
  have hSib : ∀ r, r ≠ c → (cdt.addEdge p c op).siblingsOf r =
      if cdt.parentOf r = some p then c :: cdt.childrenOf p else cdt.siblingsOf r := by
    intro r hr
    unfold siblingsOf
    rw [parentOf_addEdge, ite_eq_right hr]
    cases hP : cdt.parentOf r with
    | none => simp [hRC]
    | some q =>
      simp only [childrenOf_addEdge, Option.some.injEq]
      by_cases hq : q = p
      · simp [hq]
      · simp [hq]
  refine ⟨hU', h.rootsNodup, fun r hr => ?_, fun r => ?_, fun q => ?_, fun q => ?_, fun r => ?_,
    fun r => ?_⟩
  · have hrc : r ≠ c := fun e => hcR (e ▸ hr)
    rw [parentOf_addEdge, ite_eq_right hrc]; exact h.rootsParentless r hr
  · rw [addChild_parent, parentOf_addEdge]
    split
    · rfl
    · exact h.parent r
  · rw [addChild_firstChild, childrenOf_addEdge]
    by_cases hq : q = p
    · simp [hq]
    · simp only [ite_eq_right hq]; exact h.firstChild q
  · rw [addChild_lastChild, childrenOf_addEdge]
    by_cases hq : q = p
    · subst hq; rw [ite_eq_left rfl, ite_eq_left rfl, h.lastChild, List.getLast?_cons]
      cases (cdt.childrenOf q).getLast? <;> rfl
    · simp only [ite_eq_right hq]; exact h.lastChild q
  · rw [addChild_next]
    by_cases hr : r = c
    · subst hr
      rw [ite_eq_left rfl, hSibC, SlotList.succIn_cons, ite_eq_left rfl]
      exact h.firstChild p
    · rw [ite_eq_right hr, hSib r hr, h.next r]
      split
      · next hP => rw [SlotList.succIn_cons, ite_eq_right (Ne.symm hr), siblingsOf_of_parent hP]
      · rfl
  · rw [addChild_prev, h.firstChild p]
    by_cases hr : r = c
    · subst hr
      have : (cdt.childrenOf p).head? ≠ some r := fun e => hNotChild p (List.mem_of_mem_head? e)
      rw [ite_eq_right this, ite_eq_left rfl, hSibC, SlotList.predIn_cons, ite_eq_left rfl]
    · rw [ite_eq_right hr, hSib r hr]
      by_cases hhd : (cdt.childrenOf p).head? = some r
      · rw [ite_eq_left hhd]
        have hmem := List.mem_of_mem_head? hhd
        rw [ite_eq_left ((mem_childrenOf_iff_parentOf hU p r).mp hmem), SlotList.predIn_cons,
          ite_eq_right (Ne.symm hr), ite_eq_left hhd]
      · rw [ite_eq_right hhd, h.prev r]
        split
        · next hP =>
          rw [SlotList.predIn_cons, ite_eq_right (Ne.symm hr), ite_eq_right hhd, siblingsOf_of_parent hP]
        · rfl

end TreeAgrees

namespace TreeView

/-- **The places after `appendRoot r`**, `t` the root chain's last slot, if any:
`r` comes after `t`. -/
noncomputable def appendRoot (T : TreeView) (t : Option SlotRef) (r : SlotRef) : TreeView := fun x f =>
  if f = .prev ∧ x = r ∧ t.isSome then t
  else if f = .next ∧ some x = t then some r else T x f

theorem appendRoot_apply (T : TreeView) (t : Option SlotRef) (r x : SlotRef) (f : TreeField) :
    T.appendRoot t r x f =
      if f = .prev ∧ x = r ∧ t.isSome then t
      else if f = .next ∧ some x = t then some r else T x f := rfl

end TreeView


namespace CapDerivationTree

/-- The first root chain (empty when there is none) — where `appendRoot` lays its slot. -/
noncomputable def firstChain (cdt : CapDerivationTree) : List SlotRef :=
  cdt.rootChains.head?.getD []

theorem appendRoot_rootChains_eq (cdt : CapDerivationTree) (r : SlotRef) :
    (cdt.appendRoot r).rootChains = (cdt.firstChain ++ [r]) :: cdt.rootChains.tail := by
  rw [appendRoot_rootChains]; unfold firstChain
  cases cdt.rootChains <;> rfl

theorem rootChains_flatten_eq (cdt : CapDerivationTree) :
    cdt.rootChains.flatten = cdt.firstChain ++ cdt.rootChains.tail.flatten := by
  unfold firstChain; cases cdt.rootChains <;> simp

theorem rootChain_of_mem_firstChain {cdt : CapDerivationTree} (hnd : cdt.rootChains.flatten.Nodup)
    {x : SlotRef} (hx : x ∈ cdt.firstChain) : cdt.rootChain x = cdt.firstChain := by
  unfold firstChain at hx ⊢; unfold rootChain
  cases hCs : cdt.rootChains with
  | nil => rw [hCs] at hx; cases hx
  | cons D T =>
    rw [hCs] at hx hnd
    simp only [List.head?_cons, Option.getD_some] at hx ⊢
    exact SlotList.chainOf_of_mem hnd (List.mem_cons_self ..) hx

theorem parentOf_appendRoot (cdt : CapDerivationTree) (r x : SlotRef) :
    (cdt.appendRoot r).parentOf x = cdt.parentOf x := rfl

theorem childrenOf_appendRoot (cdt : CapDerivationTree) (r x : SlotRef) :
    (cdt.appendRoot r).childrenOf x = cdt.childrenOf x := rfl

/-- An added edge names its two endpoints and nothing else new. -/
theorem mentions_addEdge (cdt : CapDerivationTree) (p c : SlotRef) (op : DerivationOp)
    (x : SlotRef) : (cdt.addEdge p c op).mentions x ↔ cdt.mentions x ∨ x = p ∨ x = c := by
  unfold mentions
  simp only [addEdge_edges, addEdge_rootChains, List.mem_cons]
  constructor
  · rintro (⟨e, rfl | he, h⟩ | hr)
    · rcases h with h | h
      · exact .inr (.inl h.symm)
      · exact .inr (.inr h.symm)
    · exact .inl (.inl ⟨e, he, h⟩)
    · exact .inl (.inr hr)
  · rintro ((⟨e, he, h⟩ | hr) | rfl | rfl)
    · exact .inl ⟨e, .inr he, h⟩
    · exact .inr hr
    · exact .inl ⟨_, .inl rfl, .inl rfl⟩
    · exact .inl ⟨_, .inl rfl, .inr rfl⟩

/-- An appended root ends the first chain. -/
theorem firstChain_appendRoot (cdt : CapDerivationTree) (r : SlotRef) :
    (cdt.appendRoot r).firstChain = cdt.firstChain ++ [r] := by
  unfold firstChain; rw [appendRoot_rootChains_eq]; rfl

theorem firstChain_addEdge (cdt : CapDerivationTree) (p c : SlotRef) (op : DerivationOp) :
    (cdt.addEdge p c op).firstChain = cdt.firstChain := by
  unfold firstChain; rw [addEdge_rootChains]

/-- An appended root is the one slot newly named. -/
theorem mentions_appendRoot (cdt : CapDerivationTree) (r x : SlotRef) :
    (cdt.appendRoot r).mentions x ↔ cdt.mentions x ∨ x = r := by
  unfold mentions
  rw [rootChains_flatten_eq (cdt.appendRoot r), rootChains_flatten_eq cdt, firstChain_appendRoot,
    appendRoot_rootChains_eq, appendRoot_edges]
  simp only [List.tail_cons, List.mem_append, List.mem_singleton]
  constructor
  · rintro (h | (h | h) | h)
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inr h
    · exact .inl (.inr (.inr h))
  · rintro ((h | h | h) | h)
    · exact .inl h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inr h)
    · exact .inr (.inl (.inr h))

/-- An appended root adds no edge, so no cycle. -/
theorem appendRoot_edgeWellFounded {cdt : CapDerivationTree} (h : cdt.edgeWellFounded)
    (r : SlotRef) : (cdt.appendRoot r).edgeWellFounded :=
  edgeWellFounded_sub cdt _ h (by simp)

end CapDerivationTree

namespace TreeAgrees

open CapDerivationTree TreeView

variable {T : TreeView} {cdt : CapDerivationTree}

/-- **Appending a slot outside the tree to the first root chain**, linked after
the chain's last slot `t`, keeps the links agreeing: how boot lays its
capabilities in one chain. -/
theorem appendRoot (h : TreeAgrees T cdt) {r : SlotRef} (hr : ¬ cdt.mentions r)
    {t : Option SlotRef} (ht : t = cdt.firstChain.getLast?) :
    TreeAgrees (T.appendRoot t r) (cdt.appendRoot r) := by
  have hrR : r ∉ cdt.rootChains.flatten := not_root_of_not_mentions hr
  have hFl := cdt.rootChains_flatten_eq
  have hND := h.rootsNodup
  rw [hFl] at hND hrR
  have hrD : r ∉ cdt.firstChain := fun hm => hrR (List.mem_append_left _ hm)
  have hC := appendRoot_rootChains_eq cdt r
  have hND' : (cdt.appendRoot r).rootChains.flatten.Nodup := by
    rw [hC, List.flatten_cons, List.append_assoc]
    refine (List.Perm.nodup_iff ?_).mpr (List.nodup_cons.mpr ⟨hrR, hND⟩)
    refine (List.perm_middle (l₁ := cdt.firstChain) (a := r)).trans ?_
    simp
  have hDmem : cdt.firstChain ++ [r] ∈ (cdt.appendRoot r).rootChains := by
    rw [hC]; exact List.mem_cons_self ..
  -- the root chain of a parentless slot, after the append
  have hRC : ∀ x, (cdt.appendRoot r).rootChain x =
      if x = r ∨ x ∈ cdt.firstChain then cdt.firstChain ++ [r] else cdt.rootChain x := by
    intro x
    unfold rootChain
    split
    · next hx =>
      refine SlotList.chainOf_of_mem hND' hDmem ?_
      rcases hx with rfl | hx
      · exact List.mem_append_right _ (List.mem_singleton_self _)
      · exact List.mem_append_left _ hx
    · next hx =>
      have hxr : x ≠ r := fun e => hx (.inl e)
      have hxD : x ∉ cdt.firstChain := fun e => hx (.inr e)
      rcases SlotList.chainOf_cases cdt.rootChains x with ⟨E, hE, hxE, e⟩ | ⟨hxn, e⟩
      · rw [e]
        have hEt : E ∈ cdt.rootChains.tail := by
          unfold firstChain at hxD
          cases hCs : cdt.rootChains with
          | nil => rw [hCs] at hE; cases hE
          | cons D T =>
            rw [hCs] at hE hxD
            rcases List.mem_cons.mp hE with rfl | hE
            · exact absurd hxE hxD
            · exact hE
        exact SlotList.chainOf_of_mem hND' (by rw [hC]; exact List.mem_cons_of_mem _ hEt) hxE
      · rw [e]
        refine SlotList.chainOf_of_not_mem fun hm => ?_
        rw [hC, List.flatten_cons] at hm
        rcases List.mem_append.mp hm with hm | hm
        · rcases List.mem_append.mp hm with hm | hm
          · exact hxD hm
          · exact hxr (List.mem_singleton.mp hm)
        · rw [hFl] at hxn; exact hxn (List.mem_append_right _ hm)
  have hSib : ∀ x, (cdt.appendRoot r).siblingsOf x =
      if cdt.parentOf x = none ∧ (x = r ∨ x ∈ cdt.firstChain) then cdt.firstChain ++ [r]
      else cdt.siblingsOf x := by
    intro x
    unfold siblingsOf
    rw [parentOf_appendRoot]
    cases hP : cdt.parentOf x with
    | some p => simp [childrenOf_appendRoot]
    | none => simp only [true_and]; rw [hRC]
  have hrN : cdt.parentOf r = none := parentOf_of_not_mentions hr
  have hDpl : ∀ x ∈ cdt.firstChain, cdt.parentOf x = none := fun x hx =>
    h.rootsParentless x (by rw [hFl]; exact List.mem_append_left _ hx)
  have hDnd : (cdt.firstChain ++ [r]).Nodup := by
    rw [hC, List.flatten_cons] at hND'; exact hND'.sublist (List.sublist_append_left ..)
  have hDnd0 : cdt.firstChain.Nodup := hDnd.sublist (List.sublist_append_left ..)
  have htD : ∀ x, t = some x → x ∈ cdt.firstChain := fun x e => by
    rw [ht] at e; exact List.mem_of_getLast? e
  refine ⟨h.childrenUnique, hND', fun x hx => ?_, fun x => ?_, fun p => ?_, fun p => ?_,
    fun x => ?_, fun x => ?_⟩
  · rw [parentOf_appendRoot]
    rw [hC, List.flatten_cons] at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact hDpl x hx
      · rw [List.mem_singleton.mp hx]; exact hrN
    · exact h.rootsParentless x (by rw [hFl]; exact List.mem_append_right _ hx)
  · rw [appendRoot_apply, parentOf_appendRoot]; simp only [reduceCtorEq, false_and, ite_false]
    exact h.parent x
  · rw [appendRoot_apply, childrenOf_appendRoot]; simp only [reduceCtorEq, false_and, ite_false]
    exact h.firstChild p
  · rw [appendRoot_apply, childrenOf_appendRoot]; simp only [reduceCtorEq, false_and, ite_false]
    exact h.lastChild p
  · rw [appendRoot_apply, hSib]
    simp only [reduceCtorEq, false_and, ite_false, true_and]
    by_cases hx : cdt.parentOf x = none ∧ (x = r ∨ x ∈ cdt.firstChain)
    · rw [ite_eq_left hx]
      rcases hx.2 with rfl | hxD
      · have : ¬ some x = t := fun e => hrD (htD x e.symm)
        rw [ite_eq_right this, h.none_of_not_mentions hr, SlotList.succIn_append, ite_eq_right hrD]
        simp [SlotList.succIn]
      · rw [SlotList.succIn_append, ite_eq_left hxD]
        by_cases htx : t = some x
        · rw [ite_eq_left htx.symm, (SlotList.succIn_eq_none_iff hDnd0 hxD).mpr (ht ▸ htx)]; rfl
        · rw [ite_eq_right (fun e => htx e.symm), h.next, siblingsOf_of_root hx.1]
          have hRx : cdt.rootChain x = cdt.firstChain := rootChain_of_mem_firstChain h.rootsNodup hxD
          rw [hRx]
          have hne : SlotList.succIn cdt.firstChain x ≠ none := fun e =>
            htx (by rw [ht]; exact ((SlotList.succIn_eq_none_iff hDnd0 hxD).mp e))
          cases hS : SlotList.succIn cdt.firstChain x with
          | none => exact absurd hS hne
          | some y => rfl
    · rw [ite_eq_right hx]
      have htx : ¬ some x = t := fun e => hx ⟨hDpl x (htD x e.symm), .inr (htD x e.symm)⟩
      rw [ite_eq_right htx]; exact h.next x
  · rw [appendRoot_apply, hSib]
    simp only [true_and]
    by_cases hx : cdt.parentOf x = none ∧ (x = r ∨ x ∈ cdt.firstChain)
    · rw [ite_eq_left hx]
      rcases hx.2 with rfl | hxD
      · rw [SlotList.predIn_append, ite_eq_right hrD, SlotList.predAux_of_head _ rfl, ← ht]
        cases t with
        | none => simp only [Option.isSome_none, and_false, ite_false, reduceCtorEq]
                  exact h.none_of_not_mentions hr .prev
        | some y => simp
      · have hxr : x ≠ r := fun e => hrD (e ▸ hxD)
        simp only [hxr, false_and, ite_false, reduceCtorEq]
        rw [SlotList.predIn_append, ite_eq_left hxD, h.prev, siblingsOf_of_root hx.1]
        rw [rootChain_of_mem_firstChain h.rootsNodup hxD]
    · rw [ite_eq_right hx]
      have hxr : x ≠ r := fun e => hx ⟨e ▸ hrN, .inl e⟩
      simp only [hxr, false_and, ite_false, reduceCtorEq]
      exact h.prev x

end TreeAgrees



/-! ### The tree after a splice

`spliceNode n` puts `n`'s children in `n`'s place among its siblings, so each
slot's siblings after it are its siblings before it, with `n` replaced by its
children wherever `n` was. -/

namespace CapDerivationTree

/-- The children of `q` an edge list names, in order. -/
noncomputable def kidsIn (es : List CapDerivationEdge) (q : SlotRef) : List SlotRef :=
  (es.filter (·.isParentOf q)).map (·.child)

theorem childrenOf_eq_kidsIn (cdt : CapDerivationTree) (q : SlotRef) :
    cdt.childrenOf q = kidsIn cdt.edges q := rfl

theorem kidsIn_append (l₁ l₂ : List CapDerivationEdge) (q : SlotRef) :
    kidsIn (l₁ ++ l₂) q = kidsIn l₁ q ++ kidsIn l₂ q := by
  simp [kidsIn, List.filter_append]

theorem kidsIn_cons (e : CapDerivationEdge) (l : List CapDerivationEdge) (q : SlotRef) :
    kidsIn (e :: l) q = if e.parent = q then e.child :: kidsIn l q else kidsIn l q := by
  unfold kidsIn
  by_cases h : e.parent = q
  · simp [CapDerivationEdge.isParentOf, h]
  · simp [CapDerivationEdge.isParentOf, h]

theorem kidsIn_withoutNodeEdges_self (l : List CapDerivationEdge) (n : SlotRef) :
    kidsIn (withoutNodeEdges l n) n = [] := by
  unfold kidsIn withoutNodeEdges
  rw [List.filter_filter, List.filter_eq_nil_iff.mpr]
  · rfl
  · intro e _
    simp [CapDerivationEdge.isParentOf, CapDerivationEdge.isChildOf]
    intro h; exact absurd h

theorem kidsIn_withoutNodeEdges {l : List CapDerivationEdge} {n q : SlotRef} (hq : q ≠ n)
    (hl : ∀ e ∈ l, e.child ≠ n) : kidsIn (withoutNodeEdges l n) q = kidsIn l q := by
  unfold kidsIn withoutNodeEdges
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro e he
  have hc := hl e he
  by_cases hp : e.parent = q
  · have : e.parent ≠ n := fun h => hq (hp ▸ h)
    simp [CapDerivationEdge.isParentOf, CapDerivationEdge.isChildOf, hp, hq, hc]
  · simp [CapDerivationEdge.isParentOf, hp]

theorem kidsIn_reparentEdges (u : SlotRef) (l : List CapDerivationEdge) (q : SlotRef) :
    kidsIn (reparentEdges u l) q = if u = q then l.map (·.child) else [] := by
  unfold kidsIn reparentEdges
  by_cases h : u = q
  · subst h
    simp only [CapDerivationEdge.isParentOf, List.filter_map, Function.comp_def, decide_true,
      ite_true, List.map_map]
    rw [List.filter_eq_self.mpr (fun _ _ => rfl)]
  · rw [ite_eq_right h, List.filter_eq_nil_iff.mpr]
    · rfl
    · intro e he
      simp only [List.mem_map] at he
      obtain ⟨e', -, rfl⟩ := he
      simp [CapDerivationEdge.isParentOf, h]

theorem mem_kidsIn {l : List CapDerivationEdge} {q x : SlotRef} :
    x ∈ kidsIn l q ↔ ∃ e ∈ l, e.parent = q ∧ e.child = x := by
  simp only [kidsIn, List.mem_map, List.mem_filter, CapDerivationEdge.isParentOf,
    decide_eq_true_eq, and_assoc]

/-- The tree's first parent edge of `n`, when it has one: the edges split
around it, none before it naming `n` as child. -/
theorem find_parent_split {cdt : CapDerivationTree} {n : SlotRef} {up : CapDerivationEdge}
    (hF : cdt.edges.find? (·.isChildOf n) = some up) :
    up.child = n ∧ ∃ pre post, cdt.edges = pre ++ up :: post ∧ ∀ e ∈ pre, e.child ≠ n := by
  obtain ⟨hu, pre, post, he, hpre⟩ := List.find?_eq_some_iff_append.mp hF
  refine ⟨by simpa [CapDerivationEdge.isChildOf] using hu, pre, post, he, fun e he' => ?_⟩
  have := hpre e he'
  simpa [CapDerivationEdge.isChildOf] using this

/-- Under unique children, nothing after a slot's parent edge names it as child. -/
theorem post_child_ne {cdt : CapDerivationTree} (hU : cdt.childrenUnique) {n : SlotRef}
    {pre post : List CapDerivationEdge} {up : CapDerivationEdge} (he : cdt.edges = pre ++ up :: post)
    (hu : up.child = n) : ∀ e ∈ post, e.child ≠ n := by
  intro e he' hc
  unfold childrenUnique at hU
  rw [he, List.map_append, List.map_cons, List.nodup_append] at hU
  have := (List.nodup_cons.mp hU.2.1).1
  exact this (List.mem_map.mpr ⟨e, he', hc.trans hu.symm⟩)

theorem parentOf_eq_of_find {cdt : CapDerivationTree} {n : SlotRef} {up : CapDerivationEdge}
    (hF : cdt.edges.find? (·.isChildOf n) = some up) : cdt.parentOf n = some up.parent := by
  unfold parentOf; rw [hF]; rfl

theorem not_mem_childrenOf_self {cdt : CapDerivationTree} (hU : cdt.childrenUnique) {n : SlotRef}
    (hs : cdt.parentOf n ≠ some n) : n ∉ cdt.childrenOf n := fun h =>
  hs ((mem_childrenOf_iff_parentOf hU n n).mp h)

/-- **The children after a splice**: none for `n`; for every other slot, its
children with `n` replaced in place by `n`'s children. -/
theorem childrenOf_spliceNode {cdt : CapDerivationTree} (hU : cdt.childrenUnique) {n : SlotRef}
    (hs : cdt.parentOf n ≠ some n) (q : SlotRef) :
    (cdt.spliceNode n).childrenOf q =
      if q = n then [] else replaceSlot n (cdt.childrenOf n) (cdt.childrenOf q) := by
  rw [childrenOf_eq_kidsIn, spliceNode_edges_eq]
  unfold spliceEdges
  cases hF : cdt.edges.find? (·.isChildOf n) with
  | none =>
    have hno : ∀ e ∈ cdt.edges, e.child ≠ n := fun e he hc => by
      have := List.find?_eq_none.mp hF e he
      simp [CapDerivationEdge.isChildOf, hc] at this
    rw [spliceEdgesFrom_of_no_parent _ _ _ hno]
    split
    · next hq => subst hq; exact kidsIn_withoutNodeEdges_self _ _
    · next hq =>
      rw [kidsIn_withoutNodeEdges hq hno, replaceSlot_of_not_mem]
      · rfl
      · intro hm
        obtain ⟨e, he, -, hc⟩ := mem_kidsIn.mp hm
        exact hno e he hc
  | some up =>
    obtain ⟨hu, pre, post, he, hpre⟩ := find_parent_split hF
    have hpost := post_child_ne hU he hu
    have hP := parentOf_eq_of_find hF
    have hun : up.parent ≠ n := fun e => hs (by rw [hP, e])
    have hpreN : n ∉ kidsIn pre q := fun hm => by
      obtain ⟨e, he', -, hc⟩ := mem_kidsIn.mp hm; exact hpre e he' hc
    have hpn : n ∉ kidsIn post q := fun hm => by
      obtain ⟨e, he', -, hc⟩ := mem_kidsIn.mp hm; exact hpost e he' hc
    rw [he, spliceEdgesFrom_split _ _ pre up post hpre hu, kidsIn_append, kidsIn_append,
      kidsIn_reparentEdges, ← he]
    by_cases hq : q = n
    · rw [hq, ite_eq_left rfl, kidsIn_withoutNodeEdges_self, kidsIn_withoutNodeEdges_self, ite_eq_right hun]; rfl
    · rw [ite_eq_right hq, kidsIn_withoutNodeEdges hq hpre, kidsIn_withoutNodeEdges hq hpost,
        childrenOf_eq_kidsIn cdt q, he, kidsIn_append, kidsIn_cons, replaceSlot_append,
        replaceSlot_of_not_mem hpreN, ← he]
      by_cases hq' : up.parent = q
      · rw [ite_eq_left hq', ite_eq_left hq', hu, replaceSlot_cons_self, replaceSlot_of_not_mem hpn]
        simp [childrenOf, kidsIn, List.append_assoc]
      · rw [ite_eq_right hq', ite_eq_right hq', replaceSlot_of_not_mem hpn]; simp


/-- A run of edges none of which names `n` as child, with `n`'s child edges
taken out, then put back, is the run up to order. -/
private theorem withoutNode_perm {l : List CapDerivationEdge} {n : SlotRef}
    (hl : ∀ e ∈ l, e.child ≠ n) :
    ((withoutNodeEdges l n).map (·.child) ++ (l.filter (·.isParentOf n)).map (·.child)).Perm
      (l.map (·.child)) := by
  have e : withoutNodeEdges l n = l.filter (fun e => !e.isParentOf n) := by
    unfold withoutNodeEdges
    apply List.filter_congr
    intro x hx
    have : x.isChildOf n = false := by simp [CapDerivationEdge.isChildOf, hl x hx]
    simp [this]
  rw [e, ← List.map_append]
  exact (List.perm_append_comm.trans (List.filter_append_perm _ l)).map _

theorem reparentEdges_map_child (u : SlotRef) (l : List CapDerivationEdge) :
    (reparentEdges u l).map (·.child) = l.map (·.child) := by
  simp [reparentEdges, Function.comp_def]

/-- **The splice keeps children unique.** -/
theorem childrenUnique_spliceNode {cdt : CapDerivationTree} (hU : cdt.childrenUnique)
    {n : SlotRef} (hs : cdt.parentOf n ≠ some n) : (cdt.spliceNode n).childrenUnique := by
  unfold childrenUnique; rw [spliceNode_edges_eq]
  unfold spliceEdges
  cases hF : cdt.edges.find? (·.isChildOf n) with
  | none =>
    have hno : ∀ e ∈ cdt.edges, e.child ≠ n := fun e he hc => by
      have := List.find?_eq_none.mp hF e he
      simp [CapDerivationEdge.isChildOf, hc] at this
    rw [spliceEdgesFrom_of_no_parent _ _ _ hno]
    exact hU.sublist (List.filter_sublist.map _)
  | some up =>
    obtain ⟨hu, pre, post, he, hpre⟩ := find_parent_split hF
    have hpost := post_child_ne hU he hu
    have hun : up.parent ≠ n := fun e => hs (by rw [parentOf_eq_of_find hF, e])
    have hK : cdt.edges.filter (·.isParentOf n) =
        pre.filter (·.isParentOf n) ++ post.filter (·.isParentOf n) := by
      rw [he, List.filter_append, List.filter_cons]
      have : up.isParentOf n = false := by simp [CapDerivationEdge.isParentOf, hun]
      simp [this]
    rw [he, spliceEdgesFrom_split _ _ pre up post hpre hu, ← he, hK]
    unfold childrenUnique at hU
    rw [he, List.map_append, List.map_cons, hu] at hU
    have hU2 := (List.perm_middle.nodup_iff.mp hU)
    have hU3 := (List.nodup_cons.mp hU2).2
    refine (List.Perm.nodup_iff ?_).mpr hU3
    simp only [List.map_append, reparentEdges_map_child]
    have h1 := withoutNode_perm hpre
    have h2 := withoutNode_perm hpost
    have : ((withoutNodeEdges pre n).map (·.child) ++ ((pre.filter (·.isParentOf n)).map (·.child) ++
        (post.filter (·.isParentOf n)).map (·.child)) ++ (withoutNodeEdges post n).map (·.child)) =
        ((withoutNodeEdges pre n).map (·.child) ++ (pre.filter (·.isParentOf n)).map (·.child)) ++
        ((post.filter (·.isParentOf n)).map (·.child) ++ (withoutNodeEdges post n).map (·.child)) := by
      simp [List.append_assoc]
    rw [this]
    exact h1.append (List.perm_append_comm.trans h2)

/-- **The parent after a splice**: none for `n`; `n`'s parent for its children;
every other slot's own. -/
theorem parentOf_spliceNode {cdt : CapDerivationTree} (hU : cdt.childrenUnique) {n : SlotRef}
    (hs : cdt.parentOf n ≠ some n) (r : SlotRef) :
    (cdt.spliceNode n).parentOf r =
      if r = n then none else if r ∈ cdt.childrenOf n then cdt.parentOf n else cdt.parentOf r := by
  have hU' := childrenUnique_spliceNode hU hs
  have hnK := not_mem_childrenOf_self hU hs
  apply Option.ext
  intro p
  rw [← mem_childrenOf_iff_parentOf hU', childrenOf_spliceNode hU hs]
  by_cases hpn : p = n
  · rw [hpn, ite_eq_left rfl]
    simp only [List.not_mem_nil, false_iff]
    intro e
    split at e
    · cases e
    · split at e
      · exact hs e
      · next hr => exact hr ((mem_childrenOf_iff_parentOf hU _ _).mpr e)
  · rw [ite_eq_right hpn, mem_replaceSlot]
    by_cases hrn : r = n
    · subst hrn
      simp only [ite_true, ne_eq, not_true_eq_false, and_false, false_or, reduceCtorEq, iff_false,
        not_and]
      intro _ h; exact hnK h
    · rw [ite_eq_right hrn]
      by_cases hrK : r ∈ cdt.childrenOf n
      · rw [ite_eq_left hrK, mem_childrenOf_iff_parentOf hU, mem_childrenOf_iff_parentOf hU,
          (mem_childrenOf_iff_parentOf hU _ _).mp hrK]
        constructor
        · rintro (⟨h, -⟩ | ⟨h, -⟩)
          · exact absurd (Option.some.inj h) (Ne.symm hpn)
          · exact h
        · intro h; exact .inr ⟨h, hrK⟩
      · rw [ite_eq_right hrK, mem_childrenOf_iff_parentOf hU]
        constructor
        · rintro (⟨h, -⟩ | ⟨-, h⟩)
          · exact h
          · exact absurd h hrK
        · intro h; exact .inl ⟨h, hrn⟩

/-- Whether `n` has a parent edge is whether it has a parent. -/
theorem hasParentEdge_eq_true_iff (cdt : CapDerivationTree) (n : SlotRef) :
    hasParentEdge cdt.edges n = true ↔ cdt.parentOf n ≠ none := by
  rw [ne_eq, parentOf_eq_none_iff, ← hasParentEdge_eq_false_iff]
  cases hasParentEdge cdt.edges n <;> simp

/-- **The root chains after a splice**: unchanged when `n` has a parent; the
chains `spliceRootChains` lays when it has none. -/
theorem spliceNode_rootChains_of_parent {cdt : CapDerivationTree} (hR : cdt.rootsParentless)
    {n : SlotRef} (hp : cdt.parentOf n ≠ none) :
    (cdt.spliceNode n).rootChains = cdt.rootChains := by
  rw [spliceNode_rootChains, ite_eq_left ((hasParentEdge_eq_true_iff cdt n).mpr hp)]
  conv => rhs; rw [← List.map_id cdt.rootChains]
  apply List.map_congr_left
  intro c hc
  exact replaceSlot_of_not_mem fun hn => hp (hR n (List.mem_flatten.mpr ⟨c, hc, hn⟩))

theorem spliceNode_rootChains_of_root {cdt : CapDerivationTree} {n : SlotRef}
    (hp : cdt.parentOf n = none) :
    (cdt.spliceNode n).rootChains = spliceRootChains cdt.rootChains n (cdt.childrenOf n) := by
  rw [spliceNode_rootChains, ite_eq_right]
  rw [hasParentEdge_eq_true_iff]; exact fun h => h hp

theorem flatten_map_replaceSlot (n : SlotRef) (m : List SlotRef) :
    ∀ cs : List (List SlotRef), (cs.map (replaceSlot n m)).flatten = replaceSlot n m cs.flatten
  | [] => rfl
  | c :: cs => by
    rw [List.map_cons, List.flatten_cons, List.flatten_cons, replaceSlot_append,
      flatten_map_replaceSlot n m cs]

/-- Replacing a member of a duplicate-free list by a duplicate-free run that
shares nothing with it keeps it duplicate-free, and splits it around the run. -/
theorem replaceSlot_split {l : List SlotRef} {n : SlotRef} (hnd : l.Nodup) (hn : n ∈ l) :
    ∃ a b, l = a ++ n :: b ∧ n ∉ a ∧ n ∉ b ∧ ∀ m, replaceSlot n m l = a ++ m ++ b := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hn
  have hnd' := List.perm_middle.nodup_iff.mp hnd
  have hna : n ∉ a := fun h => (List.nodup_cons.mp hnd').1 (List.mem_append_left _ h)
  have hnb : n ∉ b := fun h => (List.nodup_cons.mp hnd').1 (List.mem_append_right _ h)
  refine ⟨a, b, rfl, hna, hnb, fun m => ?_⟩
  rw [replaceSlot_append, replaceSlot_cons_self, replaceSlot_of_not_mem hna,
    replaceSlot_of_not_mem hnb, List.append_assoc]

theorem replaceSlot_nodup {l m : List SlotRef} {n : SlotRef} (hnd : l.Nodup) (hm : m.Nodup)
    (hdis : ∀ x ∈ m, x ∉ l) : (replaceSlot n m l).Nodup := by
  by_cases hn : n ∈ l
  · obtain ⟨a, b, rfl, -, -, e⟩ := replaceSlot_split hnd hn
    rw [e]
    have hab := (List.nodup_cons.mp (List.perm_middle.nodup_iff.mp hnd)).2
    have hp : (a ++ m ++ b).Perm (m ++ (a ++ b)) := by
      have := (List.perm_append_comm (l₁ := a) (l₂ := m)).append_right b
      simpa [List.append_assoc] using this
    refine hp.nodup_iff.mpr (List.nodup_append.mpr ⟨hm, hab, fun x hx y hy e => ?_⟩)
    subst e
    exact hdis x hx (by
      rcases List.mem_append.mp hy with hy | hy
      · exact List.mem_append_left _ hy
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hy))
  · rw [replaceSlot_of_not_mem hn]; exact hnd


/-- `n`'s siblings with `n` replaced, in place, by its children: the siblings of
each of them after the splice. -/
noncomputable def spliceSiblings (cdt : CapDerivationTree) (n : SlotRef) : List SlotRef :=
  replaceSlot n (cdt.childrenOf n) (cdt.siblingsOf n)

/-- A child of `n` is in no root chain. -/
theorem child_not_root {cdt : CapDerivationTree} (hU : cdt.childrenUnique) (hR : cdt.rootsParentless)
    {n x : SlotRef} (hx : x ∈ cdt.childrenOf n) : x ∉ cdt.rootChains.flatten := fun hm => by
  have := hR x hm
  rw [(mem_childrenOf_iff_parentOf hU n x).mp hx] at this; cases this

theorem rootsNodup_spliceNode {cdt : CapDerivationTree} (hU : cdt.childrenUnique)
    (hnd : cdt.rootChains.flatten.Nodup) (hR : cdt.rootsParentless) (n : SlotRef) :
    (cdt.spliceNode n).rootChains.flatten.Nodup := by
  have hKd : ∀ x ∈ cdt.childrenOf n, x ∉ cdt.rootChains.flatten := fun x hx =>
    child_not_root hU hR hx
  by_cases hp : cdt.parentOf n = none
  · rw [spliceNode_rootChains_of_root hp]
    unfold spliceRootChains
    split
    · rw [flatten_map_replaceSlot]
      exact replaceSlot_nodup hnd (childrenOf_nodup hU n) hKd
    · split
      · exact hnd
      · rw [List.flatten_append, List.flatten_singleton]
        exact List.nodup_append.mpr ⟨hnd, childrenOf_nodup hU n,
          fun a ha b hb e => hKd b hb (e ▸ ha)⟩
  · rw [spliceNode_rootChains_of_parent hR hp]; exact hnd

theorem rootsParentless_spliceNode {cdt : CapDerivationTree} (hU : cdt.childrenUnique)
    (hR : cdt.rootsParentless) {n : SlotRef} (hs : cdt.parentOf n ≠ some n) :
    (cdt.spliceNode n).rootsParentless := by
  intro x hx
  rw [parentOf_spliceNode hU hs]
  split
  · rfl
  · next hxn =>
    by_cases hp : cdt.parentOf n = none
    · rw [spliceNode_rootChains_of_root hp] at hx
      rcases mem_flatten_spliceRootChains hx with ⟨hx, -⟩ | hx
      · rw [ite_eq_right (child_not_root hU hR · hx)]; exact hR x hx
      · rw [ite_eq_left hx]; exact hp
    · rw [spliceNode_rootChains_of_parent hR hp] at hx
      rw [ite_eq_right (child_not_root hU hR · hx)]; exact hR x hx

/-- After the splice `n` is no one's sibling. -/
theorem siblingsOf_spliceNode_self {cdt : CapDerivationTree} (hU : cdt.childrenUnique)
    (hR : cdt.rootsParentless) {n : SlotRef} (hs : cdt.parentOf n ≠ some n) :
    (cdt.spliceNode n).siblingsOf n = [n] := by
  rw [siblingsOf_of_root (by rw [parentOf_spliceNode hU hs, ite_eq_left rfl])]
  unfold rootChain
  refine SlotList.chainOf_of_not_mem fun hm => ?_
  by_cases hp : cdt.parentOf n = none
  · rw [spliceNode_rootChains_of_root hp] at hm
    rcases mem_flatten_spliceRootChains hm with ⟨-, h⟩ | h
    · exact h rfl
    · exact not_mem_childrenOf_self hU hs h
  · rw [spliceNode_rootChains_of_parent hR hp] at hm
    exact hp (hR n hm)

/-- **The siblings after a splice**: `n`'s siblings, with `n` replaced in place
by its children, for each of them; every other slot's own. -/
theorem siblingsOf_spliceNode {cdt : CapDerivationTree} (hU : cdt.childrenUnique)
    (hnd : cdt.rootChains.flatten.Nodup) (hR : cdt.rootsParentless) {n : SlotRef}
    (hs : cdt.parentOf n ≠ some n) {r : SlotRef} (hr : r ≠ n) :
    (cdt.spliceNode n).siblingsOf r =
      if r ∈ cdt.spliceSiblings n then cdt.spliceSiblings n else cdt.siblingsOf r := by
  have hU' := childrenUnique_spliceNode hU hs
  have hnd' := rootsNodup_spliceNode hU hnd hR n
  have hP' : (cdt.spliceNode n).parentOf r =
      if r ∈ cdt.childrenOf n then cdt.parentOf n else cdt.parentOf r := by
    rw [parentOf_spliceNode hU hs, ite_eq_right hr]
  have hChq : ∀ q, q ≠ n → cdt.parentOf n ≠ some q →
      (cdt.spliceNode n).childrenOf q = cdt.childrenOf q := fun q hq hnq => by
    rw [childrenOf_spliceNode hU hs, ite_eq_right hq, replaceSlot_of_not_mem]
    exact fun hm => hnq ((mem_childrenOf_iff_parentOf hU q n).mp hm)
  have hnS : n ∈ cdt.siblingsOf n := mem_siblingsOf_self hU n
  have hKS : ∀ x ∈ cdt.childrenOf n, x ∈ cdt.spliceSiblings n := fun x hx =>
    mem_replaceSlot.mpr (.inr ⟨hnS, hx⟩)
  -- the parent case of `r` outside the spliced run
  have hOut : r ∉ cdt.spliceSiblings n → ∀ q, cdt.parentOf r = some q →
      (cdt.spliceNode n).siblingsOf r = cdt.siblingsOf r := by
    intro hrS q hq
    have hrK : r ∉ cdt.childrenOf n := fun h => hrS (hKS r h)
    have hqn : q ≠ n := fun e => hrK ((mem_childrenOf_iff_parentOf hU n r).mpr (e ▸ hq))
    have hnq : cdt.parentOf n ≠ some q := fun e => by
      apply hrS
      refine mem_replaceSlot.mpr (.inl ⟨?_, hr⟩)
      rw [siblingsOf_of_parent e]; exact (mem_childrenOf_iff_parentOf hU q r).mpr hq
    rw [siblingsOf_of_parent (by rw [hP', ite_eq_right hrK]; exact hq), siblingsOf_of_parent hq,
      hChq q hqn hnq]
  cases hp : cdt.parentOf n with
  | some u =>
    have hun : u ≠ n := fun e => hs (e ▸ hp)
    have hS' : cdt.spliceSiblings n = (cdt.spliceNode n).childrenOf u := by
      unfold spliceSiblings
      rw [siblingsOf_of_parent hp, childrenOf_spliceNode hU hs, ite_eq_right hun]
    by_cases hrS : r ∈ cdt.spliceSiblings n
    · rw [ite_eq_left hrS, hS']
      rw [hS'] at hrS
      exact siblingsOf_of_parent ((mem_childrenOf_iff_parentOf hU' u r).mp hrS)
    · rw [ite_eq_right hrS]
      cases hq : cdt.parentOf r with
      | some q => exact hOut hrS q hq
      | none =>
        have hrK : r ∉ cdt.childrenOf n := fun h => hrS (hKS r h)
        rw [siblingsOf_of_root (by rw [hP', ite_eq_right hrK]; exact hq), siblingsOf_of_root hq]
        unfold rootChain
        rw [spliceNode_rootChains_of_parent hR (by rw [hp]; exact Option.some_ne_none u)]
  | none =>
    have hC := spliceNode_rootChains_of_root (cdt := cdt) hp
    have hSn : cdt.siblingsOf n = cdt.rootChain n := siblingsOf_of_root hp
    -- the spliced run is a chain after the splice
    have hMem : r ∈ cdt.spliceSiblings n → cdt.spliceSiblings n ∈ (cdt.spliceNode n).rootChains := by
      intro hrS
      rw [hC]; unfold spliceRootChains
      split
      · next hnC =>
        rcases SlotList.chainOf_cases cdt.rootChains n with ⟨D, hD, -, e⟩ | ⟨h, -⟩
        · refine List.mem_map.mpr ⟨D, hD, ?_⟩
          unfold spliceSiblings; rw [hSn]; unfold rootChain; rw [e]
        · exact absurd hnC h
      · next hnC =>
        have hS : cdt.spliceSiblings n = cdt.childrenOf n := by
          unfold spliceSiblings; rw [hSn]; unfold rootChain
          rw [SlotList.chainOf_of_not_mem hnC]; simp [replaceSlot]
        split
        · next hK => rw [hS, hK] at hrS; cases hrS
        · rw [hS]; exact List.mem_append_right _ (List.mem_singleton_self _)
    by_cases hrS : r ∈ cdt.spliceSiblings n
    · rw [ite_eq_left hrS]
      have hpr : (cdt.spliceNode n).parentOf r = none := by
        rw [hP']
        split
        · exact hp
        · next hrK =>
          rcases mem_replaceSlot.mp hrS with ⟨hrS', -⟩ | ⟨-, hrK'⟩
          · rw [hSn] at hrS'
            rcases SlotList.mem_chainOf hrS' with hm | e
            · exact hR r hm
            · exact absurd e hr
          · exact absurd hrK' hrK
      rw [siblingsOf_of_root hpr]
      exact SlotList.chainOf_of_mem hnd' (hMem hrS) hrS
    · rw [ite_eq_right hrS]
      cases hq : cdt.parentOf r with
      | some q => exact hOut hrS q hq
      | none =>
        have hrK : r ∉ cdt.childrenOf n := fun h => hrS (hKS r h)
        rw [siblingsOf_of_root (by rw [hP', ite_eq_right hrK]; exact hq), siblingsOf_of_root hq]
        unfold rootChain
        rcases SlotList.chainOf_cases cdt.rootChains r with ⟨E, hE, hrE, e⟩ | ⟨hrn, e⟩
        · rw [e]
          refine SlotList.chainOf_of_mem hnd' ?_ hrE
          rw [hC]; unfold spliceRootChains
          split
          · refine List.mem_map.mpr ⟨E, hE, replaceSlot_of_not_mem fun hnE => hrS ?_⟩
            refine mem_replaceSlot.mpr (.inl ⟨?_, hr⟩)
            rw [hSn]; unfold rootChain; rw [SlotList.chainOf_of_mem hnd hE hnE]; exact hrE
          · split
            · exact hE
            · exact List.mem_append_left _ hE
        · rw [e]
          refine SlotList.chainOf_of_not_mem fun hm => ?_
          rw [hC] at hm
          rcases mem_flatten_spliceRootChains hm with ⟨hm, -⟩ | hm
          · exact hrn hm
          · exact hrK hm


end CapDerivationTree

namespace TreeView

/-- **The links after splicing `n` out**, slot by slot, given `n`'s children
`K`: `n` holds none; each of `K` has `n`'s parent; `K` sits between `n`'s
previous and next siblings (`n`'s parent's first child, when `n` was it); every
other link is as it was. -/
noncomputable def spliceView (T : TreeView) (n : SlotRef) (K : List SlotRef) : TreeView := fun r f =>
  if r = n then none
  else match f with
    | .parent => if r ∈ K then T n .parent else T r .parent
    | .firstChild =>
      if T n .prev = none ∧ T n .parent = some r then K.head?.or (T n .next) else T r .firstChild
    | .lastChild =>
      if T n .next = none ∧ T n .parent = some r then K.getLast?.or (T n .prev) else T r .lastChild
    | .next =>
      if K.getLast? = some r then T n .next
      else if T n .prev = some r then K.head?.or (T n .next) else T r .next
    | .prev =>
      if K.head? = some r then T n .prev
      else if T n .next = some r then K.getLast?.or (T n .prev) else T r .prev

end TreeView

namespace TreeAgrees

open CapDerivationTree TreeView

variable {T : TreeView} {cdt : CapDerivationTree}

/-- `n`'s children are not its siblings. -/
theorem children_not_siblings (h : TreeAgrees T cdt) {n : SlotRef}
    (hs : cdt.parentOf n ≠ some n) {x : SlotRef} (hx : x ∈ cdt.childrenOf n) :
    x ∉ cdt.siblingsOf n := fun hS => by
  have e1 := h.siblingsOf_of_mem_children hx
  have e2 := h.siblingsOf_eq_of_mem hS
  rw [e1] at e2
  exact not_mem_childrenOf_self h.childrenUnique hs (e2 ▸ h.mem_siblingsOf_self n)

/-- **Splicing a node out** keeps the links agreeing: its children take its
place among its siblings, in their order, and its parent's first child is the
first of them when it was the first. -/
theorem spliceNode (h : TreeAgrees T cdt) (n : SlotRef)
    (hs : cdt.parentOf n ≠ some n) :
    TreeAgrees (T.spliceView n (cdt.childrenOf n)) (cdt.spliceNode n) := by
  have hU := h.childrenUnique
  have hnd := h.rootsNodup
  have hR := h.rootsParentless
  have hSnd := h.siblingsOf_nodup n
  obtain ⟨a, b, hSab, hna, hnb, hrep⟩ :=
    replaceSlot_split hSnd (h.mem_siblingsOf_self n)
  have hS' : cdt.spliceSiblings n = a ++ cdt.childrenOf n ++ b := hrep _
  have hpr : T n .prev = a.getLast? := by rw [h.prev, hSab, SlotList.predIn_mid hna]
  have hnx : T n .next = b.head? := by rw [h.next, hSab, SlotList.succIn_mid hna]
  have hab : ∀ x ∈ a, x ∉ b := fun x hxa hxb => by
    rw [hSab] at hSnd
    exact (List.nodup_append.mp hSnd).2.2 x hxa x (List.mem_cons_of_mem _ hxb) rfl
  have hKS : ∀ x ∈ cdt.childrenOf n, x ∉ a ∧ x ∉ b := fun x hx => by
    have := h.children_not_siblings hs hx
    rw [hSab] at this
    exact ⟨fun h' => this (List.mem_append_left _ h'),
      fun h' => this (List.mem_append_right _ (List.mem_cons_of_mem _ h'))⟩
  have hKnd := childrenOf_nodup hU n
  have hand : a.Nodup := by
    rw [hSab] at hSnd; exact hSnd.sublist (List.sublist_append_left ..)
  have hsibA : ∀ x ∈ a, cdt.siblingsOf x = a ++ n :: b := fun x hx => by
    rw [← hSab]; exact h.siblingsOf_eq_of_mem (by rw [hSab]; exact List.mem_append_left _ hx)
  have hsibB : ∀ x ∈ b, cdt.siblingsOf x = a ++ n :: b := fun x hx => by
    rw [← hSab]
    exact h.siblingsOf_eq_of_mem (by rw [hSab]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have hsibK : ∀ x ∈ cdt.childrenOf n, cdt.siblingsOf x = cdt.childrenOf n := fun x hx =>
    h.siblingsOf_of_mem_children hx
  have hprA : ∀ x, a.getLast? = some x → x ∈ a := fun x e => List.mem_of_getLast? e
  have hdK : ∀ x, (cdt.childrenOf n).head? = some x → x ∈ cdt.childrenOf n :=
    fun x e => List.mem_of_mem_head? e
  have hrep' : ∀ m, replaceSlot n m (a ++ n :: b) = a ++ m ++ b := fun m => by
    rw [← hSab]; exact hrep m
  have hnxB : ∀ x, b.head? = some x → x ∈ b := fun x e => List.mem_of_mem_head? e
  refine ⟨childrenUnique_spliceNode hU hs, rootsNodup_spliceNode hU hnd hR n,
    rootsParentless_spliceNode hU hR hs, fun r => ?_, fun p => ?_, fun p => ?_, fun r => ?_,
    fun r => ?_⟩
  · -- parent
    show (if r = n then none else if r ∈ cdt.childrenOf n then T n .parent else T r .parent) = _
    rw [parentOf_spliceNode hU hs, h.parent, h.parent]
  · -- first child
    show (if p = n then none else if T n .prev = none ∧ T n .parent = some p then
      (cdt.childrenOf n).head?.or (T n .next) else T p .firstChild) = _
    rw [childrenOf_spliceNode hU hs]
    by_cases hpn : p = n
    · rw [ite_eq_left hpn, ite_eq_left hpn]; rfl
    · rw [ite_eq_right hpn, ite_eq_right hpn, h.parent, hpr, hnx, h.firstChild]
      by_cases hup : cdt.parentOf n = some p
      · have hSp : cdt.childrenOf p = a ++ n :: b := by rw [← siblingsOf_of_parent hup, hSab]
        rw [hSp, hrep']
        by_cases ha : a = []
        · subst ha; simp [List.head?_append, hup]
        · have : a.getLast? ≠ none := fun e => ha (List.getLast?_eq_none_iff.mp e)
          simp only [this, false_and, ite_false, List.head?_append, List.append_assoc]
          cases a with
          | nil => exact absurd rfl ha
          | cons x a => rfl
      · simp only [hup, and_false, ite_false]
        rw [replaceSlot_of_not_mem fun hm => hup ((mem_childrenOf_iff_parentOf hU p n).mp hm)]
  · -- last child
    show (if p = n then none else if T n .next = none ∧ T n .parent = some p then
      (cdt.childrenOf n).getLast?.or (T n .prev) else T p .lastChild) = _
    rw [childrenOf_spliceNode hU hs]
    by_cases hpn : p = n
    · rw [ite_eq_left hpn, ite_eq_left hpn]; rfl
    · rw [ite_eq_right hpn, ite_eq_right hpn, h.parent, hpr, hnx, h.lastChild]
      by_cases hup : cdt.parentOf n = some p
      · have hSp : cdt.childrenOf p = a ++ n :: b := by rw [← siblingsOf_of_parent hup, hSab]
        rw [hSp, hrep']
        cases b with
        | nil => simp [List.getLast?_append, hup]
        | cons x b =>
          simp only [List.head?_cons, reduceCtorEq, false_and, ite_false, List.getLast?_append,
            List.getLast?_cons]
          rfl
      · simp only [hup, and_false, ite_false]
        rw [replaceSlot_of_not_mem fun hm => hup ((mem_childrenOf_iff_parentOf hU p n).mp hm)]
  · -- next
    show (if r = n then none else if (cdt.childrenOf n).getLast? = some r then T n .next
      else if T n .prev = some r then (cdt.childrenOf n).head?.or (T n .next) else T r .next) = _
    by_cases hrn : r = n
    · rw [ite_eq_left hrn, hrn, siblingsOf_spliceNode_self hU hR hs]; simp [SlotList.succIn]
    · rw [ite_eq_right hrn, siblingsOf_spliceNode hU hnd hR hs hrn, hS', hpr, hnx]
      by_cases hrS : r ∈ a ++ cdt.childrenOf n ++ b
      · rw [ite_eq_left hrS, List.append_assoc, SlotList.succIn_append]
        rcases List.mem_append.mp hrS with hr' | hrb
        · rcases List.mem_append.mp hr' with hra | hrK
          · have hrK : r ∉ cdt.childrenOf n := fun hk => (hKS r hk).1 hra
            rw [ite_eq_right (fun e => hrK (List.mem_of_getLast? e)), ite_eq_left hra]
            by_cases hl : a.getLast? = some r
            · rw [ite_eq_left hl, (SlotList.succIn_eq_none_iff hand hra).mpr hl, List.head?_append]; rfl
            · rw [ite_eq_right hl, h.next, hsibA r hra, SlotList.succIn_append, ite_eq_left hra]
              cases hsa : SlotList.succIn a r with
              | none => exact absurd ((SlotList.succIn_eq_none_iff hand hra).mp hsa) hl
              | some y => rfl
          · have hra := (hKS r hrK).1
            rw [ite_eq_right hra, SlotList.succIn_append, ite_eq_left hrK]
            by_cases hl : (cdt.childrenOf n).getLast? = some r
            · rw [ite_eq_left hl, (SlotList.succIn_eq_none_iff hKnd hrK).mpr hl]; rfl
            · rw [ite_eq_right hl, ite_eq_right (fun e => hra (hprA r e)), h.next, hsibK r hrK]
              cases hsa : SlotList.succIn (cdt.childrenOf n) r with
              | none => exact absurd ((SlotList.succIn_eq_none_iff hKnd hrK).mp hsa) hl
              | some y => rfl
        · have hra : r ∉ a := fun e => hab r e hrb
          have hrK : r ∉ cdt.childrenOf n := fun hk => (hKS r hk).2 hrb
          rw [ite_eq_right hra, SlotList.succIn_append, ite_eq_right hrK,
            ite_eq_right (fun e => hrK (List.mem_of_getLast? e)), ite_eq_right (fun e => hra (hprA r e)),
            h.next, hsibB r hrb, SlotList.succIn_append, ite_eq_right hra, SlotList.succIn_cons,
            ite_eq_right (Ne.symm hrn)]
      · rw [ite_eq_right hrS]
        have hrK : r ∉ cdt.childrenOf n := fun hk =>
          hrS (List.mem_append_left _ (List.mem_append_right _ hk))
        rw [ite_eq_right (fun e => hrK (List.mem_of_getLast? e)),
          ite_eq_right (fun e => hrS (List.mem_append_left _ (List.mem_append_left _ (hprA r e)))),
          h.next]
  · -- prev
    show (if r = n then none else if (cdt.childrenOf n).head? = some r then T n .prev
      else if T n .next = some r then (cdt.childrenOf n).getLast?.or (T n .prev) else T r .prev) = _
    by_cases hrn : r = n
    · rw [ite_eq_left hrn, hrn, siblingsOf_spliceNode_self hU hR hs]; simp [SlotList.predIn, SlotList.predAux]
    · rw [ite_eq_right hrn, siblingsOf_spliceNode hU hnd hR hs hrn, hS', hpr, hnx]
      by_cases hrS : r ∈ a ++ cdt.childrenOf n ++ b
      · rw [ite_eq_left hrS, List.append_assoc, SlotList.predIn_append]
        rcases List.mem_append.mp hrS with hr' | hrb
        · rcases List.mem_append.mp hr' with hra | hrK
          · have hrK : r ∉ cdt.childrenOf n := fun hk => (hKS r hk).1 hra
            rw [ite_eq_left hra, ite_eq_right (fun e => hrK (hdK r e)),
              ite_eq_right (fun e => hab r hra (hnxB r e)), h.prev, hsibA r hra,
              SlotList.predIn_append, ite_eq_left hra]
          · have hra := (hKS r hrK).1
            have hrb := (hKS r hrK).2
            rw [ite_eq_right hra, SlotList.predAux_append, ite_eq_left hrK]
            by_cases hl : (cdt.childrenOf n).head? = some r
            · rw [ite_eq_left hl, SlotList.predAux_of_head _ hl]
            · rw [ite_eq_right hl, ite_eq_right (fun e => hrb (hnxB r e)), SlotList.predAux_of_head_ne _ hl,
                h.prev, hsibK r hrK]
        · have hra : r ∉ a := fun e => hab r e hrb
          have hrK : r ∉ cdt.childrenOf n := fun hk => (hKS r hk).2 hrb
          rw [ite_eq_right hra, SlotList.predAux_append, ite_eq_right hrK,
            ite_eq_right (fun e => hrK (hdK r e)), h.prev, hsibB r hrb,
            SlotList.predIn_append, ite_eq_right hra]
          simp only [SlotList.predAux, ite_eq_right (Ne.symm hrn)]
          by_cases hl : b.head? = some r
          · rw [ite_eq_left hl, SlotList.predAux_of_head _ hl]
          · rw [ite_eq_right hl, SlotList.predAux_of_head_ne _ hl, SlotList.predAux_of_head_ne _ hl]
      · rw [ite_eq_right hrS]
        have hrK : r ∉ cdt.childrenOf n := fun hk =>
          hrS (List.mem_append_left _ (List.mem_append_right _ hk))
        rw [ite_eq_right (fun e => hrK (hdK r e)),
          ite_eq_right (fun e => hrS (List.mem_append_right _ (hnxB r e))), h.prev]

end TreeAgrees


/-! ### The tree after a move

`moveNode old new` renames `old` to `new` everywhere, so `new` has `old`'s
parent, children and siblings, each renamed, and `old` is outside the tree. -/

namespace CapDerivationTree

section rename

variable {old new : SlotRef}

theorem renameSlot_ne_old (hon : old ≠ new) (x : SlotRef) : renameSlot old new x ≠ old := by
  unfold renameSlot; split
  · exact Ne.symm hon
  · assumption

theorem renameSlot_back_ne_new (hon : old ≠ new) (x : SlotRef) : renameSlot new old x ≠ new := by
  unfold renameSlot; split
  · exact hon
  · assumption

theorem renameSlot_forth {r : SlotRef} (h : r ≠ old) :
    renameSlot old new (renameSlot new old r) = r := by
  unfold renameSlot
  by_cases hn : r = new
  · subst hn; simp
  · simp [hn, h]

theorem renameSlot_inj {x y : SlotRef} (hx : x ≠ new) (hy : y ≠ new)
    (h : renameSlot old new x = renameSlot old new y) : x = y := by
  rw [← renameSlot_back (old := old) hx, ← renameSlot_back (old := old) hy, h]

/-- `ρ x = r` exactly when `x = σ r`, for `x ≠ new` and `r ≠ old`. -/
theorem renameSlot_eq_iff {x r : SlotRef} (hx : x ≠ new) (hr : r ≠ old) :
    renameSlot old new x = r ↔ x = renameSlot new old r := by
  constructor
  · rintro rfl; exact (renameSlot_back hx).symm
  · rintro rfl; exact renameSlot_forth hr

end rename

theorem find?_congr {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.find?_cons, List.find?_cons, h a (List.mem_cons_self ..),
      find?_congr (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem nodup_map_of_inj {α β : Type} {f : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h, hnd => by
    have ⟨haL, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_of_inj
      (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) hnd'⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
    exact haL (h b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) e ▸ hb)

section move

variable {cdt : CapDerivationTree} {old new : SlotRef}

/-- **The children after a move**: none for `old`; for every other slot, the
children of its name before the move (`new`'s are `old`'s), renamed. -/
theorem childrenOf_moveNode (hnew : ¬ cdt.mentions new) (hon : old ≠ new) (q : SlotRef) :
    (cdt.moveNode old new).childrenOf q =
      if q = old then [] else (cdt.childrenOf (renameSlot new old q)).map (renameSlot old new) := by
  rw [childrenOf_eq_kidsIn, moveNode_edges_eq]
  unfold kidsIn moveEdges
  rw [List.filter_map, List.map_map]
  split
  · next hq =>
    subst hq
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    · intro e _
      simp [renameEdge, CapDerivationEdge.isParentOf, renameSlot_ne_old hon]
  · next hq =>
    rw [childrenOf_eq_kidsIn]; unfold kidsIn
    rw [List.map_map]
    have : List.filter ((fun x => x.isParentOf q) ∘ renameEdge old new) cdt.edges =
        List.filter (fun x => x.isParentOf (renameSlot new old q)) cdt.edges := by
      apply List.filter_congr
      intro e he
      have hp := (not_edge_of_not_mentions hnew e he).1
      simp only [Function.comp_def, renameEdge, CapDerivationEdge.isParentOf]
      exact decide_eq_decide.mpr (renameSlot_eq_iff hp hq)
    rw [this]; rfl

/-- **The parent after a move**: none for `old`; for every other slot, the
parent of its name before the move, renamed. -/
theorem parentOf_moveNode (hnew : ¬ cdt.mentions new) (hon : old ≠ new) (r : SlotRef) :
    (cdt.moveNode old new).parentOf r =
      if r = old then none else (cdt.parentOf (renameSlot new old r)).map (renameSlot old new) := by
  unfold parentOf
  rw [moveNode_edges_eq]; unfold moveEdges
  rw [List.find?_map, Option.map_map]
  split
  · next hr =>
    subst hr
    rw [show List.find? _ cdt.edges = none from List.find?_eq_none.mpr fun e _ => by
      simp [renameEdge, CapDerivationEdge.isChildOf, renameSlot_ne_old hon]]
    rfl
  · next hr =>
    rw [Option.map_map]
    rw [find?_congr (q := (·.isChildOf (renameSlot new old r))) fun e he => by
      have hc := (not_edge_of_not_mentions hnew e he).2
      simp only [Function.comp_def, renameEdge, CapDerivationEdge.isChildOf]
      exact decide_eq_decide.mpr (renameSlot_eq_iff hc hr)]
    rfl

theorem childrenUnique_moveNode (hU : cdt.childrenUnique) (hnew : ¬ cdt.mentions new) :
    (cdt.moveNode old new).childrenUnique := by
  unfold childrenUnique; rw [moveNode_edges_eq]; unfold moveEdges
  rw [List.map_map]
  have : (cdt.edges.map ((·.child) ∘ renameEdge old new)) =
      (cdt.edges.map (·.child)).map (renameSlot old new) := by
    rw [List.map_map]; rfl
  rw [this]
  refine nodup_map_of_inj (fun x hx y hy e => ?_) hU
  obtain ⟨ex, hex, rfl⟩ := List.mem_map.mp hx
  obtain ⟨ey, hey, rfl⟩ := List.mem_map.mp hy
  exact renameSlot_inj (not_edge_of_not_mentions hnew ex hex).2
    (not_edge_of_not_mentions hnew ey hey).2 e

theorem moveNode_rootChains_flatten (cdt : CapDerivationTree) (old new : SlotRef) :
    (cdt.moveNode old new).rootChains.flatten = cdt.rootChains.flatten.map (renameSlot old new) := by
  rw [moveNode_rootChains, List.map_flatten]

theorem rootsNodup_moveNode (hnd : cdt.rootChains.flatten.Nodup) (hnew : ¬ cdt.mentions new) :
    (cdt.moveNode old new).rootChains.flatten.Nodup := by
  have hR' : ∀ y ∈ cdt.rootChains.flatten, y ≠ new := fun y hy e => hnew (.inr (e ▸ hy))
  rw [moveNode_rootChains_flatten]
  refine nodup_map_of_inj (fun x hx y hy e => ?_) hnd
  exact renameSlot_inj (hR' x hx) (hR' y hy) e

theorem rootsParentless_moveNode (hR : cdt.rootsParentless) (hnew : ¬ cdt.mentions new)
    (hon : old ≠ new) : (cdt.moveNode old new).rootsParentless := by
  have hR' : ∀ y ∈ cdt.rootChains.flatten, y ≠ new := fun y hy e => hnew (.inr (e ▸ hy))
  intro x hx
  rw [moveNode_rootChains_flatten] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  rw [parentOf_moveNode hnew hon, ite_eq_right (renameSlot_ne_old hon y),
    renameSlot_back (hR' y hy), hR y hy]
  rfl

/-- **The siblings after a move**: `old` alone for `old`; for every other slot,
the siblings of its name before the move, renamed. -/
theorem siblingsOf_moveNode (hU : cdt.childrenUnique) (hnd : cdt.rootChains.flatten.Nodup)
    (hnew : ¬ cdt.mentions new) (hon : old ≠ new) (r : SlotRef) :
    (cdt.moveNode old new).siblingsOf r =
      if r = old then [old] else (cdt.siblingsOf (renameSlot new old r)).map (renameSlot old new) := by
  have hnd' := rootsNodup_moveNode (old := old) hnd hnew
  have hFl := moveNode_rootChains_flatten cdt old new
  have hR' : ∀ y ∈ cdt.rootChains.flatten, y ≠ new := fun y hy e => hnew (.inr (e ▸ hy))
  split
  · next hr =>
    subst hr
    rw [siblingsOf_of_root (by rw [parentOf_moveNode hnew hon, ite_eq_left rfl])]
    unfold rootChain
    refine SlotList.chainOf_of_not_mem fun hm => ?_
    rw [hFl] at hm
    obtain ⟨y, -, e⟩ := List.mem_map.mp hm
    exact renameSlot_ne_old hon y e
  · next hr =>
    unfold siblingsOf
    rw [parentOf_moveNode hnew hon, ite_eq_right hr]
    cases hP : cdt.parentOf (renameSlot new old r) with
    | some p =>
      simp only [Option.map_some]
      have hpn : p ≠ new := fun e => by
        obtain ⟨e', he', hp', -⟩ := (parentOf_eq_some_iff hU p _).mp hP
        exact hnew (.inl ⟨e', he', .inl (hp'.trans e)⟩)
      rw [childrenOf_moveNode hnew hon, ite_eq_right (renameSlot_ne_old hon p), renameSlot_back hpn]
    | none =>
      simp only [Option.map_none]
      unfold rootChain
      rcases SlotList.chainOf_cases cdt.rootChains (renameSlot new old r) with
        ⟨D, hD, hsD, e⟩ | ⟨hn, e⟩
      · rw [e]
        refine SlotList.chainOf_of_mem hnd' (by rw [moveNode_rootChains]; exact List.mem_map_of_mem hD) ?_
        exact List.mem_map.mpr ⟨_, hsD, renameSlot_forth hr⟩
      · rw [e, List.map_singleton, renameSlot_forth hr]
        refine SlotList.chainOf_of_not_mem fun hm => ?_
        rw [hFl] at hm
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
        rw [renameSlot_back (hR' y hy)] at hn
        exact hn hy

end move

end CapDerivationTree

namespace TreeView

/-- **The links after moving `old` to `new`**, slot by slot: `old` holds none;
every other slot holds the links of its name before the move (`new`'s are
`old`'s), each naming `new` where it named `old`. -/
noncomputable def renameView (T : TreeView) (old new : SlotRef) : TreeView := fun r f =>
  if r = old then none
  else (T (CapDerivationTree.renameSlot new old r) f).map (CapDerivationTree.renameSlot old new)

end TreeView

namespace TreeAgrees

open CapDerivationTree TreeView

variable {T : TreeView} {cdt : CapDerivationTree}

/-- **Moving a node to a slot outside the tree** keeps the links agreeing: the
moved slot takes the old one's place, its neighbours and children naming it. -/
theorem moveNode (h : TreeAgrees T cdt) (old new : SlotRef) (hnew : ¬ cdt.mentions new)
    (hon : old ≠ new) : TreeAgrees (T.renameView old new) (cdt.moveNode old new) := by
  have hU := h.childrenUnique
  have hnd := h.rootsNodup
  -- renaming is injective on a slot's siblings, for every name but `old`
  have hInj : ∀ r, ∀ x ∈ cdt.siblingsOf (renameSlot new old r),
      renameSlot old new x = renameSlot old new (renameSlot new old r) → x = renameSlot new old r := by
    intro r x hx e
    have hs : renameSlot new old r ≠ new := renameSlot_back_ne_new hon r
    have hxn : x ≠ new := fun hxe => by
      by_cases hxs : x = renameSlot new old r
      · exact hs (hxs ▸ hxe)
      · exact hnew (hxe ▸ mentions_of_sibling hx hxs)
    exact renameSlot_inj hxn hs e
  refine ⟨childrenUnique_moveNode hU hnew, rootsNodup_moveNode hnd hnew,
    rootsParentless_moveNode h.rootsParentless hnew hon, fun r => ?_, fun p => ?_, fun p => ?_,
    fun r => ?_, fun r => ?_⟩
  · show (if r = old then none else _) = _
    rw [parentOf_moveNode hnew hon, h.parent]
  · show (if p = old then none else _) = _
    rw [childrenOf_moveNode hnew hon]
    split
    · rfl
    · rw [h.firstChild, List.head?_map]
  · show (if p = old then none else _) = _
    rw [childrenOf_moveNode hnew hon]
    split
    · rfl
    · rw [h.lastChild, List.getLast?_map]
  · show (if r = old then none else _) = _
    rw [siblingsOf_moveNode hU hnd hnew hon]
    split
    · next hr => subst hr; simp [SlotList.succIn]
    · next hr =>
      rw [h.next]
      have e := (SlotList.succIn_map _ (hInj r)).symm
      rwa [renameSlot_forth hr] at e
  · show (if r = old then none else _) = _
    rw [siblingsOf_moveNode hU hnd hnew hon]
    split
    · next hr => subst hr; simp [SlotList.predIn, SlotList.predAux]
    · next hr =>
      rw [h.prev]
      have e := (SlotList.predIn_map _ (hInj r)).symm
      rwa [renameSlot_forth hr] at e

end TreeAgrees

/-! ### The stored links -/

namespace TreeView

/-- **A reading of the tree, threaded**: what the four stored links hold.  A
slot's first and last children; and its next and previous siblings, or, past
either end of its siblings, its parent. -/
noncomputable def thread (T : TreeView) : LinkView := fun r f =>
  match f with
  | .firstChild => T r .firstChild
  | .lastChild => T r .lastChild
  | .next => (T r .next).or (T r .parent)
  | .prev => (T r .prev).or (T r .parent)

end TreeView

/-- **A slot's place in the tree, read off the tree.** -/
noncomputable def CapDerivationTree.places (cdt : CapDerivationTree) : TreeView := fun r f =>
  match f with
  | .parent => cdt.parentOf r
  | .firstChild => (cdt.childrenOf r).head?
  | .lastChild => (cdt.childrenOf r).getLast?
  | .next => SlotList.succIn (cdt.siblingsOf r) r
  | .prev => SlotList.predIn (cdt.siblingsOf r) r

/-- **The links encode the tree, in seL4's order.**  Each slot's first-child link
names the newest of its children and its last-child link the oldest, and its next
and previous links its neighbours among its siblings (`siblingsOf`), or its parent
past either end: its parent's children, newest first, or, for a slot with no
parent, its root chain.  No slot is the child of two edges, the root chains list
each slot at most once, and none of them has a parent.  A slot the tree does not
name therefore holds no link at all. -/
structure LinksAgree (L : LinkView) (cdt : CapDerivationTree) : Prop where
  childrenUnique : cdt.childrenUnique
  rootsNodup : cdt.rootChains.flatten.Nodup
  rootsParentless : cdt.rootsParentless
  firstChild : ∀ p, L p .firstChild = (cdt.childrenOf p).head?
  lastChild : ∀ p, L p .lastChild = (cdt.childrenOf p).getLast?
  next : ∀ r, L r .next = (SlotList.succIn (cdt.siblingsOf r) r).or (cdt.parentOf r)
  prev : ∀ r, L r .prev = (SlotList.predIn (cdt.siblingsOf r) r).or (cdt.parentOf r)

theorem TreeAgrees.links {T : TreeView} {cdt : CapDerivationTree} (h : TreeAgrees T cdt) :
    LinksAgree T.thread cdt :=
  ⟨h.childrenUnique, h.rootsNodup, h.rootsParentless, h.firstChild, h.lastChild,
    fun r => by show (T r .next).or (T r .parent) = _; rw [h.next, h.parent],
    fun r => by show (T r .prev).or (T r .parent) = _; rw [h.prev, h.parent]⟩

namespace LinkView

/-- The slots reached from `cur` along next links up to the parent `p`, at most
`fuel` of them: the executable reading of `p`'s children. -/
noncomputable def walk (L : LinkView) (p : SlotRef) : Nat → Option SlotRef → List SlotRef
  | 0, _ => []
  | _ + 1, none => []
  | n + 1, some w => if w = p then [] else w :: walk L p n (L w .next)

/-- Following next links from a duplicate-free list's head reads the list, when
each element's next link is its successor, or `p` for the last, and the fuel
covers the list. -/
theorem walk_of_succ {L : LinkView} {p : SlotRef} :
    ∀ {l : List SlotRef} {n : Nat}, l.Nodup → p ∉ l →
      (∀ w ∈ l, L w .next = (SlotList.succIn l w).or (some p)) →
      l.length ≤ n → walk L p n (l.head?.or (some p)) = l
  | [], n, _, _, _, _ => by cases n <;> simp [walk]
  | a :: l, n, hnd, hp, hs, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have ⟨haL, hnd'⟩ := List.nodup_cons.mp hnd
    have hap : a ≠ p := fun e => hp (e ▸ List.mem_cons_self ..)
    simp only [List.head?_cons, Option.some_or, walk, ite_eq_right hap]
    have ha := hs a (List.mem_cons_self ..)
    simp only [SlotList.succIn_cons, ite_true] at ha
    rw [ha]
    refine congrArg (a :: ·) (walk_of_succ hnd' (fun h => hp (List.mem_cons_of_mem _ h))
      (fun w hw => ?_) (by simp at hn; omega))
    have := hs w (List.mem_cons_of_mem _ hw)
    have haw : ¬ a = w := fun e => haL (e ▸ hw)
    rw [SlotList.succIn_cons, ite_eq_right haw] at this
    exact this

end LinkView

namespace LinksAgree

open CapDerivationTree

variable {L : LinkView} {cdt : CapDerivationTree}

/-- The tree's own reading of itself. -/
theorem tree (h : LinksAgree L cdt) : TreeAgrees cdt.places cdt :=
  ⟨h.childrenUnique, h.rootsNodup, h.rootsParentless, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl⟩

/-- **The links are the tree's reading of itself, threaded.** -/
theorem eq_thread (h : LinksAgree L cdt) : L = cdt.places.thread := by
  funext r f
  cases f
  · exact h.lastChild r
  · exact h.firstChild r
  · exact h.next r
  · exact h.prev r

/-- The children walk from a slot's first child, with fuel the tree's edge
count, reads its children. -/
theorem walk_firstChild (h : LinksAgree L cdt) (hWF : cdt.edgeWellFounded) (p : SlotRef) {k : Nat}
    (hk : cdt.edges.length ≤ k) : L.walk p k (L p .firstChild) = cdt.childrenOf p := by
  have hU := h.childrenUnique
  have hp : p ∉ cdt.childrenOf p :=
    not_mem_childrenOf_self hU (h.tree.parentOf_ne_self_of_wf hWF p)
  have key := LinkView.walk_of_succ (L := L) (p := p) (n := k) (childrenOf_nodup hU p) hp
    (fun w hw => by
      rw [h.next, h.tree.siblingsOf_of_mem_children hw,
        (mem_childrenOf_iff_parentOf hU p w).mp hw])
    (Nat.le_trans (cdt.childrenOf_length_le p) hk)
  rw [h.firstChild]
  cases hc : cdt.childrenOf p with
  | nil => cases k <;> rfl
  | cons a l => rw [hc] at key; simpa using key

/-- **A slot the tree does not name holds no link.** -/
theorem none_of_not_mentions (h : LinksAgree L cdt) {r : SlotRef} (hn : ¬ cdt.mentions r)
    (f : LinkField) : L r f = none := by
  have hN := fun g => h.tree.none_of_not_mentions hn g
  rw [h.eq_thread]
  cases f <;> simp [TreeView.thread, hN]

/-- **Every link names a slot the tree names.** -/
theorem target_mentions (h : LinksAgree L cdt) {r : SlotRef} {f : LinkField} {x : SlotRef}
    (hx : L r f = some x) : cdt.mentions x := by
  rw [h.eq_thread] at hx
  cases f
  · exact h.tree.target_mentions (f := .lastChild) hx
  · exact h.tree.target_mentions (f := .firstChild) hx
  · rcases Option.or_eq_some_iff.mp hx with e | ⟨-, e⟩ <;> exact h.tree.target_mentions e
  · rcases Option.or_eq_some_iff.mp hx with e | ⟨-, e⟩ <;> exact h.tree.target_mentions e

/-- **An empty tree agrees with links that are all empty**: the state the
default state starts from. -/
theorem of_empty {L' : LinkView} {t : CapDerivationTree} (hE : t.edges = [])
    (hR : t.rootChains = []) (hL : ∀ r f, L' r f = none) : LinksAgree L' t := by
  have h := (TreeAgrees.of_empty (T' := fun _ _ => none) hE hR (fun _ _ => rfl)).links
  have e : L' = TreeView.thread (fun _ _ => none) := by
    funext r f; rw [hL]; cases f <;> rfl
  rw [e]; exact h

/-- An acyclic tree has no node that is its own parent. -/
theorem parentOf_ne_self_of_wf (h : LinksAgree L cdt) (hWF : cdt.edgeWellFounded) (n : SlotRef) :
    cdt.parentOf n ≠ some n := h.tree.parentOf_ne_self_of_wf hWF n

end LinksAgree

/-! ### The link writes

Each writes a fixed number of links. -/

namespace LinkView

/-- **Slot `n` is a first child**: the slot its previous link names, its parent
then, names it as its first child. -/
noncomputable def isFirst (L : LinkView) (n : SlotRef) : Bool :=
  match L n .prev with
  | some p => decide (L p .firstChild = some n)
  | none => false

/-- **Slot `n` is a last child**: the slot its next link names, its parent then,
names it as its last child. -/
noncomputable def isLast (L : LinkView) (n : SlotRef) : Bool :=
  match L n .next with
  | some x => decide (L x .lastChild = some n)
  | none => false

/-- The link that leads to a slot from the one before it, `p` its previous link
and `first` whether that names its parent, takes `v`. -/
noncomputable def setBefore (L : LinkView) (p : Option SlotRef) (first : Bool) (v : Option SlotRef) : LinkView :=
  match p with
  | none => L
  | some q => if first then L.set q .firstChild v else L.set q .next v

/-- The link that leads to a slot from the one after it, `x` its next link and
`last` whether that names its parent, takes `v`. -/
noncomputable def setAfter (L : LinkView) (x : Option SlotRef) (last : Bool) (v : Option SlotRef) : LinkView :=
  match x with
  | none => L
  | some q => if last then L.set q .lastChild v else L.set q .prev v

theorem setBefore_apply (L : LinkView) (p : Option SlotRef) (first : Bool) (v : Option SlotRef)
    (r : SlotRef) (f : LinkField) :
    L.setBefore p first v r f =
      if p = some r ∧ f = (if first then .firstChild else .next) then v else L r f := by
  unfold setBefore
  cases p <;> cases first <;> simp [set, @eq_comm _ r]

theorem setAfter_apply (L : LinkView) (x : Option SlotRef) (last : Bool) (v : Option SlotRef)
    (r : SlotRef) (f : LinkField) :
    L.setAfter x last v r f =
      if x = some r ∧ f = (if last then .lastChild else .prev) then v else L r f := by
  unfold setAfter
  cases x <;> cases last <;> simp [set, @eq_comm _ r]

/-- Slot `r` holds the four links `P`. -/
noncomputable def setAll (L : LinkView) (r : SlotRef) (P : LinkField → Option SlotRef) : LinkView :=
  (((L.set r .lastChild (P .lastChild)).set r .firstChild (P .firstChild)).set r .next (P .next)).set
    r .prev (P .prev)

theorem setAll_apply (L : LinkView) (q : SlotRef) (P : LinkField → Option SlotRef) (r : SlotRef)
    (f : LinkField) : L.setAll q P r f = if r = q then P f else L r f := by
  unfold setAll
  by_cases h : r = q <;> cases f <;> simp [set, h]

/-- **The link writes of `addEdge p c`**: `c` becomes `p`'s first child, before
the old first one, or its only child when it had none. -/
noncomputable def addChild (L : LinkView) (p c : SlotRef) : LinkView :=
  let L1 := (L.set c .next ((L p .firstChild).or (some p))).set c .prev (some p)
  let L2 := match L p .firstChild with
    | some x => L1.set x .prev (some c)
    | none => L1.set p .lastChild (some c)
  L2.set p .firstChild (some c)

/-- **The link writes of `appendRoot r`**, `t` the root chain's last slot, if any. -/
noncomputable def appendRoot (L : LinkView) (t : Option SlotRef) (r : SlotRef) : LinkView :=
  match t with
  | some x => (L.set r .prev (some x)).set x .next (some r)
  | none => L

/-- **The link writes of `spliceNode n`**: `n`'s first and last children take its
place between the slot before it and the slot after it, whichever those are; with
no children, those two take each other, or nothing when both are its parent.
`n`'s own links are cleared. -/
noncomputable def spliceLinks (L : LinkView) (n : SlotRef) : LinkView :=
  let p := L n .prev
  let x := L n .next
  let a := L.isFirst n
  let b := L.isLast n
  let L1 := match L n .firstChild with
    | some f => L.set f .prev p
    | none => L
  let L2 := match L n .lastChild with
    | some l => L1.set l .next x
    | none => L1
  let L3 := L2.setBefore p a ((L n .firstChild).or (if a && b then none else x))
  let L4 := L3.setAfter x b ((L n .lastChild).or (if a && b then none else p))
  L4.setAll n (fun _ => none)

/-- **The four links that lead to `n`** name `v` instead: from its first and last
children, and from the slots before and after it. -/
noncomputable def renameLinksTo (L : LinkView) (P : LinkField → Option SlotRef) (first last : Bool)
    (v : SlotRef) : LinkView :=
  let L1 := match P .firstChild with
    | some f => L.set f .prev (some v)
    | none => L
  let L2 := match P .lastChild with
    | some l => L1.set l .next (some v)
    | none => L1
  (L2.setBefore (P .prev) first (some v)).setAfter (P .next) last (some v)

theorem renameLinksTo_apply (L : LinkView) (P : LinkField → Option SlotRef) (first last : Bool)
    (v r : SlotRef) (f : LinkField) :
    L.renameLinksTo P first last v r f =
      if P .firstChild = some r ∧ f = .prev ∨ P .lastChild = some r ∧ f = .next ∨
          P .prev = some r ∧ f = (if first then .firstChild else .next) ∨
          P .next = some r ∧ f = (if last then .lastChild else .prev) then some v
      else L r f := by
  unfold renameLinksTo
  simp only [setAfter_apply, setBefore_apply]
  cases P .firstChild <;> cases P .lastChild <;> simp only [set] <;> grind

/-- **The link writes of `moveNode old new`**: the links that lead to `old` lead
to `new`, `new` takes `old`'s four links, and `old`'s are cleared. -/
noncomputable def moveLinks (L : LinkView) (old new : SlotRef) : LinkView :=
  ((L.renameLinksTo (L old) (L.isFirst old) (L.isLast old) new).setAll new (L old)).setAll old
    (fun _ => none)

/-- The links after exchanging `a` and `b`, slot by slot: each slot holds its
partner's links, each naming the partner of the slot it named. -/
noncomputable def swapView (L : LinkView) (a b : SlotRef) : LinkView := fun r f =>
  (L (CapDerivationTree.swapSlot a b r) f).map (CapDerivationTree.swapSlot a b)

/-- **The link writes of exchanging `a` and `b`**: the links that lead to each
lead to the other, and each takes the other's four links, exchanged. -/
noncomputable def exchangeLinks (L : LinkView) (a b : SlotRef) : LinkView :=
  let L1 := L.renameLinksTo (L a) (L.isFirst a) (L.isLast a) b
  let L2 := L1.renameLinksTo (L b) (L.isFirst b) (L.isLast b) a
  (L2.setAll a (L.swapView a b a)).setAll b (L.swapView a b b)

end LinkView

namespace TreeAgrees

open CapDerivationTree

variable {T : TreeView} {cdt : CapDerivationTree}

/-- **Which slot's first-child, last-child, next and previous links name `n`**:
the slot before `n` by its first-child link when `n` is a first child and by its
next link otherwise, the slot after it likewise, and `n`'s last and first
children by their next and previous links. -/
theorem thread_names_iff (h : TreeAgrees T cdt) (n r : SlotRef) (f : LinkField) :
    T.thread r f = some n ↔
      T.thread n .firstChild = some r ∧ f = .prev ∨ T.thread n .lastChild = some r ∧ f = .next ∨
        T.thread n .prev = some r ∧ f = (if T.thread.isFirst n then .firstChild else .next) ∨
        T.thread n .next = some r ∧ f = (if T.thread.isLast n then .lastChild else .prev) := by
  have N := h.next_eq_some_iff
  have F := h.firstChild_eq_some_iff
  have La := h.lastChild_eq_some_iff
  have hFi : T.thread.isFirst n = decide (T n .prev = none ∧ T n .parent ≠ none) := by
    unfold LinkView.isFirst TreeView.thread
    simp only [F]
    cases hp : T n .prev <;> cases hu : T n .parent <;> simp
  have hLa : T.thread.isLast n = decide (T n .next = none ∧ T n .parent ≠ none) := by
    unfold LinkView.isLast TreeView.thread
    simp only [La]
    cases hp : T n .next <;> cases hu : T n .parent <;> simp
  rw [hFi, hLa]
  have e1 := F n r
  have e2 := La n r
  have e3 := F r n
  have e4 := La r n
  have e5 := N r n
  have e6 := N n r
  cases f <;> simp only [TreeView.thread, Option.or_eq_some_iff] <;> grind

end TreeAgrees

private theorem map_renameSlot (old new : SlotRef) (v : Option SlotRef) :
    v.map (CapDerivationTree.renameSlot old new) = if v = some old then some new else v := by
  cases v with
  | none => rfl
  | some y =>
    unfold CapDerivationTree.renameSlot
    by_cases h : y = old
    · subst h; simp
    · simp [h]

namespace LinksAgree

open CapDerivationTree LinkView

variable {L : LinkView} {cdt : CapDerivationTree}

/-- **The links that name `n`** (`TreeAgrees.thread_names_iff`). -/
theorem names_iff (h : LinksAgree L cdt) (n r : SlotRef) (f : LinkField) :
    L r f = some n ↔
      L n .firstChild = some r ∧ f = .prev ∨ L n .lastChild = some r ∧ f = .next ∨
        L n .prev = some r ∧ f = (if L.isFirst n then .firstChild else .next) ∨
        L n .next = some r ∧ f = (if L.isLast n then .lastChild else .prev) := by
  rw [h.eq_thread]; exact h.tree.thread_names_iff n r f

/-- **Adding an edge to a slot outside the tree**, with its link writes, keeps
the links agreeing: the new slot becomes its source's first child, which is right
after the source in the tree's preorder. -/
theorem addChild (h : LinksAgree L cdt) {p c : SlotRef} (op : DerivationOp)
    (hc : ¬ cdt.mentions c) (hpc : p ≠ c) : LinksAgree (L.addChild p c) (cdt.addEdge p c op) := by
  have hT := h.tree
  have hN := fun g => hT.none_of_not_mentions hc g
  have hNo : ∀ r g, cdt.places r g ≠ some c := fun r g e => hc (hT.target_mentions e)
  have F := hT.firstChild_eq_some_iff p
  have E := hT.firstChild_eq_none_iff p
  have key : L.addChild p c = (cdt.places.addChild p c).thread := by
    rw [h.eq_thread]
    funext r f
    generalize cdt.places = T at *
    unfold LinkView.addChild TreeView.addChild TreeView.thread
    cases hf : T p .firstChild with
    | none =>
      have hl := E.mp hf
      have h1 := hN .next; have h2 := hN .prev; have h3 := hN .parent
      have hcp : c ≠ p := Ne.symm hpc
      by_cases hrc : r = c <;> by_cases hrp : r = p <;> cases f <;>
        simp_all [LinkView.set]
    | some x =>
      have hl : T p .lastChild ≠ none := fun e => by rw [E.mpr e] at hf; cases hf
      have hx := (F x).mp hf
      have hxc : x ≠ c := fun e => hNo p .firstChild (e ▸ hf)
      have h1 := hN .next; have h2 := hN .prev; have h3 := hN .parent
      have hcp : c ≠ p := Ne.symm hpc
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hl
      by_cases hrc : r = c
      · subst hrc; cases f <;> simp [LinkView.set, hcp, Ne.symm hxc, hxc, hN]
      · by_cases hrx : r = x
        · subst hrx; cases f <;> simp +contextual [LinkView.set, hrc, hx.1, hl]
        · have : ¬ x = r := Ne.symm hrx
          cases f <;> simp +contextual [LinkView.set, hrc, hrx, this, hl]
  rw [key]; exact (hT.addChild op hc hpc).links

/-- **Appending a slot outside the tree to the first root chain**, linked after
the chain's last slot `t`, keeps the links agreeing: how boot lays its
capabilities in one chain. -/
theorem appendRoot (h : LinksAgree L cdt) {r : SlotRef} (hr : ¬ cdt.mentions r)
    {t : Option SlotRef} (ht : t = cdt.firstChain.getLast?) :
    LinksAgree (L.appendRoot t r) (cdt.appendRoot r) := by
  have hT := h.tree
  have hN := fun g => hT.none_of_not_mentions hr g
  have key : L.appendRoot t r = (cdt.places.appendRoot t r).thread := by
    rw [h.eq_thread]
    have hRoot : ∀ x, t = some x → cdt.places x .parent = none := fun x e =>
      h.rootsParentless x (by
        rw [CapDerivationTree.rootChains_flatten_eq]
        exact List.mem_append_left _ (List.mem_of_getLast? (ht ▸ e)))
    funext x f
    generalize cdt.places = T at *
    unfold LinkView.appendRoot TreeView.appendRoot TreeView.thread
    cases t with
    | none => cases f <;> simp
    | some y =>
      have := hRoot y rfl
      cases f <;> simp only [LinkView.set] <;> grind
  rw [key]; exact (hT.appendRoot hr ht).links

/-- **Splicing a node out**, with its link writes, keeps the links agreeing: its
children take its place among its siblings, in their order. -/
theorem spliceNode (h : LinksAgree L cdt) (n : SlotRef) (hs : cdt.parentOf n ≠ some n) :
    LinksAgree (L.spliceLinks n) (cdt.spliceNode n) := by
  have hT := h.tree
  have key : L.spliceLinks n = (cdt.places.spliceView n (cdt.childrenOf n)).thread := by
    have hFi := h.names_iff n
    have hK : ∀ r, r ∈ cdt.childrenOf n ↔ cdt.places r .parent = some n := fun r =>
      (hT.parent_eq_some_iff r n).symm
    have hh : (cdt.childrenOf n).head? = cdt.places n .firstChild := rfl
    have hg : (cdt.childrenOf n).getLast? = cdt.places n .lastChild := rfl
    have hsp : cdt.places n .parent ≠ some n := hs
    have N := hT.next_eq_some_iff
    have F := hT.firstChild_eq_some_iff
    have La := hT.lastChild_eq_some_iff
    have E := hT.firstChild_eq_none_iff n
    have P := fun r x => hT.parent_of_next (r := r) (x := x)
    rw [h.eq_thread]
    generalize cdt.places = T at *
    have hA : T.thread.isFirst n = decide (T n .prev = none ∧ T n .parent ≠ none) := by
      unfold LinkView.isFirst TreeView.thread
      simp only [F]
      cases hp : T n .prev <;> cases hu : T n .parent <;> simp
    have hB : T.thread.isLast n = decide (T n .next = none ∧ T n .parent ≠ none) := by
      unfold LinkView.isLast TreeView.thread
      simp only [La]
      cases hp : T n .next <;> cases hu : T n .parent <;> simp
    funext r f
    unfold LinkView.spliceLinks
    simp only [setAll_apply, setAfter_apply, setBefore_apply, hA, hB]
    unfold TreeView.spliceView TreeView.thread
    simp only [hh, hg, hK]
    by_cases hrn : r = n
    · simp [hrn]; cases f <;> rfl
    have N1 := N n r
    have N2 := N r n
    have F1 := F n r
    have F2 := F r n
    have L1 := La n r
    have L2 := La r n
    have P1 := P n r
    have P2 := P r n
    clear P La F N hsp hg hh hK hA hB hFi hT
    unfold LinkView.set
    cases f <;> simp only [ite_eq_right hrn]
    · clear N1 N2 F1 F2 L1 L2 P1 P2 E
      cases hfc : T n .firstChild <;> cases hlc : T n .lastChild <;> cases hp : T n .prev <;>
        cases hx : T n .next <;> cases hu : T n .parent <;>
        simp
    · clear N1 N2 F1 F2 L1 L2 P1 P2 E
      cases hfc : T n .firstChild <;> cases hlc : T n .lastChild <;> cases hp : T n .prev <;>
        cases hx : T n .next <;> cases hu : T n .parent <;>
        simp
    · clear F1 F2 L2
      cases hfc : T n .firstChild <;> cases hlc : T n .lastChild <;> cases hp : T n .prev <;>
        cases hx : T n .next <;> cases hu : T n .parent <;>
        simp only [hfc, hlc, hp, hx, hu] at N1 N2 L1 P1 P2 E <;> simp at N1 N2 L1 P1 P2 E ⊢
      all_goals (cases hrx : T r .next <;> cases hru : T r .parent <;>
        simp only [hrx, hru] at N1 N2 L1 P1 P2 ⊢ <;> simp at N1 N2 L1 P1 P2 ⊢ <;> grind)
    · clear L1 F2 L2
      cases hfc : T n .firstChild <;> cases hlc : T n .lastChild <;> cases hp : T n .prev <;>
        cases hx : T n .next <;> cases hu : T n .parent <;>
        simp only [hfc, hlc, hp, hx, hu] at N1 N2 F1 P1 P2 E <;> simp at N1 N2 F1 P1 P2 E ⊢
      all_goals (cases hrx : T r .prev <;> cases hru : T r .parent <;>
        simp only [hrx, hru] at N1 N2 F1 P1 P2 ⊢ <;> simp at N1 N2 F1 P1 P2 ⊢ <;> grind)
  rw [key]; exact (hT.spliceNode n hs).links

/-- **Moving a node to a slot outside the tree**, with its link writes, keeps
the links agreeing: the moved slot takes the old one's place. -/
theorem moveNode (h : LinksAgree L cdt) (old new : SlotRef) (hnew : ¬ cdt.mentions new)
    (hon : old ≠ new) (hs : cdt.parentOf old ≠ some old) :
    LinksAgree (L.moveLinks old new) (cdt.moveNode old new) := by
  have hT := h.tree
  have hOld : ∀ f, L old f ≠ some old := by
    intro f
    rw [h.eq_thread]
    have h1 := hT.next_ne_self old
    have h2 := hT.prev_ne_self old
    have h3 := hT.firstChild_eq_some_iff old old
    have h4 := hT.lastChild_eq_some_iff old old
    have h5 : cdt.places old .parent ≠ some old := hs
    cases f
    · exact fun e => h5 (h4.mp e).1
    · exact fun e => h5 (h3.mp e).1
    · exact fun e => (Option.or_eq_some_iff.mp e).elim h1 (h5 ·.2)
    · exact fun e => (Option.or_eq_some_iff.mp e).elim h2 (h5 ·.2)
  have key : L.moveLinks old new = (cdt.places.renameView old new).thread := by
    have hv : (cdt.places.renameView old new).thread = fun r f =>
        if r = old then none
        else (L (renameSlot new old r) f).map (renameSlot old new) := by
      rw [h.eq_thread]
      funext r f
      unfold TreeView.renameView TreeView.thread
      by_cases hr : r = old
      · cases f <;> simp [hr]
      · cases f <;> simp only [ite_eq_right hr] <;>
          first
            | rfl
            | (cases cdt.places (renameSlot new old r) .next <;> rfl)
            | (cases cdt.places (renameSlot new old r) .prev <;> rfl)
    rw [hv]
    funext r f
    unfold LinkView.moveLinks
    simp only [setAll_apply, renameLinksTo_apply]
    by_cases hro : r = old
    · simp [hro]
    rw [ite_eq_right hro, ite_eq_right hro]
    by_cases hrn : r = new
    · subst hrn
      have hσ : renameSlot r old r = old := by simp [renameSlot]
      rw [ite_eq_left rfl, hσ, map_renameSlot, ite_eq_right (hOld f)]
    · have hσ : renameSlot new old r = r := by simp [renameSlot, hrn]
      rw [ite_eq_right hrn, hσ, map_renameSlot]
      simp only [← h.names_iff old r f]
  rw [key]; exact (hT.moveNode old new hnew hon).links

end LinksAgree

end SeLe4n.Model
