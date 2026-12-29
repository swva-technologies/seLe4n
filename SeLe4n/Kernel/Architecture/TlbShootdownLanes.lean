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

/-- The lane table fits one word vector. -/
theorem laneTableWords_le : laneTableWords ≤ 2 ^ 28 := by
  have h := numCores_le_max
  unfold maxCoreCount at h
  unfold laneTableWords laneWords laneSlots
  have : numCores * numCores ≤ 4096 * 4096 := Nat.mul_le_mul h h
  omega

/-- The pending entries one target can hold: one lane's worth per initiator. -/
noncomputable def lanePendingCapacity : Nat := numCores * laneSlots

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
  have hc := c.isLt; have hc' := c'.isLt
  unfold laneBase at h
  -- the offset is the remainder and the lane index the quotient by `laneWords`
  have hm := congrArg (· % laneWords) h
  have hd := congrArg (· / laneWords) h
  have hw : 0 < laneWords := by unfold laneWords; omega
  simp only [Nat.mul_add_mod_of_lt hk, Nat.mul_add_mod_of_lt hk'] at hm
  simp only [Nat.add_comm _ k, Nat.add_comm _ k', Nat.add_mul_div_right _ _ hw,
    Nat.div_eq_of_lt hk, Nat.div_eq_of_lt hk', Nat.zero_add] at hd
  have hq := congrArg (· / numCores) hd
  have hr := congrArg (· % numCores) hd
  have hn : 0 < numCores := numCores_pos
  simp only [Nat.add_comm _ c.val, Nat.add_comm _ c'.val, Nat.add_mul_div_right _ _ hn,
    Nat.div_eq_of_lt hc, Nat.div_eq_of_lt hc', Nat.zero_add] at hq
  simp only [Nat.add_comm _ c.val, Nat.add_comm _ c'.val, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at hr
  exact ⟨Fin.ext hq, Fin.ext hr, hm⟩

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

/-- The word index of word `k` of the lane of target `t` and initiator `c`,
computed in words (`laneWordIndex_toNat`). -/
@[inline] def laneWordIndex (t c : CoreId) (k : UInt64) : UInt64 :=
  (t.val.toUInt64 * numCores.toUInt64 + c.val.toUInt64) * 9 + k

theorem laneWordIndex_toNat (t c : CoreId) {k : UInt64} (hk : k.toNat < laneWords) :
    (laneWordIndex t c k).toNat = laneBase t c + k.toNat := by
  have ht := t.isLt; have hc := c.isLt
  have hmax := numCores_le_max
  unfold maxCoreCount at hmax
  unfold laneWordIndex laneBase
  unfold laneWords laneSlots at hk
  have e0 : numCores.toUInt64.toNat = numCores := WordVec.toUInt64_toNat_of_lt (by omega)
  have e1 : t.val.toUInt64.toNat = t.val := WordVec.toUInt64_toNat_of_lt (by omega)
  have e2 : c.val.toUInt64.toNat = c.val := WordVec.toUInt64_toNat_of_lt (by omega)
  have hlane : t.val * numCores + c.val < 4096 * 4096 := by
    have h1 : t.val * numCores + c.val < (t.val + 1) * numCores := by rw [Nat.succ_mul]; omega
    have h2 : (t.val + 1) * numCores ≤ 4096 * 4096 := Nat.mul_le_mul (by omega) hmax
    omega
  have hm1 : t.val * numCores < 2 ^ 64 := by omega
  simp only [UInt64.toNat_add, UInt64.toNat_mul, e0, e1, e2, Nat.mod_eq_of_lt hm1]
  unfold laneWords laneSlots
  show ((t.val * numCores + c.val) % 2 ^ 64 * 9 % 2 ^ 64 + k.toNat) % 2 ^ 64 = _
  omega

/-- `word` as it runs: the index computed in words. -/
@[inline] def wordImpl (L : ShootdownLanes) (t c : CoreId) (k : Nat) (hk : k < laneWords) : UInt64 :=
  L.words.getW (laneWordIndex t c k.toUInt64) (by
    have hk' : k.toUInt64.toNat < laneWords := by
      rw [WordVec.toUInt64_toNat_of_lt (by unfold laneWords laneSlots at hk; omega)]; exact hk
    rw [laneWordIndex_toNat t c hk']; exact laneBase_add_lt t c hk')

@[csimp] theorem word_eq_impl : @word = @wordImpl := by
  funext L t c k hk
  have hk' : k.toUInt64.toNat = k :=
    WordVec.toUInt64_toNat_of_lt (by unfold laneWords laneSlots at hk; omega)
  unfold word wordImpl
  rw [WordVec.getW_eq]
  congr 1; apply Fin.ext
  show _ = (laneWordIndex t c k.toUInt64).toNat
  rw [laneWordIndex_toNat t c (by rw [hk']; exact hk), hk']

/-- `setWord` as it runs: the index computed in words. -/
@[inline] def setWordImpl (L : ShootdownLanes) (t c : CoreId) (k : Nat) (x : UInt64)
    (hk : k < laneWords) : ShootdownLanes :=
  ⟨L.words.setW (laneWordIndex t c k.toUInt64) x (by
    have hk' : k.toUInt64.toNat < laneWords := by
      rw [WordVec.toUInt64_toNat_of_lt (by unfold laneWords laneSlots at hk; omega)]; exact hk
    rw [laneWordIndex_toNat t c hk']; exact laneBase_add_lt t c hk')⟩

@[csimp] theorem setWord_eq_impl : @setWord = @setWordImpl := by
  funext L t c k x hk
  have hk' : k.toUInt64.toNat = k :=
    WordVec.toUInt64_toNat_of_lt (by unfold laneWords laneSlots at hk; omega)
  unfold setWord setWordImpl
  rw [WordVec.setW_eq]
  congr 2
  rw [laneWordIndex_toNat t c (by rw [hk']; exact hk), hk']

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

/-- **Whether a core servicing `op` must leave the address space of ASID `a`**:
an `.aside1` retires its own ASID, and a full flush retires every one, because a
lane that owes more than `laneSlots` invalidations collapses to one full flush
in place of the `.aside1` operands it held (`pushOwed`).  A per-address
invalidation retires none.  A round's `.aside1` names an address space whose
root goes back to its untyped, so a core still running under it must leave it
before it acknowledges; the HAL's round handler evicts `TTBR0_EL1` by exactly
this rule (`op_retires_translation`). -/
def _root_.SeLe4n.Kernel.Architecture.TlbInvalidation.retiresTranslation :
    TlbInvalidation → UInt16 → Prop
  | .vmalle1, _ => True
  | .aside1 b, a => b = a
  | .vae1 _ _, _ => False
  | .vale1 _ _, _ => False

/-- **What a lane owes**: the invalidations initiator `c` has posted to target
`t` and not yet seen completed, in posting order.  The proof view of the lane. -/
noncomputable def view (L : ShootdownLanes) (t c : CoreId) : List TlbInvalidation :=
  ((List.finRange laneSlots).take (L.count t c).toNat).map (L.slotOp t c)

/-- The lane list after a posting: appended while there is room, else one full
flush in place of everything (the specification's per-initiator coalescing). -/
noncomputable def pushOwed (l : List TlbInvalidation) (op : TlbInvalidation) : List TlbInvalidation :=
  if l.length < laneSlots then l ++ [op] else [.vmalle1]

/-- Write invalidation `op` into slot `i` of a lane. -/
@[inline] def setSlotWords (L : ShootdownLanes) (t c : CoreId) (i : Nat) (hi : i < laneSlots)
    (h v : UInt64) : ShootdownLanes :=
  (L.setWord t c (1 + 2 * i) h (slotHead_lt hi)).setWord t c (2 + 2 * i) v (slotAddr_lt hi)

theorem slotHeadOffset_toNat {i : Nat} (hi : i < laneSlots) :
    (1 + 2 * i.toUInt64).toNat = 1 + 2 * i := by
  unfold laneSlots at hi
  have e1 : i.toUInt64.toNat = i := WordVec.toUInt64_toNat_of_lt (by omega)
  simp only [UInt64.toNat_add, UInt64.toNat_mul, e1]
  show (1 + 2 * i % 2 ^ 64) % 2 ^ 64 = _
  omega

theorem slotAddrOffset_toNat {i : Nat} (hi : i < laneSlots) :
    (2 + 2 * i.toUInt64).toNat = 2 + 2 * i := by
  unfold laneSlots at hi
  have e1 : i.toUInt64.toNat = i := WordVec.toUInt64_toNat_of_lt (by omega)
  simp only [UInt64.toNat_add, UInt64.toNat_mul, e1]
  show (2 + 2 * i % 2 ^ 64) % 2 ^ 64 = _
  omega

/-- `setSlotWords` as it runs: the slot's word offsets computed in words, so a
slot index read off the count word takes no `Nat` arithmetic. -/
@[inline] def setSlotWordsImpl (L : ShootdownLanes) (t c : CoreId) (i : Nat) (hi : i < laneSlots)
    (h v : UInt64) : ShootdownLanes :=
  have hh : (laneWordIndex t c (1 + 2 * i.toUInt64)).toNat < laneTableWords := by
    rw [laneWordIndex_toNat t c (by rw [slotHeadOffset_toNat hi]; exact slotHead_lt hi),
      slotHeadOffset_toNat hi]
    exact laneBase_add_lt t c (slotHead_lt hi)
  have hv : (laneWordIndex t c (2 + 2 * i.toUInt64)).toNat < laneTableWords := by
    rw [laneWordIndex_toNat t c (by rw [slotAddrOffset_toNat hi]; exact slotAddr_lt hi),
      slotAddrOffset_toNat hi]
    exact laneBase_add_lt t c (slotAddr_lt hi)
  ⟨(L.words.setW (laneWordIndex t c (1 + 2 * i.toUInt64)) h hh).setW
    (laneWordIndex t c (2 + 2 * i.toUInt64)) v hv⟩

@[csimp] theorem setSlotWords_eq_impl : @setSlotWords = @setSlotWordsImpl := by
  funext L t c i hi h v
  unfold setSlotWords setSlotWordsImpl
  simp only [setWord_eq_impl]
  unfold setWordImpl
  simp only [WordVec.setW_eq]
  have eh : (laneWordIndex t c (1 + 2 * i.toUInt64)).toNat
      = (laneWordIndex t c (1 + 2 * i).toUInt64).toNat := by
    rw [laneWordIndex_toNat t c (by rw [slotHeadOffset_toNat hi]; exact slotHead_lt hi),
      laneWordIndex_toNat t c (by
        rw [WordVec.toUInt64_toNat_of_lt (by unfold laneSlots at hi; omega)]; exact slotHead_lt hi),
      slotHeadOffset_toNat hi,
      WordVec.toUInt64_toNat_of_lt (by unfold laneSlots at hi; omega)]
  have ev : (laneWordIndex t c (2 + 2 * i.toUInt64)).toNat
      = (laneWordIndex t c (2 + 2 * i).toUInt64).toNat := by
    rw [laneWordIndex_toNat t c (by rw [slotAddrOffset_toNat hi]; exact slotAddr_lt hi),
      laneWordIndex_toNat t c (by
        rw [WordVec.toUInt64_toNat_of_lt (by unfold laneSlots at hi; omega)]; exact slotAddr_lt hi),
      slotAddrOffset_toNat hi,
      WordVec.toUInt64_toNat_of_lt (by unfold laneSlots at hi; omega)]
  simp only [eh, ev]

/-- Write `op`'s two words into slot `i` of a lane. -/
@[inline] def setSlot (L : ShootdownLanes) (t c : CoreId) (i : Nat) (hi : i < laneSlots)
    (op : TlbInvalidation) : ShootdownLanes :=
  L.setSlotWords t c i hi op.headWord op.toVaddr

/-- **Post the invalidation whose slot words are `h` and `v`** from initiator `c`
to target `t`, in place: into the next free slot, or, when the lane is full, as a
full flush in its first slot.  The posting loops take the words once, before
the loop, so no invalidation value crosses it. -/
@[inline] def enqueueWords (L : ShootdownLanes) (t c : CoreId) (h v : UInt64) : ShootdownLanes :=
  let n := L.count t c
  if hn : n < 4 then
    (L.setSlotWords t c n.toNat (show n.toNat < laneSlots from UInt64.lt_iff_toNat_lt.mp hn)
      h v).setWord t c 0 (n + 1) (by decide)
  else
    (L.setSlot t c 0 (by decide) .vmalle1).setWord t c 0 1 (by decide)

/-- `enqueueWords` as it runs: the slot index is the count word itself, so
nothing converts it to a `Nat`. -/
@[inline] def enqueueWordsImpl (L : ShootdownLanes) (t c : CoreId) (h v : UInt64) :
    ShootdownLanes :=
  let n := L.count t c
  if hn : n < 4 then
    have hi : n.toNat < laneSlots := UInt64.lt_iff_toNat_lt.mp hn
    have hh : (laneWordIndex t c (1 + 2 * n)).toNat < laneTableWords := by
      have e := slotHeadOffset_toNat hi
      rw [WordVec.toNat_toUInt64_self] at e
      rw [laneWordIndex_toNat t c (by rw [e]; exact slotHead_lt hi), e]
      exact laneBase_add_lt t c (slotHead_lt hi)
    have hv : (laneWordIndex t c (2 + 2 * n)).toNat < laneTableWords := by
      have e := slotAddrOffset_toNat hi
      rw [WordVec.toNat_toUInt64_self] at e
      rw [laneWordIndex_toNat t c (by rw [e]; exact slotAddr_lt hi), e]
      exact laneBase_add_lt t c (slotAddr_lt hi)
    (⟨(L.words.setW (laneWordIndex t c (1 + 2 * n)) h hh).setW
      (laneWordIndex t c (2 + 2 * n)) v hv⟩ : ShootdownLanes).setWord t c 0 (n + 1) (by decide)
  else
    (L.setSlot t c 0 (by decide) .vmalle1).setWord t c 0 1 (by decide)

@[csimp] theorem enqueueWords_eq_impl : @enqueueWords = @enqueueWordsImpl := by
  funext L t c h v
  unfold enqueueWords enqueueWordsImpl
  dsimp only
  split
  · rw [setSlotWords_eq_impl]
    unfold setSlotWordsImpl
    simp only [WordVec.toNat_toUInt64_self]
  · rfl

/-- **Post `op` from initiator `c` to target `t`** (`enqueueWords` on `op`'s
slot words). -/
@[inline] def enqueue (L : ShootdownLanes) (t c : CoreId) (op : TlbInvalidation) : ShootdownLanes :=
  L.enqueueWords t c op.headWord op.toVaddr

/-- **Empty the lane** of target `t` and initiator `c`: the initiator saw its
round complete. -/
@[inline] def clear (L : ShootdownLanes) (t c : CoreId) : ShootdownLanes :=
  L.setWord t c 0 0 (by decide)

/-- Every lane empty: the boot value. -/
def empty : ShootdownLanes := ⟨WordVec.zero laneTableWords (WordVec.fits_of_le laneTableWords_le)⟩

theorem word_empty (t c : CoreId) (k : Nat) (hk : k < laneWords) : empty.word t c k hk = 0 := by
  unfold empty word; exact WordVec.get_zero _ (WordVec.fits_of_le laneTableWords_le) _

/-- At boot no lane owes anything. -/
@[simp] theorem view_empty (t c : CoreId) : empty.view t c = [] := by
  unfold view count; rw [word_empty]; rfl

/-- A lane's view reads that lane's words alone. -/
theorem view_congr {L L' : ShootdownLanes} {t c : CoreId}
    (h : ∀ k (hk : k < laneWords), L'.word t c k hk = L.word t c k hk) :
    L'.view t c = L.view t c := by
  unfold view count slotOp
  simp only [h]

theorem word_setSlotWords (L : ShootdownLanes) (t c t' c' : CoreId) (i : Nat) (hi : i < laneSlots)
    (h v : UInt64) (k : Nat) (hk : k < laneWords) :
    (L.setSlotWords t c i hi h v).word t' c' k hk =
      if t' = t ∧ c' = c ∧ k = 1 + 2 * i then h
      else if t' = t ∧ c' = c ∧ k = 2 + 2 * i then v
      else L.word t' c' k hk := by
  unfold setSlotWords
  rw [word_setWord, word_setWord]
  by_cases h1 : t' = t ∧ c' = c ∧ k = 2 + 2 * i
  · simp [h1]
  · simp only [h1, ite_false]

theorem word_setSlot (L : ShootdownLanes) (t c t' c' : CoreId) (i : Nat) (hi : i < laneSlots)
    (op : TlbInvalidation) (k : Nat) (hk : k < laneWords) :
    (L.setSlot t c i hi op).word t' c' k hk =
      if t' = t ∧ c' = c ∧ k = 1 + 2 * i then op.headWord
      else if t' = t ∧ c' = c ∧ k = 2 + 2 * i then op.toVaddr
      else L.word t' c' k hk :=
  word_setSlotWords L t c t' c' i hi _ _ k hk

/-- Posting to one lane leaves every other lane's words as they were. -/
theorem word_enqueue_of_ne (L : ShootdownLanes) {t c t' c' : CoreId} (op : TlbInvalidation)
    (hne : ¬(t' = t ∧ c' = c)) (k : Nat) (hk : k < laneWords) :
    (L.enqueue t c op).word t' c' k hk = L.word t' c' k hk := by
  have h' : ∀ k', ¬(t' = t ∧ c' = c ∧ k = k') := fun _ h => hne ⟨h.1, h.2.1⟩
  unfold enqueue enqueueWords; dsimp only
  split
  · rw [word_setWord, word_setSlotWords]; simp only [h', ite_false]
  · rw [word_setWord, word_setSlot]; simp only [h', ite_false]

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
    unfold enqueue enqueueWords; dsimp only
    split
    · rename_i hn
      have hn' : (L.count t' c').toNat < 4 := UInt64.lt_iff_toNat_lt.mp hn
      have hc : ((L.count t' c') + 1).toNat = (L.count t' c').toNat + 1 := by
        rw [UInt64.toNat_add]; simp; omega
      simp only [show min (L.count t' c').toNat laneSlots < laneSlots by unfold laneSlots; omega, ite_true]
      unfold view
      have hcount : ((L.setSlotWords t' c' (L.count t' c').toNat
          (show (L.count t' c').toNat < laneSlots from hn') op.headWord op.toVaddr).setWord t' c' 0
          (L.count t' c' + 1) (by decide)).count t' c' = L.count t' c' + 1 := by
        unfold count; rw [word_setWord]; simp
      rw [hcount, hc, take_finRange_add_one (show (L.count t' c').toNat < laneSlots from hn'),
        List.map_append]
      congr 1
      · apply List.map_congr_left
        intro x hx
        have := lt_of_mem_take_finRange hx
        unfold slotOp
        rw [word_setWord, word_setWord, word_setSlotWords, word_setSlotWords]
        have e1 : ¬(1 + 2 * x.val = 0) := by omega
        have e2 : ¬(2 + 2 * x.val = 0) := by omega
        have e3 : ¬(1 + 2 * x.val = 1 + 2 * (L.count t' c').toNat) := by omega
        have e4 : ¬(1 + 2 * x.val = 2 + 2 * (L.count t' c').toNat) := by omega
        have e5 : ¬(2 + 2 * x.val = 1 + 2 * (L.count t' c').toNat) := by omega
        have e6 : ¬(2 + 2 * x.val = 2 + 2 * (L.count t' c').toNat) := by omega
        simp only [e1, e2, e3, e4, e5, e6, and_false, ite_false]
      · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
        unfold slotOp
        rw [word_setWord, word_setWord, word_setSlotWords, word_setSlotWords]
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

/-- **A lane's posting never drops a retirement**: an ASID that an invalidation
the lane owed retires, or that the posted one retires, is still retired by an
invalidation the lane owes afterwards, the collapse to a full flush included. -/
theorem pushOwed_retirement_covered (l : List TlbInvalidation) (op : TlbInvalidation)
    (a : UInt16) (h : (∃ o ∈ l, o.retiresTranslation a) ∨ op.retiresTranslation a) :
    ∃ o ∈ pushOwed l op, o.retiresTranslation a := by
  unfold pushOwed
  split
  · rcases h with ⟨o, ho, hr⟩ | hr
    · exact ⟨o, List.mem_append_left _ ho, hr⟩
    · exact ⟨op, List.mem_append_right _ (List.mem_singleton_self _), hr⟩
  · exact ⟨.vmalle1, List.mem_singleton_self _, trivial⟩

/-- **A posting keeps every retirement a lane owes**: after `enqueue` into the
lane from `c` to `t`, the lane from `c` to any `t'` still owes an invalidation
retiring each ASID it owed one for, and the lane posted to owes one retiring the
ASID the posted invalidation retires, also when it collapsed to a full flush. -/
theorem view_enqueue_retirement_covered (L : ShootdownLanes) (t c t' : CoreId)
    (op : TlbInvalidation) (a : UInt16)
    (h : (∃ o ∈ L.view t' c, o.retiresTranslation a) ∨ (t' = t ∧ op.retiresTranslation a)) :
    ∃ o ∈ (L.enqueue t c op).view t' c, o.retiresTranslation a := by
  rw [view_enqueue]
  by_cases ht : t' = t
  · subst ht; simp only [and_self, ↓reduceIte]
    exact pushOwed_retirement_covered _ op a (h.imp id And.right)
  · simp only [ht, false_and, ↓reduceIte]
    rcases h with h | h
    · exact h
    · exact absurd h.1 ht

/-- **Empty every lane of target `t`**: the target serviced everything
queued for it. -/
noncomputable def clearTarget (L : ShootdownLanes) (t : CoreId) : ShootdownLanes :=
  (List.finRange numCores).foldl (fun L c => L.clear t c) L

private theorem view_foldl_clear (t t' c' : CoreId) :
    ∀ (cs : List CoreId) (L : ShootdownLanes),
      (cs.foldl (fun L c => L.clear t c) L).view t' c' =
        if t' = t ∧ c' ∈ cs then [] else L.view t' c'
  | [], L => by simp
  | c :: cs, L => by
    rw [List.foldl_cons, view_foldl_clear t t' c' cs, view_clear]
    by_cases h1 : t' = t <;> by_cases h2 : c' = c <;> simp [h1, h2]

/-- A target's lanes all empty after `clearTarget`; the others are as they
were. -/
theorem view_clearTarget (L : ShootdownLanes) (t t' c' : CoreId) :
    (L.clearTarget t).view t' c' = if t' = t then [] else L.view t' c' := by
  unfold clearTarget
  rw [view_foldl_clear]
  simp [List.mem_finRange]

/-- A lane that owes nothing has a zero count. -/
theorem count_eq_zero_of_view_nil {L : ShootdownLanes} {t c : CoreId} (h : L.view t c = []) :
    L.count t c = 0 := by
  have := congrArg List.length h
  rw [length_view] at this
  have h0 : (L.count t c).toNat = 0 := by
    unfold laneSlots at this; simp only [List.length_nil] at this; omega
  exact UInt64.toNat_inj.mp (by simpa using h0)

/-- Emptying a lane that owes nothing changes no word. -/
theorem clear_of_view_nil {L : ShootdownLanes} {t c : CoreId} (h : L.view t c = []) :
    L.clear t c = L := by
  have h0 := count_eq_zero_of_view_nil h
  unfold count word at h0
  unfold clear setWord
  cases L with
  | mk w =>
    congr 1
    dsimp only at h0 ⊢
    have := WordVec.set_get_self w ⟨laneBase t c + 0, laneBase_add_lt t c (by decide)⟩
    rw [h0] at this
    exact this

/-- Two lane tables with the same words are equal. -/
theorem ext {L L' : ShootdownLanes}
    (h : ∀ t c k (hk : k < laneWords), L.word t c k hk = L'.word t c k hk) : L = L' := by
  cases L with | mk w => cases L' with | mk w' =>
  congr 1
  apply WordVec.ext
  intro ⟨i, hi⟩
  have hw : 0 < laneWords := by unfold laneWords; omega
  have hn : 0 < numCores := numCores_pos
  let k := i % laneWords
  let j := i / laneWords
  have hj : j < numCores * numCores := by
    unfold laneTableWords at hi
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
  let t : CoreId := ⟨j / numCores, Nat.div_lt_of_lt_mul hj⟩
  let c : CoreId := ⟨j % numCores, Nat.mod_lt _ hn⟩
  have hk : k < laneWords := Nat.mod_lt _ hw
  have hidx : laneBase t c + k = i := by
    unfold laneBase
    show (j / numCores * numCores + j % numCores) * laneWords + i % laneWords = i
    rw [Nat.mul_comm (j / numCores), Nat.div_add_mod, Nat.mul_comm]
    exact Nat.div_add_mod i laneWords
  have := h t c k hk
  unfold word at this
  simp only [hidx] at this
  exact this

theorem word_clear (L : ShootdownLanes) (t c t' c' : CoreId) (k : Nat) (hk : k < laneWords) :
    (L.clear t c).word t' c' k hk = if t' = t ∧ c' = c ∧ k = 0 then 0 else L.word t' c' k hk := by
  unfold clear; rw [word_setWord]

private theorem word_foldl_clear (t t' c' : CoreId) (k : Nat) (hk : k < laneWords) :
    ∀ (cs : List CoreId) (L : ShootdownLanes),
      (cs.foldl (fun L c => L.clear t c) L).word t' c' k hk =
        if t' = t ∧ c' ∈ cs ∧ k = 0 then 0 else L.word t' c' k hk
  | [], L => by simp
  | c :: cs, L => by
    rw [List.foldl_cons, word_foldl_clear t t' c' k hk cs, word_clear]
    by_cases h1 : t' = t <;> by_cases h2 : c' = c <;> by_cases h3 : k = 0 <;> simp [h1, h2, h3]

theorem word_clearTarget (L : ShootdownLanes) (t t' c' : CoreId) (k : Nat) (hk : k < laneWords) :
    (L.clearTarget t).word t' c' k hk = if t' = t ∧ k = 0 then 0 else L.word t' c' k hk := by
  unfold clearTarget; rw [word_foldl_clear]; simp [List.mem_finRange]

/-- Emptying two targets' lanes in either order leaves the same words. -/
theorem clearTarget_comm (L : ShootdownLanes) (t₁ t₂ : CoreId) :
    (L.clearTarget t₁).clearTarget t₂ = (L.clearTarget t₂).clearTarget t₁ := by
  apply ext; intro t c k hk
  simp only [word_clearTarget]
  by_cases h1 : t = t₁ <;> by_cases h2 : t = t₂ <;> by_cases h3 : k = 0 <;> simp [h1, h2, h3]

/-- Emptying a target's lanes twice is emptying them once. -/
theorem clearTarget_idem (L : ShootdownLanes) (t : CoreId) :
    (L.clearTarget t).clearTarget t = L.clearTarget t := by
  apply ext; intro t' c k hk
  simp only [word_clearTarget]
  by_cases h1 : t' = t <;> by_cases h3 : k = 0 <;> simp [h1, h3]

/-- **Empty initiator `c`'s lanes on the targets `ts`**: what a catch-up writes. -/
@[inline] def clearFrom (L : ShootdownLanes) (ts : List CoreId) (c : CoreId) : ShootdownLanes :=
  ts.foldl (fun L t => L.clear t c) L

@[simp] theorem clearFrom_nil (L : ShootdownLanes) (c : CoreId) : L.clearFrom [] c = L := rfl

end ShootdownLanes

end SeLe4n.Kernel.Architecture
