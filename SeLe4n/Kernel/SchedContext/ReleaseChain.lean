-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Prelude

/-!
# Linked chains of scheduling contexts

WS-ZA ZA6.3: each core's release queue keeps its scheduling contexts in a
doubly linked list whose links are stored in the contexts
(`SchedContext.releaseNextCode`, `releasePrevCode`) and whose head is stored per core, as seL4-MCS links its release queue through
the threads.  This module is the representation-independent part: a list `l`
*is* the chain a link function `nx` describes from a head code (`Chain`), the
previous links name each later member's predecessor (`Back`), and
the three edits the release queue performs — placing a context between two
members, unlinking a member, and dropping a prefix — are proven to give the
chain of the edited list, given only what the edit wrote at each member.

A link is the context's id itself (`code s = s.val`), `0` for none as seL4
stores a pointer, so a link field is a scalar read with no arithmetic.  The
reserved id `0` is never queued: every lemma that reads a link as a member takes
that its members' ids are nonzero.
-/

namespace SeLe4n.Kernel.ReleaseChain

open SeLe4n

/-- The link word of a scheduling context: its id (`SchedContextId.linkCode (some s)`). -/
@[inline] def code (s : SchedContextId) : UInt64 := s.word

theorem code_ne_zero {s : SchedContextId} (h : s.val ≠ 0) : code s ≠ 0 := by
  simpa [code] using h

/-- The context a nonzero link word names. -/
@[inline] def decode (c : UInt64) : SchedContextId := ⟨c⟩

@[simp] theorem decode_code (s : SchedContextId) : decode (code s) = s := rfl

theorem code_inj {a b : SchedContextId} (h : code a = code b) : a = b := by
  simpa using congrArg decode h

theorem code_decode (c : UInt64) : code (decode c) = c := rfl

/-- The code of `l`'s first element, `e` when `l` is empty. -/
def firstCode (e : UInt64) : List SchedContextId → UInt64
  | [] => e
  | x :: _ => code x

@[simp] theorem firstCode_nil (e : UInt64) : firstCode e [] = e := rfl
@[simp] theorem firstCode_cons (e : UInt64) (x : SchedContextId) (r : List SchedContextId) :
    firstCode e (x :: r) = code x := rfl

/-- The code of `l`'s last element, `e` when `l` is empty. -/
noncomputable def lastCode (e : UInt64) (l : List SchedContextId) : UInt64 := l.foldl (fun _ x => code x) e

@[simp] theorem lastCode_nil (e : UInt64) : lastCode e [] = e := rfl
@[simp] theorem lastCode_cons (e : UInt64) (x : SchedContextId) (l : List SchedContextId) :
    lastCode e (x :: l) = lastCode (code x) l := rfl

theorem lastCode_append (e : UInt64) (A B : List SchedContextId) :
    lastCode e (A ++ B) = lastCode (lastCode e A) B := by
  simp [lastCode, List.foldl_append]

@[simp] theorem lastCode_append_single (e : UInt64) (A : List SchedContextId) (y : SchedContextId) :
    lastCode e (A ++ [y]) = code y := by
  rw [lastCode_append]; rfl

/-- **A segment**: reading from code `h` along `nx` meets `l`'s members in order
and then code `e`. -/
def Seg (nx : SchedContextId → UInt64) : UInt64 → UInt64 → List SchedContextId → Prop
  | h, e, [] => h = e
  | h, e, x :: r => h = code x ∧ Seg nx (nx x) e r

@[simp] theorem seg_nil (nx : SchedContextId → UInt64) (h e : UInt64) : Seg nx h e [] ↔ h = e := Iff.rfl

@[simp] theorem seg_cons (nx : SchedContextId → UInt64) (h e : UInt64) (x : SchedContextId)
    (r : List SchedContextId) : Seg nx h e (x :: r) ↔ h = code x ∧ Seg nx (nx x) e r := Iff.rfl

/-- **A chain**: the segment that ends at no context. -/
abbrev Chain (nx : SchedContextId → UInt64) (h : UInt64) (l : List SchedContextId) : Prop :=
  Seg nx h 0 l

/-- A segment starts at its first member's code. -/
theorem Seg.head_eq {nx : SchedContextId → UInt64} {h e : UInt64} {l : List SchedContextId}
    (hs : Seg nx h e l) : h = firstCode e l := by
  cases l with
  | nil => exact hs
  | cons x r => exact hs.1

/-- `Seg` reads `nx` only at the members. -/
theorem Seg.congr {nx nx' : SchedContextId → UInt64} {h e : UInt64} {l : List SchedContextId}
    (hs : Seg nx h e l) (hEq : ∀ x ∈ l, nx' x = nx x) : Seg nx' h e l := by
  induction l generalizing h with
  | nil => exact hs
  | cons x r ih =>
    refine ⟨hs.1, ?_⟩
    rw [hEq x (List.mem_cons_self ..)]
    exact ih hs.2 (fun y hy => hEq y (List.mem_cons_of_mem _ hy))

/-- A segment of `A ++ B` is a segment of `A` to `B`'s first code and one of `B`. -/
theorem seg_append {nx : SchedContextId → UInt64} {h e : UInt64} {A B : List SchedContextId} :
    Seg nx h e (A ++ B) ↔ Seg nx h (firstCode e B) A ∧ Seg nx (firstCode e B) e B := by
  induction A generalizing h with
  | nil =>
    simp only [List.nil_append, seg_nil]
    constructor
    · intro hs; exact ⟨hs.head_eq, hs.head_eq ▸ hs⟩
    · rintro ⟨rfl, hs⟩; exact hs
  | cons x r ih =>
    simp only [List.cons_append, seg_cons]
    rw [ih]
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

/-- A member's link names the code of its successor. -/
theorem Seg.next_eq {nx : SchedContextId → UInt64} {h e : UInt64} {A B : List SchedContextId}
    {x : SchedContextId} (hs : Seg nx h e (A ++ x :: B)) : nx x = firstCode e B := by
  have := (seg_append.mp hs).2
  exact this.2.head_eq

/-- A chain of `A ++ B` holds a chain of `B` from `B`'s first code: dropping a
prefix is moving the head. -/
theorem Chain.drop {nx : SchedContextId → UInt64} {h : UInt64} {A B : List SchedContextId}
    (hc : Chain nx h (A ++ B)) : Chain nx (firstCode 0 B) B :=
  (seg_append.mp hc).2

/-- **Retargeting a segment's end**: rewriting only the last member's link to
`e'` (and keeping every other member's) makes a segment to `e'`. -/
theorem Seg.retarget {nx nx' : SchedContextId → UInt64} {h e e' : UInt64} {A : List SchedContextId}
    (hs : Seg nx h e A) (hnd : A.Nodup)
    (hMid : ∀ x ∈ A, A.getLast? ≠ some x → nx' x = nx x)
    (hLast : ∀ z, A.getLast? = some z → nx' z = e') :
    Seg nx' (firstCode e' A) e' A := by
  induction A generalizing h with
  | nil => rfl
  | cons x r ih =>
    cases r with
    | nil =>
      refine ⟨rfl, ?_⟩
      exact hLast x rfl
    | cons y r' =>
      have hx : x ∉ y :: r' := (List.nodup_cons.mp hnd).1
      have hLx : (x :: y :: r').getLast? ≠ some x := by
        intro hl
        rw [List.getLast?_cons_cons] at hl
        exact hx (List.mem_of_getLast? hl)
      refine ⟨rfl, ?_⟩
      rw [hMid x (List.mem_cons_self ..) hLx]
      have hs2 := hs.2
      have hy : nx x = code y := hs2.1
      rw [hy]
      have := ih (h := nx x) hs2 (List.nodup_cons.mp hnd).2
        (fun z hz hzl => hMid z (List.mem_cons_of_mem _ hz) (by
          rw [List.getLast?_cons_cons]; exact hzl))
        (fun z hz => hLast z (by rw [List.getLast?_cons_cons]; exact hz))
      exact this

theorem lastCode_eq_getLast? (e : UInt64) (A : List SchedContextId) :
    lastCode e A = match A.getLast? with | some z => code z | none => e := by
  induction A generalizing e with
  | nil => rfl
  | cons x r ih =>
    rw [lastCode_cons, ih]
    cases r with
    | nil => rfl
    | cons y r' =>
      rw [List.getLast?_cons_cons]
      cases hl : (y :: r').getLast? with
      | none => simp at hl
      | some z => rfl

theorem lastCode_zero_eq_zero_iff {A : List SchedContextId} (h0 : ∀ x ∈ A, x.val ≠ 0) :
    lastCode 0 A = 0 ↔ A = [] := by
  rw [lastCode_eq_getLast?]
  cases h : A.getLast? with
  | none => simp only [List.getLast?_eq_none_iff] at h; simp [h]
  | some z =>
    simp only [code_ne_zero (h0 z (List.mem_of_getLast? h)), false_iff]
    intro hA; subst hA; cases h

/-- On a nonempty list `firstCode` does not read its default. -/
theorem firstCode_of_ne_nil {A : List SchedContextId} (h : A ≠ []) (a b : UInt64) :
    firstCode a A = firstCode b A := by
  cases A with
  | nil => exact absurd rfl h
  | cons x r => rfl

/-- **Placing `y` between `A` and `B`**: `y` names `B`'s first code, `A`'s last
member names `y`, every other member keeps its link, and the head moves to `y`
exactly when `A` is empty. -/
theorem chain_insert {nx nx' : SchedContextId → UInt64} {h : UInt64} {A B : List SchedContextId}
    {y : SchedContextId} (hc : Chain nx h (A ++ B)) (hnd : (A ++ B).Nodup)
    (hMid : ∀ x ∈ A ++ B, A.getLast? ≠ some x → nx' x = nx x)
    (hLast : ∀ z, A.getLast? = some z → nx' z = code y)
    (hY : nx' y = firstCode 0 B) :
    Chain nx' (firstCode (code y) A) (A ++ y :: B) := by
  obtain ⟨hA, hB⟩ := seg_append.mp hc
  have hndA : A.Nodup := (List.nodup_append.mp hnd).1
  have hDisj : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb => (List.nodup_append.mp hnd).2.2 a ha b hb
  refine seg_append.mpr ⟨?_, ?_⟩
  · exact hA.retarget hndA (fun x hx hxl => hMid x (List.mem_append_left _ hx) hxl) hLast
  · refine ⟨rfl, ?_⟩
    rw [hY]
    refine hB.congr fun x hx => hMid x (List.mem_append_right _ hx) ?_
    intro hl
    exact hDisj x (List.mem_of_getLast? hl) x hx rfl

/-- **Unlinking `x` from `A ++ x :: B`**: `A`'s last member takes over `x`'s
link, every other member keeps its own, and the head moves past `x` exactly
when `A` is empty. -/
theorem chain_unlink {nx nx' : SchedContextId → UInt64} {h : UInt64} {A B : List SchedContextId}
    {x : SchedContextId} (hc : Chain nx h (A ++ x :: B)) (hnd : (A ++ x :: B).Nodup)
    (hMid : ∀ z ∈ A ++ B, A.getLast? ≠ some z → nx' z = nx z)
    (hLast : ∀ z, A.getLast? = some z → nx' z = firstCode 0 B) :
    Chain nx' (firstCode (firstCode 0 B) A) (A ++ B) := by
  obtain ⟨hA, hXB⟩ := seg_append.mp hc
  have hB : Chain nx (nx x) B := hXB.2
  have hnx : nx x = firstCode 0 B := hB.head_eq
  rw [hnx] at hB
  have hndA : A.Nodup := (List.nodup_append.mp hnd).1
  have hDisj : ∀ a ∈ A, ∀ b ∈ x :: B, a ≠ b :=
    fun a ha b hb => (List.nodup_append.mp hnd).2.2 a ha b hb
  refine seg_append.mpr ⟨?_, ?_⟩
  · exact hA.retarget hndA (fun z hz hzl => hMid z (List.mem_append_left _ hz) hzl) hLast
  · refine hB.congr fun z hz => hMid z (List.mem_append_right _ hz) ?_
    intro hl
    exact hDisj z (List.mem_of_getLast? hl) z (List.mem_cons_of_mem _ hz) rfl

/-! ## Walks

Each walk reads from a head code along `nx`, at most `fuel` steps; the release
queue's count is the fuel, and with at least as much fuel as the chain has
members each walk reads the chain's list. -/

/-- The contexts read from code `h` forward along `nx`, at most `fuel` of them. -/
def walk (nx : SchedContextId → UInt64) : Nat → UInt64 → List SchedContextId
  | 0, _ => []
  | f + 1, h => if h = 0 then [] else decode h :: walk nx f (nx (decode h))

theorem Chain.walk_eq {nx : SchedContextId → UInt64} {h : UInt64} {l : List SchedContextId}
    (hc : Chain nx h l) (h0 : ∀ x ∈ l, x.val ≠ 0) {f : Nat} (hf : l.length ≤ f) :
    walk nx f h = l := by
  induction l generalizing h f with
  | nil =>
    cases f with
    | zero => rfl
    | succ f => simp [walk, show h = 0 from hc]
  | cons x r ih =>
    cases f with
    | zero => simp at hf
    | succ f =>
      obtain ⟨rfl, hr⟩ := hc
      simp only [walk, code_ne_zero (h0 x (List.mem_cons_self ..)), ite_false, decode_code]
      rw [ih hr (fun y hy => h0 y (List.mem_cons_of_mem _ hy)) (by simpa using hf)]

/-- The code of the member after which a context released at `t` is placed:
the last member, read from `h`, released no later than `t` (`p` when there is
none) — the place `ReplenishQueue.insertSorted` puts the entry. -/
def predBefore (nx : SchedContextId → UInt64) (tm : SchedContextId → UInt64) (t : UInt64) :
    Nat → UInt64 → UInt64 → UInt64
  | 0, p, _ => p
  | f + 1, p, h =>
    if h = 0 then p
    else if t < tm (decode h) then p else predBefore nx tm t f h (nx (decode h))

theorem Chain.predBefore_eq {nx : SchedContextId → UInt64} {h : UInt64} {l : List SchedContextId}
    (hc : Chain nx h l) (h0 : ∀ x ∈ l, x.val ≠ 0) (tm : SchedContextId → UInt64) (t : UInt64) {f : Nat}
    (hf : l.length ≤ f) (p : UInt64) :
    predBefore nx tm t f p h = lastCode p (l.takeWhile fun x => !decide (t < tm x)) := by
  induction l generalizing h f p with
  | nil =>
    cases f with
    | zero => rfl
    | succ f => simp [predBefore, show h = 0 from hc]
  | cons x r ih =>
    cases f with
    | zero => simp at hf
    | succ f =>
      obtain ⟨rfl, hr⟩ := hc
      simp only [predBefore, code_ne_zero (h0 x (List.mem_cons_self ..)), ite_false, decode_code,
        List.takeWhile_cons]
      by_cases ht : t < tm x
      · simp [ht]
      · simp only [ht, ite_false, decide_false, Bool.not_false]
        exact ih hr (fun y hy => h0 y (List.mem_cons_of_mem _ hy)) (by simpa using hf) _

/-! ## The previous links -/

/-- **The previous links agree with `l`**: every member after the first names
the one before it.  The first member's word is not read. -/
def Back (pv : SchedContextId → UInt64) : List SchedContextId → Prop
  | x :: y :: r => pv y = code x ∧ Back pv (y :: r)
  | _ => True

/-- The previous links of `A ++ B` are `A`'s, `B`'s, and the one across. -/
theorem back_append {pv : SchedContextId → UInt64} {A B : List SchedContextId} :
    Back pv (A ++ B) ↔ Back pv A ∧ Back pv B ∧
      ∀ a, A.getLast? = some a → ∀ b, B.head? = some b → pv b = code a := by
  induction A with
  | nil => simp [Back]
  | cons x r ih =>
    cases r with
    | nil =>
      cases B with
      | nil => simp [Back]
      | cons y t => simp [Back, and_comm]
    | cons z t =>
      simp only [List.cons_append, Back] at ih ⊢
      rw [ih, List.getLast?_cons_cons, and_assoc]

/-- `Back` reads `pv` only at the members after the first. -/
theorem Back.congr {pv pv' : SchedContextId → UInt64} {l : List SchedContextId}
    (h : Back pv l) (hEq : ∀ x ∈ l.tail, pv' x = pv x) : Back pv' l := by
  induction l with
  | nil => trivial
  | cons x r ih =>
    cases r with
    | nil => trivial
    | cons y t =>
      refine ⟨(hEq y (List.mem_cons_self ..)).trans h.1, ih h.2 fun z hz => ?_⟩
      exact hEq z (List.mem_cons_of_mem _ hz)

/-- A member after the first names the member before it. -/
theorem Back.prev_eq {pv : SchedContextId → UInt64} {A B : List SchedContextId}
    {s : SchedContextId} (h : Back pv (A ++ s :: B)) (hA : A ≠ []) : pv s = lastCode 0 A := by
  rw [lastCode_eq_getLast?]
  cases hl : A.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hl) hA
  | some a => exact (back_append.mp h).2.2 a hl s rfl

/-- **Unlinking `x`**: the member after it names the member before it. -/
theorem Back.unlink {pv pv' : SchedContextId → UInt64} {A B : List SchedContextId}
    {x : SchedContextId} (h : Back pv (A ++ x :: B)) (hnd : (A ++ B).Nodup)
    (hEq : ∀ z ∈ A ++ B, B.head? ≠ some z → pv' z = pv z)
    (hHd : ∀ z, B.head? = some z → pv' z = lastCode 0 A) : Back pv' (A ++ B) := by
  obtain ⟨hA, hXB, -⟩ := back_append.mp h
  have hB : Back pv B := (back_append (A := [x]).mp hXB).2.1
  have hd : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb => (List.nodup_append.mp hnd).2.2 a ha b hb
  refine back_append.mpr ⟨hA.congr fun z hz => ?_, hB.congr fun z hz => ?_, fun a ha b hb => ?_⟩
  · have hzA := List.mem_of_mem_tail hz
    exact hEq z (List.mem_append_left _ hzA) fun e => hd z hzA z (List.mem_of_head? e) rfl
  · refine hEq z (List.mem_append_right _ (List.mem_of_mem_tail hz)) fun e => ?_
    have hndB := (List.nodup_append.mp hnd).2.1
    cases B with
    | nil => cases e
    | cons b t =>
      cases Option.some.inj e
      exact (List.nodup_cons.mp hndB).1 hz
  · rw [hHd b hb, lastCode_eq_getLast?, ha]

/-- **Placing `y` between `A` and `B`**: `y` names `A`'s last member and `B`'s
first names `y`. -/
theorem Back.insert {pv pv' : SchedContextId → UInt64} {A B : List SchedContextId}
    {y : SchedContextId} (h : Back pv (A ++ B)) (hnd : (A ++ B).Nodup)
    (hEq : ∀ z ∈ A ++ B, B.head? ≠ some z → pv' z = pv z)
    (hHd : ∀ z, B.head? = some z → pv' z = code y)
    (hY : pv' y = lastCode 0 A) : Back pv' (A ++ y :: B) := by
  obtain ⟨hA, hB, -⟩ := back_append.mp h
  have hd : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb => (List.nodup_append.mp hnd).2.2 a ha b hb
  have hB' : Back pv' B := hB.congr fun z hz => by
    refine hEq z (List.mem_append_right _ (List.mem_of_mem_tail hz)) fun e => ?_
    have hndB := (List.nodup_append.mp hnd).2.1
    cases B with
    | nil => cases e
    | cons b t =>
      cases Option.some.inj e
      exact (List.nodup_cons.mp hndB).1 hz
  refine back_append.mpr ⟨hA.congr fun z hz => ?_, ?_, fun a ha b hb => ?_⟩
  · have hzA := List.mem_of_mem_tail hz
    exact hEq z (List.mem_append_left _ hzA) fun e => hd z hzA z (List.mem_of_head? e) rfl
  · exact back_append (A := [y]).mpr ⟨trivial, hB', fun a ha b hb => by
      cases Option.some.inj ha; exact hHd b hb⟩
  · cases Option.some.inj hb
    rw [hY, lastCode_eq_getLast?, ha]

end SeLe4n.Kernel.ReleaseChain
