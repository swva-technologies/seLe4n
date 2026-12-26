-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Scheduler.LinkedQueue
import SeLe4n.Kernel.IPC.WaitRing.Ring

/-!
# A ready queue as a ring through its threads

WS-WQ WQ3.1: each ready queue closes into a ring, as the wait queues do
(`WaitRing.Ring`): its last thread links forward to its first, and its first
back to its last.  The core's table then keeps one word per queue, the first
thread's id, and finds the last one as the first one's predecessor, so an
enqueue at the back, an enqueue at the front and a removal from anywhere each
write a few links and at most the queue's first word.  A list `l` *is* the
queue a pair of link functions and a first word describe (`IsRing`), and the
edits the run queue makes are the ring edits of `WaitRing.Ring`, read through
the threads' ids.
-/

namespace SeLe4n.Kernel.LinkedQueue

open SeLe4n
open SeLe4n.Kernel.WaitRing (Ring Chain upd)

/-- A link function on threads, read on the words that name them. -/
@[reducible] noncomputable def onWords (f : ThreadId → UInt64) : UInt64 → UInt64 := fun w => f (decode w)

/-- The first word of `l`: its first thread's id, `0` when `l` is empty. -/
noncomputable def headCode (l : List ThreadId) : UInt64 := (l.head?.map code).getD 0

@[simp] theorem headCode_nil : headCode [] = 0 := rfl
@[simp] theorem headCode_cons (x : ThreadId) (l : List ThreadId) :
    headCode (x :: l) = code x := rfl

/-- WS-WQ WQ3.3: a thread a queue link can name: not the reserved id, and with a
code that fits the packed 32-bit link the run queue shares with the wait
queues (`TCB.runPrevCode`). -/
def Linkable (x : ThreadId) : Prop := x.val ≠ 0 ∧ (code x).toNat < 2 ^ 32

/-- **The links and the first word describe `l` as a ring**: the word names
`l`'s first thread (`0` for the empty queue), the members' forward and backward
links close a ring in `l`'s order, and every member is a thread a link can name
(`Linkable`). -/
def IsRing (nx pv : ThreadId → UInt64) (head : UInt64) (l : List ThreadId) : Prop :=
  head = headCode l ∧ Ring (onWords nx) (onWords pv) (l.map code) ∧ ∀ x ∈ l, Linkable x

theorem IsRing.ne_zero {nx pv : ThreadId → UInt64} {head : UInt64} {l : List ThreadId}
    (h : IsRing nx pv head l) {x : ThreadId} (hx : x ∈ l) : x.val ≠ 0 := (h.2.2 x hx).1

/-- A member's code fits a packed 32-bit link. -/
theorem IsRing.fits {nx pv : ThreadId → UInt64} {head : UInt64} {l : List ThreadId}
    (h : IsRing nx pv head l) {x : ThreadId} (hx : x ∈ l) : (code x).toNat < 2 ^ 32 :=
  (h.2.2 x hx).2

theorem isRing_nil (nx pv : ThreadId → UInt64) : IsRing nx pv 0 [] :=
  ⟨rfl, ⟨trivial, fun h => absurd rfl h⟩, fun _ h => by cases h⟩

theorem mem_map_code {l : List ThreadId} {x : ThreadId} : code x ∈ l.map code ↔ x ∈ l := by
  constructor
  · intro h
    obtain ⟨y, hy, e⟩ := List.mem_map.mp h
    exact code_inj e ▸ hy
  · exact List.mem_map_of_mem

theorem nodup_map_code {l : List ThreadId} (h : l.Nodup) : (l.map code).Nodup :=
  List.Pairwise.map _ (fun _ _ hab e => hab (code_inj e)) h

/-- A ring reads its links only at its members. -/
theorem ring_congr {nx pv nx' pv' : UInt64 → UInt64} {l : List UInt64}
    (hn : ∀ x ∈ l, nx' x = nx x) (hp : ∀ x ∈ l, pv' x = pv x) (h : Ring nx pv l) :
    Ring nx' pv' l := by
  refine ⟨WaitRing.chain_frame l h.1 (fun x hx => hn x (List.dropLast_subset _ hx))
    (fun x hx => hp x (List.mem_of_mem_tail hx)), fun hne => ?_⟩
  rw [hn _ (List.getLast_mem hne), hp _ (List.head_mem hne)]
  exact h.2 hne

theorem isRing_congr {nx pv nx' pv' : ThreadId → UInt64} {head : UInt64} {l : List ThreadId}
    (hn : ∀ x ∈ l, nx' x = nx x) (hp : ∀ x ∈ l, pv' x = pv x) (h : IsRing nx pv head l) :
    IsRing nx' pv' head l := by
  refine ⟨h.1, ring_congr (fun w hw => ?_) (fun w hw => ?_) h.2.1, h.2.2⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw; exact hn y hy
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw; exact hp y hy

/-- The first word is `0` exactly for the empty queue. -/
theorem IsRing.head_eq_zero_iff {nx pv : ThreadId → UInt64} {head : UInt64} {l : List ThreadId}
    (h : IsRing nx pv head l) : head = 0 ↔ l = [] := by
  rw [h.1]
  cases l with
  | nil => simp
  | cons x r => simp only [headCode_cons, reduceCtorEq, iff_false]; exact code_ne_zero (h.ne_zero (by simp))

/-- The first member's links in a ring: forward to the second member (itself
when alone), backward to the last. -/
theorem ring_head_links {nx pv : UInt64 → UInt64} {x : UInt64} {r : List UInt64}
    (h : Ring nx pv (x :: r)) :
    nx x = (r ++ [x]).head (by simp) ∧ pv x = (x :: r).getLast (by simp) := by
  obtain ⟨hc, hcl⟩ := h
  obtain ⟨-, hl2⟩ := hcl (by simp)
  refine ⟨?_, by simpa using hl2⟩
  cases r with
  | nil => have := (hcl (by simp)).1; simpa using this
  | cons b r => exact hc.1

/-- Every member's links name members. -/
theorem ring_links_mem {nx pv : UInt64 → UInt64} {l : List UInt64} (h : Ring nx pv l)
    {x : UInt64} (hx : x ∈ l) : nx x ∈ l ∧ pv x ∈ l := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
  have h' := WaitRing.ring_rotate A (x :: B) h
  obtain ⟨hn, hp⟩ := ring_head_links (r := B ++ A) (by simpa using h')
  have hsub : ∀ y, y ∈ x :: (B ++ A) → y ∈ A ++ x :: B := by
    intro y hy
    simp only [List.mem_cons, List.mem_append] at hy ⊢
    rcases hy with e | e | e
    · exact .inr (.inl e)
    · exact .inr (.inr e)
    · exact .inl e
  refine ⟨hsub _ ?_, hsub _ ?_⟩
  · rw [hn]
    have := List.head_mem (l := B ++ A ++ [x]) (by simp)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    rcases this with (e | e) | e
    · exact .inr (.inl e)
    · exact .inr (.inr e)
    · exact .inl e
  · rw [hp]; exact List.getLast_mem _

/-- A member's forward link names a member of the ring. -/
theorem IsRing.next_mem {nx pv : ThreadId → UInt64} {head : UInt64} {l : List ThreadId}
    (h : IsRing nx pv head l) {x : ThreadId} (hx : x ∈ l) :
    ∃ y ∈ l, nx x = code y := by
  have := (ring_links_mem h.2.1 (mem_map_code.mpr hx)).1
  obtain ⟨y, hy, e⟩ := List.mem_map.mp this
  exact ⟨y, hy, e.symm⟩

/-- ...and so does its backward link. -/
theorem IsRing.prev_mem {nx pv : ThreadId → UInt64} {head : UInt64} {l : List ThreadId}
    (h : IsRing nx pv head l) {x : ThreadId} (hx : x ∈ l) :
    ∃ y ∈ l, pv x = code y := by
  have := (ring_links_mem h.2.1 (mem_map_code.mpr hx)).2
  obtain ⟨y, hy, e⟩ := List.mem_map.mp this
  exact ⟨y, hy, e.symm⟩

/-! ## The edits -/

/-- **Joining a ring between its last and its first member** — the link writes
of an enqueue at the back and of one at the front alike: the newcomer points
forward at the first member and back at the last (at itself when the ring was
empty), the last member points forward at it and the first back at it.  Read
from the old first word it is the queue `l ++ [t]`; read from the newcomer it
is `t :: l`. -/
theorem isRing_splice {nx pv nx' pv' : ThreadId → UInt64} {head : UInt64} {l : List ThreadId}
    {t : ThreadId} (h : IsRing nx pv head l) (hnd : l.Nodup) (hnot : t ∉ l) (h0 : Linkable t)
    (hnt : nx' t = if head = 0 then code t else head)
    (hpt : pv' t = if head = 0 then code t else pv (decode head))
    (hno : ∀ y ∈ l, nx' y = if head ≠ 0 ∧ code y = pv (decode head) then code t else nx y)
    (hpo : ∀ y ∈ l, pv' y = if code y = head then code t else pv y) :
    IsRing nx' pv' (if head = 0 then code t else head) (l ++ [t]) ∧
      IsRing nx' pv' (code t) (t :: l) := by
  have hz : ∀ y ∈ t :: l, Linkable y := by
    intro y hy
    rcases List.mem_cons.mp hy with e | e
    · exact e ▸ h0
    · exact h.2.2 y e
  cases l with
  | nil =>
    rw [h.1, headCode_nil, ite_eq_left rfl] at hnt hpt ⊢
    have hr : Ring (onWords nx') (onWords pv') [code t] :=
      ⟨trivial, fun _ => by simp only [List.getLast_singleton, List.head_cons, onWords, decode_code, hnt, hpt, and_self]⟩
    exact ⟨⟨rfl, hr, fun y hy => hz y (by simpa using hy)⟩, ⟨rfl, hr, hz⟩⟩
  | cons b r =>
    have hb : head = code b := h.1
    have hb0 : head ≠ 0 := hb ▸ code_ne_zero (h.ne_zero (by simp))
    rw [ite_eq_right hb0] at hnt hpt ⊢
    have hb0' : code b ≠ 0 := hb ▸ hb0
    simp only [hb, decode_code, ne_eq, hb0', not_false_eq_true, true_and] at hnt hpt hno hpo
    have hnot' : code t ∉ (b :: r).map code := fun e => hnot (mem_map_code.mp e)
    have hndw := nodup_map_code hnd
    have htb : code t ≠ code b := fun e => hnot (code_inj e ▸ by simp)
    have hN : ∀ w ∈ (t :: b :: r).map code,
        onWords nx' w = upd (upd (onWords nx) (onWords pv (code b)) (code t)) (code t) (code b) w := by
      intro w hw
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
      rcases List.mem_cons.mp hy with e | e
      · subst e; simp [onWords, upd, hnt]
      · have hyt : code y ≠ code t := fun c => hnot (code_inj c ▸ e)
        simp only [onWords, upd, decode_code, hyt, ite_false, hno y e]
        exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
    have hP : ∀ w ∈ (t :: b :: r).map code,
        onWords pv' w = upd (upd (onWords pv) (code b) (code t)) (code t) (onWords pv (code b)) w := by
      intro w hw
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
      rcases List.mem_cons.mp hy with e | e
      · subst e; simp [onWords, upd, hpt]
      · have hyt : code y ≠ code t := fun c => hnot (code_inj c ▸ e)
        simp only [onWords, upd, decode_code, hyt, ite_false, hpo y e]
    have hR1 := WaitRing.ring_append hnot' hndw h.2.1
    have hR2 := WaitRing.ring_insertBeforeHead hnot' hndw h.2.1
    refine ⟨⟨by simp [hb], ring_congr (fun w hw => hN w ?_) (fun w hw => hP w ?_) (by simpa using hR1),
      fun y hy => hz y ?_⟩, ⟨rfl, ring_congr hN hP (by simpa using hR2), hz⟩⟩
    · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hw ⊢
      rcases hw with (e | e) | e
      · exact .inr (.inl e)
      · exact .inr (.inr e)
      · exact .inl e
    · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hw ⊢
      rcases hw with (e | e) | e
      · exact .inr (.inl e)
      · exact .inr (.inr e)
      · exact .inl e
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
      rcases hy with (e | e) | e
      · exact .inr (.inl e)
      · exact .inr (.inr e)
      · exact .inl e

/-- A member's forward link, read from the ring rotated to start at it: the
next member, itself when it is alone. -/
theorem ring_next_of_mid {nx pv : UInt64 → UInt64} {A B : List UInt64} {t : UInt64}
    (h : Ring nx pv (A ++ t :: B)) :
    nx t = (B ++ A ++ [t]).head (by simp) ∧ pv t = (t :: (B ++ A)).getLast (by simp) := by
  have h' := WaitRing.ring_rotate A (t :: B) h
  simpa using ring_head_links (r := B ++ A) (by simpa using h')

/-- **Leaving a ring**: the member before takes over the forward link and the
member after the backward one; the queue's first word passes to the next member
when the leaver held it, and becomes `0` when the leaver was alone. -/
theorem isRing_unlink {nx pv nx' pv' : ThreadId → UInt64} {head : UInt64}
    {A B : List ThreadId} {t : ThreadId}
    (h : IsRing nx pv head (A ++ t :: B)) (hnd : (A ++ t :: B).Nodup)
    (hno : ∀ y ∈ A ++ B, nx' y = if code y = pv t then nx t else nx y)
    (hpo : ∀ y ∈ A ++ B, pv' y = if code y = nx t then pv t else pv y) :
    (nx t = code t ↔ A ++ B = []) ∧
    IsRing nx' pv' (if nx t = code t then 0 else if head = code t then nx t else head) (A ++ B) := by
  have hw : (A ++ t :: B).map code = A.map code ++ code t :: B.map code := by simp
  have hR := h.2.1
  rw [hw] at hR
  obtain ⟨hN, -⟩ := ring_next_of_mid hR
  have hndw := nodup_map_code hnd
  rw [hw] at hndw
  have htAB : t ∉ A ++ B := by
    intro hm
    obtain ⟨hA, hB, hAB⟩ := List.nodup_append.mp hnd
    rcases List.mem_append.mp hm with e | e
    · exact hAB t e t (by simp) rfl
    · exact (List.nodup_cons.mp hB).1 e
  have hz : ∀ y ∈ A ++ B, Linkable y := fun y hy => h.2.2 y (by
    rcases List.mem_append.mp hy with e | e
    · exact List.mem_append_left _ e
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ e))
  by_cases hE : A ++ B = []
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hE
    have hs : nx t = code t := by simpa [onWords] using hN
    refine ⟨⟨fun _ => rfl, fun _ => hs⟩, ?_⟩
    rw [ite_eq_left hs]
    exact isRing_nil _ _
  · have hne : B.map code ++ A.map code ≠ [] := by
      intro e
      obtain ⟨e1, e2⟩ := List.append_eq_nil_iff.mp e
      exact hE (by simp_all)
    have hNx : onWords nx (code t) = (B.map code ++ A.map code).head hne := by
      rw [hN]
      exact List.head_append_of_ne_nil hne
    have hmem : onWords nx (code t) ∈ B.map code ++ A.map code := hNx ▸ List.head_mem hne
    have hnt : nx t ≠ code t := by
      intro e
      have : code t ∈ B.map code ++ A.map code := by simpa [onWords, e] using hmem
      rw [List.mem_append, mem_map_code, mem_map_code] at this
      exact htAB (List.mem_append.mpr (this.elim .inr .inl))
    refine ⟨⟨fun e => absurd e hnt, fun e => absurd e hE⟩, ?_⟩
    rw [ite_eq_right hnt]
    have hR' := WaitRing.ring_remove (by simpa using hE) hndw hR
    refine ⟨?_, ring_congr (fun w hw => ?_) (fun w hw => ?_) (by simpa using hR'), hz⟩
    · rw [h.1]
      cases A with
      | nil =>
        simp only [List.nil_append, headCode_cons, ite_true]
        cases B with
        | nil => exact absurd rfl hE
        | cons b B' => simpa [onWords] using hNx
      | cons a A' =>
        have hat : code a ≠ code t := fun e => htAB (by rw [← code_inj e]; simp)
        simp [hat]
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
      simp only [onWords, upd, decode_code, hno y hy]
      exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
      simp only [onWords, upd, decode_code, hpo y hy]
      exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-! ## Reading a ring out -/

/-- The threads of a ring from the word `c` along the forward links, stopping
before the word `head` comes round again or at a `0`, at most `n` threads. -/
def ringWalk (nx : ThreadId → UInt64) (head : UInt64) : Nat → UInt64 → List ThreadId
  | 0, _ => []
  | n + 1, c => if c = 0 then [] else ⟨c⟩ :: (if nx ⟨c⟩ = head then [] else ringWalk nx head n (nx ⟨c⟩))

/-- Read from a member, a ring's suffix comes out whole: each member's forward
link names the next one, and the last one's names the first, where the walk
stops. -/
theorem ringWalk_suffix {nx pv : ThreadId → UInt64} {head : UInt64} {l : List ThreadId}
    (h : IsRing nx pv head l) (hnd : l.Nodup) :
    ∀ (s A : List ThreadId) (y : ThreadId) (n : Nat), l = A ++ y :: s → s.length < n →
      ringWalk nx head n (code y) = y :: s
  | s, A, y, n, hl, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hy0 : y.val ≠ 0 := h.ne_zero (by rw [hl]; simp)
    have hc0 : code y ≠ 0 := code_ne_zero hy0
    have hR := h.2.1
    rw [hl] at hR
    simp only [List.map_append, List.map_cons] at hR
    rw [ringWalk, ite_eq_right hc0]
    rw [show (⟨code y⟩ : ThreadId) = y from rfl]
    congr 1
    cases s with
    | nil =>
      -- the last member links forward to the first
      have hlast := (hR.2 (by simp)).1
      simp only [List.getLast_append, List.getLast_singleton, List.map_nil] at hlast
      have hH : head = (List.map code A ++ [code y]).head (by simp) := by
        rw [h.1, hl]; cases A <;> simp [headCode]
      rw [ite_eq_left (by simpa [onWords, hH] using hlast)]
    | cons z s' =>
      have hch := (WaitRing.chain_append _ _).mp hR.1
      have hz : nx y = code z := by
        have := hch.2.1
        simp only [List.map_cons] at this
        exact this.1
      have hzh : code z ≠ head := by
        rw [h.1, hl]
        intro e
        rw [hl] at hnd
        cases A with
        | nil =>
          simp only [List.nil_append, headCode_cons] at e
          exact (List.nodup_cons.mp hnd).1 (code_inj e ▸ by simp)
        | cons a A' =>
          simp only [List.cons_append, headCode_cons] at e
          have hza : z = a := code_inj e
          obtain ⟨-, -, hAB⟩ := List.nodup_append.mp hnd
          exact hAB a (by simp) z (by simp) hza.symm
      rw [hz, ite_eq_right hzh]
      exact ringWalk_suffix h hnd s' (A ++ [y]) z m (by rw [hl]; simp) (by simp at hn; omega)

/-- **Reading a ring from its first word** with fuel for every member gives the
queue. -/
theorem IsRing.walk_eq {nx pv : ThreadId → UInt64} {head : UInt64} {l : List ThreadId}
    (h : IsRing nx pv head l) (hnd : l.Nodup) {n : Nat} (hn : l.length ≤ n) :
    ringWalk nx head n head = l := by
  cases l with
  | nil => rw [h.1]; cases n <;> simp [ringWalk]
  | cons x r =>
    have := ringWalk_suffix h hnd r [] x n rfl (by simp at hn; omega)
    have hx : head = code x := h.1
    conv => lhs; arg 4; rw [hx]
    exact this

end SeLe4n.Kernel.LinkedQueue
