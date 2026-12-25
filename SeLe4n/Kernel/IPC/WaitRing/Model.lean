-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.WaitRing.Leaders

/-! # The queue model: one word, the walk, insert and remove

`St` is what the kernel's queues are made of, read as functions: every
thread's link pair and leader pair, its priority, and the queue's one word.
`Inv s q` says the word and the links describe the queue `q`, in priority
order.  `insert` places a waiter behind every waiter of its priority or higher
(`insert_spec`); `remove` takes a waiter out from anywhere in constant time
(`remove_spec`). -/
namespace SeLe4n.Kernel.WaitRing

theorem ring_next {nx pv : Word → Word} {l1 l2 : List Word} {c d : Word}
    (h : Ring nx pv (l1 ++ c :: d :: l2)) : nx c = d :=
  ((chain_append (nx := nx) (pv := pv) l1 (c :: d :: l2)).mp h.1).2.1.1

theorem ring_prev {nx pv : Word → Word} {l1 l2 : List Word} {b : Word} (hl : l1 ≠ [])
    (h : Ring nx pv (l1 ++ b :: l2)) : pv b = l1.getLast hl :=
  (((chain_append (nx := nx) (pv := pv) l1 (b :: l2)).mp h.1).2.2 _ b
    (List.getLast?_eq_some_getLast hl) rfl).2

theorem ring_last {nx pv : Word → Word} {l : List Word} {c : Word}
    (h : Ring nx pv (l ++ [c])) : nx c = (l ++ [c]).head (by simp) := by
  have := (h.2 (by simp)).1
  simpa using this

theorem ring_head_prev {nx pv : Word → Word} {a : Word} {r : List Word}
    (h : Ring nx pv (a :: r)) : pv a = (a :: r).getLast (by simp) :=
  (h.2 (by simp)).2

/-- Walk the leader ring from `cur`, at most `fuel` steps: the first leader
below priority `p`, or `none` once the walk comes back round to `start` or
reaches a leader with no successor (`0`, which no ring member is: the walk
never follows a link out of the ring). -/
noncomputable def walk (gn : Word → Word) (prio : Word → Nat) (p : Nat) (start : Word) : Nat → Word → Option Word
  | 0, _ => none
  | fuel + 1, cur =>
      if prio cur < p then some cur
      else if gn cur = start ∨ gn cur = 0 then none
      else walk gn prio p start fuel (gn cur)

theorem walk_spec {gn gp : Word → Word} {prio : Word → Nat} {p : Nat} {start : Word} {L : List Word}
    (hr : Ring gn gp L) (hnd : L.Nodup) (hs : L.head? = some start) (h0 : 0 ∉ L) :
    ∀ (l2 l1 : List Word) (cur : Word) (fuel : Nat), L = l1 ++ cur :: l2 → (cur :: l2).length ≤ fuel →
      walk gn prio p start fuel cur = (cur :: l2).find? (fun x => decide (prio x < p))
  | l2, l1, cur, 0, _, hf => by simp at hf
  | l2, l1, cur, fuel + 1, hL, hf => by
      unfold walk
      by_cases hc : prio cur < p
      · simp [hc]
      simp only [hc, ite_false, List.find?_cons, decide_false]
      cases l2 with
      | nil =>
          have hlast := ring_last (hL ▸ hr)
          have : gn cur = start := by
            rw [hlast]; subst hL
            cases l1 <;> simp_all
          simp [this]
      | cons d l2 =>
          have hn : gn cur = d := ring_next (hL ▸ hr)
          have hds : d ≠ start := by
            intro e; subst e
            subst hL
            cases l1 with
            | nil =>
                simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hs
                subst hs
                exact (List.nodup_cons.mp hnd).1 (by simp)
            | cons e l1 =>
                simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hs
                subst hs
                exact (List.nodup_cons.mp hnd).1 (by simp)
          have hd0 : d ≠ 0 := fun e => h0 (by rw [hL, ← e]; simp)
          rw [hn, ite_eq_right (fun h => h.elim hds hd0)]
          exact walk_spec hr hnd hs h0 l2 (l1 ++ [cur]) d fuel (by simp [hL]) (by simp at hf ⊢; omega)

/-- The threads' link words and priorities, and the queue's one word. -/
structure St where
  nx : Word → Word
  pv : Word → Word
  gn : Word → Word
  gp : Word → Word
  prio : Word → Nat
  head : Word

noncomputable def maxPrio : Nat := 256

/-- The queue `q`, highest priority first and FIFO within a priority, is what
the word and the links describe. -/
structure Inv (s : St) (q : List Word) : Prop where
  nodup : q.Nodup
  nonzero : 0 ∉ q
  head : s.head = q.headD 0
  ring : Ring s.nx s.pv q
  sorted : Sorted s.prio q
  lring : Ring s.gn s.gp (leaders s.prio q)
  bound : ∀ x ∈ q, s.prio x < maxPrio

noncomputable def spliceMain (s : St) (t b : Word) : St :=
  { s with nx := upd (upd s.nx (s.pv b) t) t b, pv := upd (upd s.pv b t) t (s.pv b) }

noncomputable def spliceLeader (s : St) (t b : Word) : St :=
  { s with gn := upd (upd s.gn (s.gp b) t) t b, gp := upd (upd s.gp b t) t (s.gp b) }

/-- Enqueue `t` behind every waiter of its priority or higher. -/
noncomputable def insert (s : St) (t : Word) : St :=
  if s.head = 0 then
    { s with nx := upd s.nx t t, pv := upd s.pv t t, gn := upd s.gn t t, gp := upd s.gp t t,
             head := t }
  else
    match walk s.gn s.prio (s.prio t) s.head maxPrio s.head with
    | some b =>
        if b = s.head then { spliceLeader (spliceMain s t b) t b with head := t }
        else if s.prio (s.pv b) = s.prio t then spliceMain s t b
        else spliceLeader (spliceMain s t b) t b
    | none =>
        if s.prio (s.pv s.head) = s.prio t then spliceMain s t s.head
        else spliceLeader (spliceMain s t s.head) t s.head

theorem sorted_insert {prio : Word → Nat} {l1 l2 : List Word} {t : Word}
    (hs : Sorted prio (l1 ++ l2)) (h1 : ∀ x ∈ l1, ¬ prio x < prio t) (h2 : ∀ x ∈ l2, prio x < prio t) :
    Sorted prio (l1 ++ t :: l2) := by
  unfold Sorted at *
  rw [List.pairwise_append] at hs ⊢
  obtain ⟨hpre, hpost, hx⟩ := hs
  refine ⟨hpre, List.pairwise_cons.mpr ⟨fun x hx => Nat.le_of_lt (h2 x hx), hpost⟩, ?_⟩
  intro a ha b hb
  simp only [List.mem_cons] at hb
  rcases hb with rfl | hb
  · exact Nat.le_of_not_lt (h1 a ha)
  · exact hx a ha b hb

theorem nodup_leaders {prio : Word → Nat} {q : List Word} (h : q.Nodup) : (leaders prio q).Nodup :=
  h.sublist (leaders_sublist q)

theorem not_mem_leaders {prio : Word → Nat} {q : List Word} {t : Word} (h : t ∉ q) :
    t ∉ leaders prio q := fun hm => h ((leaders_sublist q).subset hm)


@[simp] theorem spliceMain_prio (s : St) (t b : Word) : (spliceMain s t b).prio = s.prio := rfl
@[simp] theorem spliceMain_gn (s : St) (t b : Word) : (spliceMain s t b).gn = s.gn := rfl
@[simp] theorem spliceMain_gp (s : St) (t b : Word) : (spliceMain s t b).gp = s.gp := rfl
@[simp] theorem spliceMain_head (s : St) (t b : Word) : (spliceMain s t b).head = s.head := rfl
@[simp] theorem spliceLeader_prio (s : St) (t b : Word) : (spliceLeader s t b).prio = s.prio := rfl
@[simp] theorem spliceLeader_nx (s : St) (t b : Word) : (spliceLeader s t b).nx = s.nx := rfl
@[simp] theorem spliceLeader_pv (s : St) (t b : Word) : (spliceLeader s t b).pv = s.pv := rfl
@[simp] theorem spliceLeader_head (s : St) (t b : Word) : (spliceLeader s t b).head = s.head := rfl

theorem leaders_cons_cons_ne {prio : Word → Nat} {t b : Word} {l : List Word} (h : prio b ≠ prio t) :
    leaders prio (t :: b :: l) = t :: leaders prio (b :: l) := by
  simp [leaders, leadersFrom_cons, h]

theorem leaders_join_run {prio : Word → Nat} {l1 m : List Word} {t : Word} (hl : l1 ≠ [])
    (h : prio (l1.getLast hl) = prio t) :
    leaders prio (l1 ++ t :: m) = leaders prio (l1 ++ m) := by
  rw [leaders_append_of_ne_nil _ _ hl, leaders_append_of_ne_nil _ _ hl, leadersFrom_cons, h]
  simp only [ite_true]

theorem leaders_new_run {prio : Word → Nat} {l1 l2 : List Word} {t b : Word} (hl : l1 ≠ [])
    (h1 : prio t ≠ prio (l1.getLast hl)) (h2 : prio b ≠ prio t) (h3 : prio b ≠ prio (l1.getLast hl)) :
    leaders prio (l1 ++ t :: b :: l2) = leaders prio l1 ++ t :: b :: leadersFrom prio (prio b) l2 ∧
      leaders prio (l1 ++ b :: l2) = leaders prio l1 ++ b :: leadersFrom prio (prio b) l2 := by
  rw [leaders_append_of_ne_nil _ _ hl, leaders_append_of_ne_nil _ _ hl]
  simp [leadersFrom_cons, h1, h2, h3]

theorem leaders_snoc {prio : Word → Nat} {q : List Word} {t : Word} (hq : q ≠ []) :
    leaders prio (q ++ [t]) =
      if prio t = prio (q.getLast hq) then leaders prio q else leaders prio q ++ [t] := by
  rw [leaders_append_of_ne_nil _ _ hq, leadersFrom_cons]
  split <;> simp [leadersFrom]

theorem insert_spec (s : St) (q : List Word) (t : Word) (hi : Inv s q) (ht : t ∉ q) (ht0 : t ≠ 0)
    (htb : s.prio t < maxPrio) :
    ∃ l1 l2, q = l1 ++ l2 ∧ (∀ x ∈ l1, ¬ s.prio x < s.prio t) ∧ (∀ x ∈ l2, s.prio x < s.prio t) ∧
      Inv (insert s t) (l1 ++ t :: l2) := by
  obtain ⟨hnd, hnz, hhead, hring, hsort, hlring, hbound⟩ := hi
  have hnd' : ∀ l1 l2, q = l1 ++ l2 → (l1 ++ t :: l2).Nodup := by
    intro l1 l2 e; subst e
    rw [List.nodup_append] at hnd ⊢
    refine ⟨hnd.1, List.nodup_cons.mpr ⟨fun h => ht (by simp [h]), hnd.2.1⟩, ?_⟩
    intro a ha b hb; simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · intro e; subst e; exact ht (by simp [ha])
    · exact hnd.2.2 a ha b hb
  have hnz' : ∀ l1 l2, q = l1 ++ l2 → 0 ∉ l1 ++ t :: l2 := by
    intro l1 l2 e; subst e; simp only [List.mem_append, List.mem_cons, not_or] at hnz ⊢
    exact ⟨hnz.1, Ne.symm ht0, hnz.2⟩
  have hbd' : ∀ l1 l2, q = l1 ++ l2 → ∀ x ∈ l1 ++ t :: l2, s.prio x < maxPrio := by
    intro l1 l2 e x hx; subst e; simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact hbound x (by simp [hx])
    · exact htb
    · exact hbound x (by simp [hx])
  cases q with
  | nil =>
      refine ⟨[], [], rfl, by simp, by simp, ?_⟩
      have h0 : s.head = 0 := by simpa using hhead
      simp only [insert, h0, ite_true]
      exact ⟨by simp, by simp [Ne.symm ht0], rfl, ring_singleton _ _ _, List.pairwise_singleton _ _,
        by simpa [leaders, leadersFrom] using ring_singleton s.gn s.gp t, by simpa using htb⟩
  | cons a r =>
  have ha : s.head = a := by simpa using hhead
  have ha0 : a ≠ 0 := fun e => hnz (by simp [e])
  have hL : (leaders s.prio (a :: r)).head? = some a := rfl
  have hlen : (leaders s.prio (a :: r)).length ≤ maxPrio := leaders_length_le _ _ hsort hbound
  have hw : walk s.gn s.prio (s.prio t) s.head maxPrio s.head =
      (a :: r).find? (fun x => decide (s.prio x < s.prio t)) := by
    rw [ha, ← find_leaders]
    obtain ⟨rest, hrest⟩ : ∃ rest, leaders s.prio (a :: r) = a :: rest := ⟨_, rfl⟩
    rw [hrest]
    exact walk_spec (hrest ▸ hlring) (hrest ▸ nodup_leaders hnd) (by simp)
      (fun hm => hnz ((leaders_sublist _).subset (hrest ▸ hm))) rest [] a maxPrio
      (by simp) (hrest ▸ hlen)
  have hne : s.head ≠ 0 := ha ▸ ha0
  cases hf : (a :: r).find? (fun x => decide (s.prio x < s.prio t)) with
  | some b =>
    obtain ⟨hPb, l1, l2, hq, hl1⟩ := List.find?_eq_some_iff_append.mp hf
    have hPb : s.prio b < s.prio t := by simpa using hPb
    have hl1' : ∀ x ∈ l1, ¬ s.prio x < s.prio t := by intro x hx; simpa using hl1 x hx
    have hsq : Sorted s.prio (l1 ++ b :: l2) := hq ▸ hsort
    have hl2 : ∀ x ∈ b :: l2, s.prio x < s.prio t := by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hPb
      · have := (List.pairwise_cons.mp (List.pairwise_append.mp hsq).2.1).1 x hx
        omega
    refine ⟨l1, b :: l2, hq, hl1', hl2, ?_⟩
    have hmr : Ring (spliceMain s t b).nx (spliceMain s t b).pv (l1 ++ t :: b :: l2) :=
      ring_insertBefore (hq ▸ ht) (hq ▸ hnd) (hq ▸ hring)
    have hsrt := sorted_insert (l1 := l1) (l2 := b :: l2) (hq ▸ hsort) hl1' hl2
    by_cases hbh : b = s.head
    · have hl1nil : l1 = [] := by
        cases l1 with
        | nil => rfl
        | cons c l1 =>
            exfalso
            simp only [List.cons_append, List.cons.injEq] at hq
            obtain ⟨rfl, rfl⟩ := hq
            have := (List.nodup_cons.mp hnd).1
            rw [ha] at hbh; subst hbh; exact this (by simp)
      subst hl1nil
      simp only [List.nil_append] at hq ⊢
      have hins : insert s t = { spliceLeader (spliceMain s t b) t b with head := t } := by
        simp [insert, hne, hw, hf, hbh]
      rw [hins]
      have hLq : leaders s.prio (t :: b :: l2) = t :: leaders s.prio (b :: l2) :=
        leaders_cons_cons_ne (Nat.ne_of_lt hPb)
      have hq' : leaders s.prio (a :: r) = [] ++ b :: leadersFrom s.prio (s.prio b) l2 := by
        rw [hq]; rfl
      have hlr := ring_insertBefore (l1 := []) (l2 := leadersFrom s.prio (s.prio b) l2)
        (nx := s.gn) (pv := s.gp) (t := t) (b := b)
        (hq' ▸ not_mem_leaders ht) (hq' ▸ nodup_leaders hnd) (hq' ▸ hlring)
      refine ⟨hnd' [] _ (by simp [hq]), hnz' [] _ (by simp [hq]), rfl, hmr, hsrt, ?_,
        hbd' [] _ (by simp [hq])⟩
      show Ring (upd (upd s.gn (s.gp b) t) t b) (upd (upd s.gp b t) t (s.gp b))
        (leaders s.prio (t :: b :: l2))
      rw [hLq]
      exact hlr
    · have hl1ne : l1 ≠ [] := by
        intro e; subst e; simp only [List.nil_append, List.cons.injEq] at hq
        exact hbh (ha ▸ hq.1.symm)
      have hpvb : s.pv b = l1.getLast hl1ne := ring_prev hl1ne (hq ▸ hring)
      have hhead' : (l1 ++ t :: b :: l2).headD 0 = s.head := by
        rw [ha]; cases l1 with
        | nil => exact absurd rfl hl1ne
        | cons c l1 => simp only [List.cons_append, List.cons.injEq] at hq; simp [hq.1]
      have hlast : ¬ s.prio (l1.getLast hl1ne) < s.prio t := hl1' _ (List.getLast_mem _)
      by_cases hrun : s.prio (s.pv b) = s.prio t
      · have hins : insert s t = spliceMain s t b := by simp [insert, hne, hw, hf, hbh, hrun]
        rw [hins]
        rw [hpvb] at hrun
        have hLq := leaders_join_run (prio := s.prio) (m := b :: l2) hl1ne hrun
        exact ⟨hnd' l1 _ hq, hnz' l1 _ hq, hhead'.symm, hmr, hsrt,
          by simpa [hLq, hq] using hlring, hbd' l1 _ hq⟩
      · have hins : insert s t = spliceLeader (spliceMain s t b) t b := by
          simp [insert, hne, hw, hf, hbh, hrun]
        rw [hins]
        rw [hpvb] at hrun
        obtain ⟨hL', hL⟩ := leaders_new_run (prio := s.prio) (l2 := l2) (b := b) hl1ne
          (Ne.symm hrun) (Nat.ne_of_lt hPb) (by omega)
        have hlr := ring_insertBefore (l1 := leaders s.prio l1) (l2 := leadersFrom s.prio (s.prio b) l2)
          (nx := s.gn) (pv := s.gp) (t := t) (b := b)
          (hL ▸ not_mem_leaders (hq ▸ ht)) (hL ▸ hq ▸ nodup_leaders hnd) (hL ▸ hq ▸ hlring)
        exact ⟨hnd' l1 _ hq, hnz' l1 _ hq, hhead'.symm, hmr, hsrt,
          by simpa [hL', spliceLeader] using hlr, hbd' l1 _ hq⟩
  | none =>
    have hall : ∀ x ∈ a :: r, ¬ s.prio x < s.prio t := by
      intro x hx; have := List.find?_eq_none.mp hf x hx; simpa using this
    refine ⟨a :: r, [], by simp, hall, by simp, ?_⟩
    have hmr : Ring (spliceMain s t s.head).nx (spliceMain s t s.head).pv (a :: r ++ [t]) := by
      rw [ha]; exact ring_append ht hnd hring
    have hsrt := sorted_insert (l1 := a :: r) (l2 := []) (by simpa using hsort) hall (by simp)
    have hpva : s.pv s.head = (a :: r).getLast (by simp) := by rw [ha]; exact ring_head_prev hring
    have hhead' : (a :: r ++ [t]).headD 0 = s.head := by simp [ha]
    by_cases hrun : s.prio (s.pv s.head) = s.prio t
    · have hins : insert s t = spliceMain s t s.head := by simp [insert, hne, hw, hf, hrun]
      rw [hins]
      rw [hpva] at hrun
      have hLq := leaders_snoc (prio := s.prio) (t := t) (List.cons_ne_nil a r)
      rw [ite_eq_left hrun.symm] at hLq
      refine ⟨hnd' _ [] (by simp), hnz' _ [] (by simp), hhead'.symm, by simpa using hmr,
        by simpa using hsrt, ?_, hbd' _ [] (by simp)⟩
      show Ring s.gn s.gp (leaders s.prio (a :: r ++ [t]))
      rw [hLq]; exact hlring
    · have hins : insert s t = spliceLeader (spliceMain s t s.head) t s.head := by
        simp [insert, hne, hw, hf, hrun]
      rw [hins]
      rw [hpva] at hrun
      have hLq := leaders_snoc (prio := s.prio) (t := t) (List.cons_ne_nil a r)
      rw [ite_eq_right (Ne.symm hrun)] at hLq
      obtain ⟨rest, hrest⟩ : ∃ rest, leaders s.prio (a :: r) = a :: rest := ⟨_, rfl⟩
      have hlr := ring_append (nx := s.gn) (pv := s.gp) (t := t) (b := a) (r := rest)
        (hrest ▸ not_mem_leaders ht) (hrest ▸ nodup_leaders hnd) (hrest ▸ hlring)
      refine ⟨hnd' _ [] (by simp), hnz' _ [] (by simp), hhead'.symm, by simpa using hmr,
        by simpa using hsrt, ?_, hbd' _ [] (by simp)⟩
      show Ring (upd (upd s.gn (s.gp s.head) t) t s.head) (upd (upd s.gp s.head t) t (s.gp s.head))
        (leaders s.prio (a :: r ++ [t]))
      rw [hLq, hrest, ha]; exact hlr



noncomputable def removeLink (s : St) (t : Word) : St :=
  { s with nx := upd s.nx (s.pv t) (s.nx t), pv := upd s.pv (s.nx t) (s.pv t) }

noncomputable def removeLeader (s : St) (t : Word) : St :=
  { s with gn := upd s.gn (s.gp t) (s.gn t), gp := upd s.gp (s.gn t) (s.gp t) }

/-- Dequeue `t` from anywhere in the queue (a cancel, a timeout, or the head on a
rendezvous). Constant time: no walk. -/
noncomputable def leaderFix (s : St) (t : Word) : St :=
  if t = s.head ∨ s.prio (s.pv t) ≠ s.prio t then
    -- `t` leads its run: its successor in the run takes over, or the run ends
    if s.nx t ≠ s.head ∧ s.prio (s.nx t) = s.prio t then removeLeader (spliceLeader s (s.nx t) t) t
    else removeLeader s t
  else s

noncomputable def remove (s : St) (t : Word) : St :=
  if s.nx t = t then { s with head := 0 }
  else { removeLink (leaderFix s t) t with head := if t = s.head then s.nx t else s.head }

@[simp] theorem removeLeader_nx (s : St) (t : Word) : (removeLeader s t).nx = s.nx := rfl
@[simp] theorem removeLeader_pv (s : St) (t : Word) : (removeLeader s t).pv = s.pv := rfl
@[simp] theorem removeLeader_prio (s : St) (t : Word) : (removeLeader s t).prio = s.prio := rfl
@[simp] theorem removeLeader_head (s : St) (t : Word) : (removeLeader s t).head = s.head := rfl

theorem nodup_insert {l1 l2 : List Word} {t : Word} (hnd : (l1 ++ l2).Nodup) (ht : t ∉ l1 ++ l2) :
    (l1 ++ t :: l2).Nodup := by
  rw [List.nodup_append] at hnd ⊢
  refine ⟨hnd.1, List.nodup_cons.mpr ⟨fun h => ht (by simp [h]), hnd.2.1⟩, ?_⟩
  intro a ha b hb; simp only [List.mem_cons] at hb
  rcases hb with rfl | hb
  · intro e; subst e; exact ht (by simp [ha])
  · exact hnd.2.2 a ha b hb

theorem leadersFrom_cons_ne {prio : Word → Nat} {pp : Nat} {c : Word} {m : List Word} (h : prio c ≠ pp) :
    leadersFrom prio pp (c :: m) = c :: leadersFrom prio (prio c) m := by
  simp [leadersFrom_cons, h]

/-- The priority a list's leaders end on, with `prio t + 1` standing for "none
yet" (no member of a sorted list behind `t` has it). -/
noncomputable def endPrio (prio : Word → Nat) (t : Word) (l1 : List Word) : Nat :=
  if h : l1 = [] then prio t + 1 else prio (l1.getLast h)

theorem leaders_append_cons {prio : Word → Nat} (t : Word) (l1 m : List Word) (c : Word)
    (h : l1 = [] → prio c ≠ endPrio prio t l1) :
    leaders prio (l1 ++ c :: m) = leaders prio l1 ++ leadersFrom prio (endPrio prio t l1) (c :: m) := by
  by_cases hl : l1 = []
  · subst hl
    have := h rfl
    simp only [List.nil_append, leaders]
    rw [leadersFrom_cons_ne this]
  · rw [leaders_append_of_ne_nil _ _ hl]
    simp [endPrio, hl]

@[simp] theorem leaderFix_nx (s : St) (t : Word) : (leaderFix s t).nx = s.nx := by
  unfold leaderFix; split <;> (try split) <;> rfl
@[simp] theorem leaderFix_pv (s : St) (t : Word) : (leaderFix s t).pv = s.pv := by
  unfold leaderFix; split <;> (try split) <;> rfl
@[simp] theorem leaderFix_prio (s : St) (t : Word) : (leaderFix s t).prio = s.prio := by
  unfold leaderFix; split <;> (try split) <;> rfl

theorem remove_spec (s : St) (q : List Word) (t : Word) (hi : Inv s q) (ht : t ∈ q) :
    ∃ l1 l2, q = l1 ++ t :: l2 ∧ Inv (remove s t) (l1 ++ l2) := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ht
  refine ⟨l1, l2, rfl, ?_⟩
  obtain ⟨hnd, hnz, hhead, hring, hsort, hlring, hbound⟩ := hi
  have hsub : (l1 ++ l2).Sublist (l1 ++ t :: l2) := (List.sublist_cons_self t l2).append_left l1
  have htl1 : t ∉ l1 := fun h => (List.nodup_append.mp hnd).2.2 t h t (by simp) rfl
  have htl2 : t ∉ l2 := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  -- the queue word names the first waiter
  have hheadc : ∀ c l, l1 = c :: l → s.head = c := by
    intro c l e; subst e; simpa using hhead
  have hthead : t = s.head ↔ l1 = [] := by
    constructor
    · intro e; cases l1 with
      | nil => rfl
      | cons c l => exact absurd (e.trans (hheadc c l rfl) ▸ List.mem_cons_self) htl1
    · intro e; subst e; simpa using hhead.symm
  have hnc : ∀ c m, l2 = c :: m → s.nx t = c := by
    intro c m e; subst e; exact ring_next hring
  have hn0 : l2 = [] → s.nx t = s.head := by
    intro e; subst e
    rw [ring_last hring]
    cases l1 with
    | nil => simp [hthead.mpr rfl]
    | cons c l => simp [hheadc c l rfl]
  have hpv : ∀ h : l1 ≠ [], s.pv t = l1.getLast h := fun h => ring_prev h hring
  by_cases hn : s.nx t = t
  · -- the only waiter
    have hl2 : l2 = [] := by
      cases l2 with
      | nil => rfl
      | cons c m => exact absurd ((hnc c m rfl).symm.trans hn ▸ List.mem_cons_self) htl2
    have hl1 : l1 = [] := hthead.mp ((hn0 hl2).symm.trans hn).symm
    subst hl1; subst hl2
    simp only [remove, hn, ite_true]
    exact ⟨List.nodup_nil, by simp, rfl, ⟨trivial, fun h => absurd rfl h⟩, List.Pairwise.nil,
      ⟨trivial, fun h => absurd rfl h⟩, by simp⟩
  have hne : l1 ++ l2 ≠ [] := by
    intro e
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e
    exact hn ((hn0 rfl).trans (hthead.mpr rfl).symm)
  have hrm : remove s t =
      { removeLink (leaderFix s t) t with head := if t = s.head then s.nx t else s.head } := by
    simp [remove, hn]
  rw [hrm]
  generalize hs' : ({ removeLink (leaderFix s t) t with head := if t = s.head then s.nx t else s.head } : St) = s'
  have eprio : s'.prio = s.prio := by subst hs'; simp [removeLink]
  have enx : s'.nx = upd s.nx (s.pv t) (s.nx t) := by subst hs'; simp [removeLink]
  have epv : s'.pv = upd s.pv (s.nx t) (s.pv t) := by subst hs'; simp [removeLink]
  have egn : s'.gn = (leaderFix s t).gn := by subst hs'; simp [removeLink]
  have egp : s'.gp = (leaderFix s t).gp := by subst hs'; simp [removeLink]
  have ehead : s'.head = if t = s.head then s.nx t else s.head := by subst hs'; rfl
  refine ⟨hnd.sublist hsub, fun h => hnz (hsub.subset h), ?_, ?_, eprio ▸ hsort.sublist hsub, ?_,
    fun x hx => eprio ▸ hbound x (hsub.subset hx)⟩
  · -- the word
    rw [ehead]
    by_cases h : t = s.head
    · rw [ite_eq_left h]
      have hl1 := hthead.mp h; subst hl1
      cases l2 with
      | nil => exact absurd rfl hne
      | cons c m => simp [hnc c m rfl]
    · rw [ite_eq_right h]
      cases l1 with
      | nil => exact absurd (hthead.mpr rfl) h
      | cons c l => simp [hheadc c l rfl]
  · -- the main ring
    rw [enx, epv]
    exact ring_remove hne hnd hring
  · -- the leader ring
    rw [egn, egp, eprio]
    have hs2 : ∀ x ∈ l2, s.prio x ≤ s.prio t :=
      (List.pairwise_cons.mp (List.pairwise_append.mp hsort).2.1).1
    have hpp_ne : l1 = [] → s.prio t ≠ endPrio s.prio t l1 := by
      intro e; subst e; simp [endPrio]
    have hLq : leaders s.prio (l1 ++ t :: l2) =
        leaders s.prio l1 ++ leadersFrom s.prio (endPrio s.prio t l1) (t :: l2) :=
      leaders_append_cons t l1 l2 t hpp_ne
    have hLnd : (leaders s.prio (l1 ++ t :: l2)).Nodup := nodup_leaders hnd
    have hLLsub : ∀ x ∈ leaders s.prio l1, x ∈ l1 := fun x hx => (leaders_sublist l1).subset hx
    -- is `t` the first of its run?
    have hlead : (t = s.head ∨ s.prio (s.pv t) ≠ s.prio t) ↔ s.prio t ≠ endPrio s.prio t l1 := by
      by_cases hl : l1 = []
      · subst hl; simp [hthead, endPrio]
      · have : t ≠ s.head := fun e => hl (hthead.mp e)
        simp only [this, false_or, hpv hl, endPrio, hl]
        exact ⟨Ne.symm, Ne.symm⟩
    by_cases hL : s.prio t = endPrio s.prio t l1
    · -- not a leader: nothing changes in the leader ring
      have hl : l1 ≠ [] := fun e => hpp_ne e hL
      have hfix : leaderFix s t = s := by
        unfold leaderFix; rw [ite_eq_right (fun h => (hlead.mp h) hL)]
      rw [hfix]
      have hlast : s.prio (l1.getLast hl) = s.prio t := by
        rw [hL]; simp [endPrio, hl]
      rw [← leaders_join_run hl hlast]; exact hlring
    · -- a leader
      have hpp : s.prio t < endPrio s.prio t l1 := by
        by_cases hl : l1 = []
        · subst hl; simp [endPrio]
        · have h1 := (List.pairwise_append.mp hsort).2.2 (l1.getLast hl) (List.getLast_mem _) t (by simp)
          have : endPrio s.prio t l1 = s.prio (l1.getLast hl) := by simp [endPrio, hl]
          omega
      rw [leadersFrom_cons_ne hL] at hLq
      have hcpp : ∀ c ∈ l2, s.prio c ≠ endPrio s.prio t l1 := by
        intro c hc; have := hs2 c hc; omega
      have hlf : leaderFix s t =
          if s.nx t ≠ s.head ∧ s.prio (s.nx t) = s.prio t then
            removeLeader (spliceLeader s (s.nx t) t) t
          else removeLeader s t := by
        unfold leaderFix; rw [ite_eq_left (hlead.mpr hL)]
      rw [hlf]
      cases l2 with
      | nil =>
          have hl : l1 ≠ [] := by simpa using hne
          rw [ite_eq_right (by rw [hn0 rfl]; simp)]
          simp only [List.append_nil]
          have hr := ring_remove (l1 := leaders s.prio l1) (l2 := []) (t := t) (nx := s.gn) (pv := s.gp)
            (by simpa using fun e => hl (by cases l1 <;> simp_all [leaders])) (by simpa [hLq, leadersFrom] using hLnd)
            (by simpa [hLq, leadersFrom] using hlring)
          simpa [removeLeader] using hr
      | cons c m =>
          have hcm : c ∈ c :: m := List.mem_cons_self
          have hcpp' := hcpp c hcm
          have hLq' : leaders s.prio (l1 ++ c :: m) =
              leaders s.prio l1 ++ c :: leadersFrom s.prio (s.prio c) m := by
            rw [leaders_append_cons t l1 m c (fun _ => hcpp'), leadersFrom_cons_ne hcpp']
          have hcs : s.nx t ≠ s.head := by
            rw [hnc c m rfl]
            intro e
            cases l1 with
            | nil => exact htl2 (by rw [hthead.mpr rfl, ← e]; exact hcm)
            | cons d l =>
                rw [hheadc d l rfl] at e; subst e
                exact (List.nodup_append.mp hnd).2.2 c (by simp) c (by simp) rfl
          rw [hnc c m rfl] at hcs ⊢
          have hcl1 : c ∉ leaders s.prio l1 := fun h =>
            (List.nodup_append.mp hnd).2.2 c (hLLsub c h) c (by simp) rfl
          have hcR : c ∉ leadersFrom s.prio (s.prio c) m := fun h =>
            (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2).1
              ((leadersFrom_sublist _ m).subset h)
          have hct : c ≠ t := fun e => htl2 (e ▸ hcm)
          by_cases hrun : s.prio c = s.prio t
          · -- the next waiter of the run takes over as leader
            rw [ite_eq_left ⟨hcs, hrun⟩]
            rw [leadersFrom_cons, ite_eq_left hrun] at hLq
            rw [hLq'] 
            rw [hLq] at hlring hLnd
            have h1 := ring_insertBefore (nx := s.gn) (pv := s.gp) (t := c) (b := t)
              (l1 := leaders s.prio l1) (l2 := leadersFrom s.prio (s.prio c) m)
              (by simp [hcl1, hcR, hct]) hLnd hlring
            have hnd2 : (leaders s.prio l1 ++ [c] ++ t :: leadersFrom s.prio (s.prio c) m).Nodup := by
              simpa using nodup_insert hLnd (by simp [hcl1, hcR, hct])
            have h2 := ring_remove (l1 := leaders s.prio l1 ++ [c]) (l2 := leadersFrom s.prio (s.prio c) m)
              (t := t) (by simp) hnd2 (by simpa using h1)
            simpa [removeLeader, spliceLeader] using h2
          · rw [ite_eq_right (fun h => hrun h.2)]
            rw [leadersFrom_cons_ne hrun] at hLq
            rw [hLq']
            rw [hLq] at hlring hLnd
            have h2 := ring_remove (l1 := leaders s.prio l1) (l2 := c :: leadersFrom s.prio (s.prio c) m)
              (t := t) (nx := s.gn) (pv := s.gp) (by simp) hLnd hlring
            simpa [removeLeader] using h2

/-- A priority change on a waiter: out, new priority, back in (seL4's `reorderNTFN`). -/
noncomputable def reprioritise (s : St) (t : Word) (newPrio : Nat) : St :=
  insert { remove s t with prio := upd s.prio t newPrio } t

/-- Pop the first waiter (a signal wakes the head). -/
noncomputable def popHead (s : St) : St := remove s s.head

theorem popHead_spec (s : St) (a : Word) (r : List Word) (hi : Inv s (a :: r)) :
    Inv (popHead s) r := by
  have ha : s.head = a := by simpa using hi.head
  obtain ⟨l1, l2, hq, hi'⟩ := remove_spec s (a :: r) a hi (by simp)
  have hl1 : l1 = [] := by
    cases l1 with
    | nil => rfl
    | cons c l =>
        simp only [List.cons_append, List.cons.injEq] at hq
        obtain ⟨rfl, rfl⟩ := hq
        exact absurd (List.mem_append_right l List.mem_cons_self) (List.nodup_cons.mp hi.nodup).1
  subst hl1
  simp only [List.nil_append, List.cons.injEq] at hq
  obtain ⟨-, rfl⟩ := hq
  unfold popHead; rw [ha]; simpa using hi'

/-! ## Frames

A queue's invariant reads the links and priorities of its own members only, so
a write anywhere else keeps it. -/

/-- A ring reads its links at its members only. -/
theorem ring_frame {nx pv nx' pv' : Word → Word} {l : List Word} (hr : Ring nx pv l)
    (hn : ∀ x ∈ l, nx' x = nx x) (hp : ∀ x ∈ l, pv' x = pv x) : Ring nx' pv' l := by
  refine ⟨chain_frame l hr.1 (fun x hx => hn x (List.dropLast_subset _ hx))
    (fun x hx => hp x (List.mem_of_mem_tail hx)), fun h => ?_⟩
  rw [hn _ (List.getLast_mem h), hp _ (List.head_mem h)]
  exact hr.2 h

theorem leadersFrom_congr {prio prio' : Word → Nat} :
    ∀ (pp : Nat) (l : List Word), (∀ x ∈ l, prio' x = prio x) →
      leadersFrom prio' pp l = leadersFrom prio pp l
  | _, [], _ => rfl
  | pp, b :: r, h => by
      rw [leadersFrom_cons, leadersFrom_cons, h b List.mem_cons_self,
        leadersFrom_congr (prio b) r (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem leaders_congr {prio prio' : Word → Nat} {l : List Word} (h : ∀ x ∈ l, prio' x = prio x) :
    leaders prio' l = leaders prio l := by
  cases l with
  | nil => rfl
  | cons a r =>
      simp only [leaders, h a List.mem_cons_self]
      rw [leadersFrom_congr _ r (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem sorted_congr {prio prio' : Word → Nat} {l : List Word} (hs : Sorted prio l)
    (h : ∀ x ∈ l, prio' x = prio x) : Sorted prio' l := by
  unfold Sorted at hs ⊢
  exact List.Pairwise.imp_of_mem (fun {a b} ha hb hab => by rw [h a ha, h b hb]; exact hab) hs

/-- **Frame.**  Two states that agree on the head word and on every member's
links and priority, and on every run leader's leader links, carry the same
queue. -/
theorem Inv.frame {s s' : St} {q : List Word} (hi : Inv s q) (hhead : s'.head = s.head)
    (hnx : ∀ x ∈ q, s'.nx x = s.nx x) (hpv : ∀ x ∈ q, s'.pv x = s.pv x)
    (hprio : ∀ x ∈ q, s'.prio x = s.prio x)
    (hgn : ∀ x ∈ leaders s.prio q, s'.gn x = s.gn x)
    (hgp : ∀ x ∈ leaders s.prio q, s'.gp x = s.gp x) : Inv s' q where
  nodup := hi.nodup
  nonzero := hi.nonzero
  head := hhead.trans hi.head
  ring := ring_frame hi.ring hnx hpv
  sorted := sorted_congr hi.sorted hprio
  lring := by rw [leaders_congr hprio]; exact ring_frame hi.lring hgn hgp
  bound := fun x hx => (hprio x hx) ▸ hi.bound x hx

/-- The walk from the first waiter finds the first waiter below priority `p`,
as a scan of the whole queue would. -/
theorem walk_eq_find {s : St} {q : List Word} (hi : Inv s q) (hq : q ≠ []) (p : Nat) :
    walk s.gn s.prio p s.head maxPrio s.head = q.find? (fun x => decide (s.prio x < p)) := by
  cases q with
  | nil => exact absurd rfl hq
  | cons a r =>
      have ha : s.head = a := by simpa using hi.head
      rw [ha, ← find_leaders]
      obtain ⟨rest, hrest⟩ : ∃ rest, leaders s.prio (a :: r) = a :: rest := ⟨_, rfl⟩
      rw [hrest]
      exact walk_spec (hrest ▸ hi.lring) (hrest ▸ nodup_leaders hi.nodup) (by simp)
        (fun hm => hi.nonzero ((leaders_sublist _).subset (hrest ▸ hm))) rest [] a
        maxPrio (by simp) (hrest ▸ leaders_length_le _ _ hi.sorted hi.bound)


/-! ## Footprint

A removal rewrites links only at members of the queue: what lets two queues
that share no member live side by side in one table. -/

/-- A ring is closed under its links. -/
theorem ring_mem_links {nx pv : Word → Word} {l : List Word} (h : Ring nx pv l) {a : Word}
    (ha : a ∈ l) : nx a ∈ l ∧ pv a ∈ l := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ha
  constructor
  · cases l2 with
    | cons c m => rw [ring_next (l1 := l1) (l2 := m) h]; simp
    | nil => rw [ring_last h]; exact List.head_mem _
  · by_cases hl : l1 = []
    · subst hl
      simp only [List.nil_append] at h ⊢
      rw [ring_head_prev h]; exact List.getLast_mem _
    · rw [ring_prev hl h]; exact List.mem_append_left _ (List.getLast_mem _)

/-- A member that heads the queue or follows a member of another priority leads
its run. -/
theorem mem_leaders_of_lead {s : St} {q : List Word} {t : Word} (hi : Inv s q) (ht : t ∈ q)
    (hc : t = s.head ∨ s.prio (s.pv t) ≠ s.prio t) : t ∈ leaders s.prio q := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ht
  by_cases hl : l1 = []
  · subst hl; simp [leaders]
  · rw [leaders_append_of_ne_nil _ _ hl]
    have hpv : s.pv t = l1.getLast hl := ring_prev hl hi.ring
    have hne : t ≠ s.head := by
      intro e
      obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil hl
      have hh : s.head = c := by simpa using hi.head
      have htc : t = c := e.trans hh
      subst htc
      exact (List.nodup_append.mp hi.nodup).2.2 t (by simp) t (by simp) rfl
    have hp : s.prio t ≠ s.prio (l1.getLast hl) := by
      rcases hc with e | e
      · exact absurd e hne
      · rw [hpv] at e; exact Ne.symm e
    rw [leadersFrom_cons_ne hp]
    simp

/-- **Remove's footprint**: every key outside the queue keeps its links. -/
theorem remove_footprint {s : St} {q : List Word} {t x : Word} (hi : Inv s q) (ht : t ∈ q)
    (hx : x ∉ q) :
    (remove s t).nx x = s.nx x ∧ (remove s t).pv x = s.pv x ∧
      (remove s t).gn x = s.gn x ∧ (remove s t).gp x = s.gp x ∧ (remove s t).prio = s.prio := by
  have hm : ∀ {y}, y ∈ q → x ≠ y := fun hy e => hx (e ▸ hy)
  obtain ⟨hn, hp⟩ := ring_mem_links hi.ring ht
  have hxt := hm ht
  have hxn := hm hn
  have hxp := hm hp
  unfold remove
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · have hfix : (leaderFix s t).gn x = s.gn x ∧ (leaderFix s t).gp x = s.gp x := by
      unfold leaderFix
      split
      · rename_i hc
        obtain ⟨hgn, hgp⟩ := ring_mem_links hi.lring (mem_leaders_of_lead hi ht hc)
        have hxgn := hm ((leaders_sublist _).subset hgn)
        have hxgp := hm ((leaders_sublist _).subset hgp)
        have hnt : s.nx t ≠ t := by assumption
        clear hm hc hgn hgp hn hp hx ht hi
        split
        · have hnt' : ¬ t = s.nx t := Ne.symm hnt
          simp only [removeLeader, spliceLeader, upd, hnt', ite_false, ite_true]
          constructor <;> (repeat' split) <;> simp [hxt, hxn, hxgp, hxgn, hxp] at *
        · simp only [removeLeader, upd]
          constructor <;> (repeat' split) <;> simp_all
      · exact ⟨rfl, rfl⟩
    simp only [removeLink, upd, leaderFix_nx, leaderFix_pv, leaderFix_prio]
    clear hm hx ht hi hn hp
    refine ⟨?_, ?_, hfix.1, hfix.2, trivial⟩ <;> (repeat' split) <;> simp_all


/-- **Remove's write set**: a removal rewrites the links of the leaving thread,
its two ring neighbours and its two run-leader neighbours, and of no other key.
No invariant is needed: this is what the code writes. -/
theorem remove_writes {s : St} {t x : Word} (hxt : x ≠ t) (hxn : x ≠ s.nx t)
    (hxp : x ≠ s.pv t) (hxgn : x ≠ s.gn t) (hxgp : x ≠ s.gp t) :
    (remove s t).nx x = s.nx x ∧ (remove s t).pv x = s.pv x ∧
      (remove s t).gn x = s.gn x ∧ (remove s t).gp x = s.gp x := by
  unfold remove
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · have hfix : (leaderFix s t).gn x = s.gn x ∧ (leaderFix s t).gp x = s.gp x := by
      unfold leaderFix
      split
      · split
        · simp only [removeLeader, spliceLeader, upd]
          constructor <;> (repeat' split) <;> grind
        · simp only [removeLeader, upd]
          constructor <;> (repeat' split) <;> grind
      · exact ⟨rfl, rfl⟩
    simp only [removeLink, upd, leaderFix_nx, leaderFix_pv]
    refine ⟨?_, ?_, hfix.1, hfix.2⟩ <;> (repeat' split) <;> grind

/-- **Insert's footprint**: every key outside the queue other than the newcomer
keeps its links. -/
theorem insert_footprint {s : St} {q : List Word} {t x : Word} (hi : Inv s q)
    (hx : x ∉ q) (hxt : x ≠ t) :
    (insert s t).nx x = s.nx x ∧ (insert s t).pv x = s.pv x ∧
      (insert s t).gn x = s.gn x ∧ (insert s t).gp x = s.gp x ∧ (insert s t).prio = s.prio := by
  have hm : ∀ {y}, y ∈ q → x ≠ y := fun hy e => hx (e ▸ hy)
  unfold insert
  split
  · simp [upd, hxt]
  · rename_i h0
    have hq : q ≠ [] := by rintro rfl; exact h0 hi.head
    -- every point `t` may go in before is a run leader, linked to leaders
    have hlead : ∀ b ∈ leaders s.prio q, x ≠ b ∧ x ≠ s.pv b ∧ x ≠ s.gp b := by
      intro b hb
      have hbq := (leaders_sublist _).subset hb
      exact ⟨hm hbq, hm (ring_mem_links hi.ring hbq).2,
        hm ((leaders_sublist _).subset (ring_mem_links hi.lring hb).2)⟩
    have hhead : s.head ∈ leaders s.prio q := by
      cases q with
      | nil => exact absurd rfl hq
      | cons a r => have : s.head = a := by simpa using hi.head
                    rw [this]; simp [leaders]
    have key : ∀ b ∈ leaders s.prio q,
        (spliceMain s t b).nx x = s.nx x ∧ (spliceMain s t b).pv x = s.pv x ∧
        (spliceLeader (spliceMain s t b) t b).gn x = s.gn x ∧
        (spliceLeader (spliceMain s t b) t b).gp x = s.gp x := by
      intro b hb
      obtain ⟨h1, h2, h3⟩ := hlead b hb
      simp [spliceMain, spliceLeader, upd, hxt, h1, h2, h3]
    split
    · rename_i b hw
      have hb : b ∈ leaders s.prio q := by
        rw [walk_eq_find hi hq, ← find_leaders] at hw
        exact List.mem_of_find?_eq_some hw
      obtain ⟨k1, k2, k3, k4⟩ := key b hb
      split
      · exact ⟨k1, k2, k3, k4, rfl⟩
      · split
        · exact ⟨k1, k2, rfl, rfl, rfl⟩
        · exact ⟨k1, k2, k3, k4, rfl⟩
    · obtain ⟨k1, k2, k3, k4⟩ := key s.head hhead
      split
      · exact ⟨k1, k2, rfl, rfl, rfl⟩
      · exact ⟨k1, k2, k3, k4, rfl⟩

end SeLe4n.Kernel.WaitRing
