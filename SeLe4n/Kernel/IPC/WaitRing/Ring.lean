-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

/-! # Wait rings

A wait queue is a ring of threads linked through each thread's own pair of
words: the object holding the queue keeps one word, the first waiter, and the
last waiter is the first one's predecessor (seL4 keeps a head and a tail).
Links are read as functions `Word → Word` on thread-id words here, so every lemma is about the
shape alone; the object store's link words instantiate them.

`Ring next prev q` says `q` is exactly the ring the links describe.  Every
splice reduces to the case at the first member by `ring_rotate`, and a ring
reads `next` only at non-last members and `prev` only at non-first ones
(`chain_frame`), so each splice's frame is one lemma. -/
namespace SeLe4n.Kernel.WaitRing

/-- A thread-id word: what a link holds, `0` for no thread. -/
abbrev Word := UInt64

/-- Point update of a link function. -/
noncomputable def upd {β : Type} (f : Word → β) (a : Word) (v : β) : Word → β := fun x => if x = a then v else f x

@[simp] theorem upd_same {β : Type} (f : Word → β) (a : Word) (v : β) : upd f a v a = v := by simp [upd]
theorem upd_ne {β : Type} (f : Word → β) {a x : Word} (v : β) (h : x ≠ a) : upd f a v x = f x := by
  simp [upd, h]

/-- Consecutive members are linked both ways. -/
def Chain (nx pv : Word → Word) : List Word → Prop
  | a :: b :: r => nx a = b ∧ pv b = a ∧ Chain nx pv (b :: r)
  | _ => True

/-- The list is a closed ring: a chain whose last member links back to the first. -/
def Ring (nx pv : Word → Word) (l : List Word) : Prop :=
  Chain nx pv l ∧ ∀ h : l ≠ [], nx (l.getLast h) = l.head h ∧ pv (l.head h) = l.getLast h

theorem chain_cons_cons {nx pv : Word → Word} {a b : Word} {r : List Word} :
    Chain nx pv (a :: b :: r) ↔ nx a = b ∧ pv b = a ∧ Chain nx pv (b :: r) := Iff.rfl

theorem chain_append {nx pv : Word → Word} :
    ∀ (l m : List Word), Chain nx pv (l ++ m) ↔
      Chain nx pv l ∧ Chain nx pv m ∧
        ∀ x y, l.getLast? = some x → m.head? = some y → nx x = y ∧ pv y = x
  | [], m => by simp [Chain]
  | [a], [] => by simp [Chain]
  | [a], b :: m => by
      simp only [List.singleton_append, chain_cons_cons, List.getLast?_singleton,
        List.head?_cons, Option.some.injEq]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨trivial, h3, by rintro x y rfl rfl; exact ⟨h1, h2⟩⟩
      · rintro ⟨-, h3, h⟩; exact ⟨(h a b rfl rfl).1, (h a b rfl rfl).2, h3⟩
  | a :: b :: l, m => by
      have ih := chain_append (nx := nx) (pv := pv) (b :: l) m
      simp only [List.cons_append, chain_cons_cons] at ih ⊢
      rw [ih]
      have : (a :: b :: l).getLast? = (b :: l).getLast? := by simp [List.getLast?_cons_cons]
      rw [this]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1, h2, h3⟩, h4, h5⟩
      · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩

/-- A chain reads `nx` only at non-last members and `pv` only at non-first ones. -/
theorem chain_frame {nx pv nx' pv' : Word → Word} :
    ∀ (l : List Word), Chain nx pv l →
      (∀ x ∈ l.dropLast, nx' x = nx x) → (∀ x ∈ l.tail, pv' x = pv x) → Chain nx' pv' l
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | a :: b :: r, ⟨h1, h2, h3⟩, hn, hp => by
      refine ⟨?_, ?_, chain_frame (b :: r) h3 ?_ ?_⟩
      · rw [hn a (by simp)]; exact h1
      · rw [hp b (by simp)]; exact h2
      · intro x hx; exact hn x (by simp [List.dropLast_cons_cons] at hx ⊢; exact Or.inr hx)
      · intro x hx; exact hp x (by simp only [List.tail_cons] at hx ⊢; exact List.mem_cons_of_mem _ hx)


theorem getLast_cons_append_cons (x y : Word) (l m : List Word) :
    (x :: (l ++ y :: m)).getLast (by simp) = (y :: m).getLast (by simp) := by
  rw [List.getLast_cons (by simp)]; simp

theorem nodup_getLast_not_mem_dropLast {l : List Word} (h : l ≠ []) (hnd : l.Nodup)
    {x : Word} (hx : x ∈ l.dropLast) : x ≠ l.getLast h := by
  have e := List.dropLast_concat_getLast h
  rw [← e] at hnd
  exact (List.nodup_append.mp hnd).2.2 x hx _ (by simp)

/-- Rotation: a ring is a ring from any starting member. -/
theorem ring_rotate {nx pv : Word → Word} (l m : List Word) :
    Ring nx pv (l ++ m) → Ring nx pv (m ++ l) := by
  rcases l with _ | ⟨a, l⟩
  · simp
  rcases m with _ | ⟨b, m⟩
  · simp
  intro ⟨hc, hcl⟩
  have hcl := hcl (by simp)
  rw [chain_append] at hc
  obtain ⟨hcl1, hcm, hj⟩ := hc
  simp only [List.cons_append, List.head_cons, getLast_cons_append_cons] at hcl
  refine ⟨?_, ?_⟩
  · rw [chain_append]
    refine ⟨hcm, hcl1, ?_⟩
    intro x y hx hy
    simp only [List.head?_cons, Option.some.injEq] at hy
    subst hy
    rw [List.getLast?_eq_some_getLast (by simp)] at hx
    cases Option.some.inj hx
    exact hcl
  · intro _
    have hj' := hj ((a :: l).getLast (by simp)) b (List.getLast?_eq_some_getLast (by simp)) rfl
    simp only [List.cons_append, List.head_cons, getLast_cons_append_cons]
    exact hj'

/-- Removing the first member of a ring of two or more: its predecessor and its
successor are linked to each other, and those are the last and second members. -/
theorem ring_removeHead {nx pv : Word → Word} {t : Word} {r : List Word}
    (hr : r ≠ []) (hnd : (t :: r).Nodup) (h : Ring nx pv (t :: r)) :
    nx t = r.head hr ∧ pv t = r.getLast hr ∧
      Ring (upd nx (pv t) (nx t)) (upd pv (nx t) (pv t)) r := by
  obtain ⟨hc, hcl⟩ := h
  have hcl := hcl (by simp)
  rcases r with _ | ⟨b, r⟩
  · exact absurd rfl hr
  obtain ⟨h1, -, hcr⟩ := hc
  simp only [List.head_cons] at hcl
  rw [List.getLast_cons (by simp)] at hcl
  obtain ⟨hl1, hl2⟩ := hcl
  have hnd' : (b :: r).Nodup := (List.nodup_cons.mp hnd).2
  refine ⟨h1, hl2, ?_, ?_⟩
  · rw [h1, hl2]
    apply chain_frame _ hcr
    · intro x hx
      exact upd_ne _ _ (nodup_getLast_not_mem_dropLast _ hnd' hx)
    · intro x hx
      apply upd_ne
      intro hxe; subst hxe
      exact (List.nodup_cons.mp hnd').1 hx
  · intro _
    rw [h1, hl2]
    simp

/-- Inserting a new member in front of the first one (cyclically: between the
last member and the first). -/
theorem ring_insertBeforeHead {nx pv : Word → Word} {t b : Word} {r : List Word}
    (hnot : t ∉ b :: r) (hnd : (b :: r).Nodup) (h : Ring nx pv (b :: r)) :
    Ring (upd (upd nx (pv b) t) t b) (upd (upd pv b t) t (pv b)) (t :: b :: r) := by
  obtain ⟨hc, hcl⟩ := h
  obtain ⟨hl1, hl2⟩ := hcl (by simp)
  simp only [List.head_cons] at hl1 hl2
  have htb : t ≠ b := fun e => hnot (e ▸ List.mem_cons_self)
  have htl : (b :: r).getLast (by simp) ≠ t := fun e => hnot (e ▸ List.getLast_mem _)
  refine ⟨⟨by simp, by rw [upd_ne _ _ htb.symm]; simp, ?_⟩, ?_⟩
  · apply chain_frame _ hc
    · intro x hx
      have hxt : x ≠ t := fun e => hnot (e ▸ List.dropLast_subset _ hx)
      rw [upd_ne _ _ hxt, upd_ne]
      rw [hl2]; exact nodup_getLast_not_mem_dropLast _ hnd hx
    · intro x hx
      have hxt : x ≠ t := fun e => hnot (e ▸ List.mem_of_mem_tail hx)
      rw [upd_ne _ _ hxt, upd_ne]
      intro e; subst e; exact (List.nodup_cons.mp hnd).1 hx
  · intro _
    simp only [List.head_cons]
    rw [List.getLast_cons (by simp)]
    refine ⟨?_, ?_⟩
    · rw [upd_ne _ _ htl, ← hl2]; simp
    · simp [hl2]

theorem nodup_rotate {l m : List Word} (h : (l ++ m).Nodup) : (m ++ l).Nodup :=
  (List.perm_append_comm.nodup_iff).mp h

/-- Removing any member of a ring that keeps at least one other. -/
theorem ring_remove {nx pv : Word → Word} {t : Word} {l1 l2 : List Word}
    (hne : l1 ++ l2 ≠ []) (hnd : (l1 ++ t :: l2).Nodup) (h : Ring nx pv (l1 ++ t :: l2)) :
    Ring (upd nx (pv t) (nx t)) (upd pv (nx t) (pv t)) (l1 ++ l2) := by
  have h' : Ring nx pv (t :: (l2 ++ l1)) := ring_rotate l1 (t :: l2) h
  have hnd' : (t :: (l2 ++ l1)).Nodup := nodup_rotate (l := l1) (m := t :: l2) hnd
  have hr : l2 ++ l1 ≠ [] := by
    intro e; apply hne; simp_all
  exact ring_rotate _ _ (ring_removeHead hr hnd' h').2.2

/-- Inserting a new member immediately before a member `b`. -/
theorem ring_insertBefore {nx pv : Word → Word} {t b : Word} {l1 l2 : List Word}
    (hnot : t ∉ l1 ++ b :: l2) (hnd : (l1 ++ b :: l2).Nodup) (h : Ring nx pv (l1 ++ b :: l2)) :
    Ring (upd (upd nx (pv b) t) t b) (upd (upd pv b t) t (pv b)) (l1 ++ t :: b :: l2) := by
  have h' : Ring nx pv (b :: (l2 ++ l1)) := ring_rotate l1 (b :: l2) h
  have hnd' : (b :: (l2 ++ l1)).Nodup := nodup_rotate (l := l1) (m := b :: l2) hnd
  have hnot' : t ∉ b :: (l2 ++ l1) := by simp_all
  have := ring_insertBeforeHead hnot' hnd' h'
  exact ring_rotate (t :: b :: l2) l1 (by simpa using this)

/-- Appending a new member at the end (between the last member and the first). -/
theorem ring_append {nx pv : Word → Word} {t b : Word} {r : List Word}
    (hnot : t ∉ b :: r) (hnd : (b :: r).Nodup) (h : Ring nx pv (b :: r)) :
    Ring (upd (upd nx (pv b) t) t b) (upd (upd pv b t) t (pv b)) (b :: r ++ [t]) :=
  ring_rotate [t] (b :: r) (ring_insertBeforeHead hnot hnd h)

/-- A single member links to itself. -/
theorem ring_singleton (nx pv : Word → Word) (t : Word) :
    Ring (upd nx t t) (upd pv t t) [t] := ⟨trivial, fun _ => by simp⟩

end SeLe4n.Kernel.WaitRing
