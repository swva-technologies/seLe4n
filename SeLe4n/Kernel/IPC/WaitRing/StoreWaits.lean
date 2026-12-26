-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.WaitRing.Store
import SeLe4n.Kernel.IPC.WaitRing.BoundedWait

/-! # Bounded wait over the object store's rings

The ring writes every wait queue is built from — the insert a block makes
(`insertLinks` at `insertPoint`), the removal a cancel, a timeout or a
priority change makes (`removeLinks`) and the pop a rendezvous or a signal
makes (`removeLinks` of the first waiter) — are each one step of a waiting
history (`Waits`).  So a thread waiting on an endpoint or a notification is
served within `waits_served_within`'s bound: the waiters ahead of it when its
history began plus the arrivals of strictly higher priority since. -/

namespace SeLe4n.Kernel.WaitRing

open SeLe4n.Model

/-- **A block is a history step.**  Linking `x` in behind every waiter of its
priority or higher extends `t`'s history by one arrival, counted when `x`'s
priority is above `t`'s. -/
theorem waits_insertLinks {o : ObjectStore} {h t x : Word} {q₀ q : List Word}
    {pops arrivals : Nat} (hi : Inv (view o h) q) (hq : ∀ y ∈ q, Live o y) (hqF : ∀ y ∈ q, Fits y)
    (hx : Live o x) (hxF : Fits x)
    (hxq : x ∉ q) (hxt : x ≠ t) (hW : Waits (prioAt o t) t q₀ q pops arrivals) :
    ∃ q', Inv (view (insertLinks o h x (insertPoint o h x)) (insertHead h x (insertPoint o h x))) q' ∧
      Waits (prioAt o t) t q₀ q' pops
        (if prioAt o t < prioAt o x then arrivals + 1 else arrivals) := by
  obtain ⟨l1, l2, rfl, -, h2, hinv⟩ := insert_inv hi hq hqF hx hxF hxq
  exact ⟨_, hinv, waits_insert_of_spec hW hxt rfl h2⟩

/-- **A removal elsewhere is a history step**: it serves no one ahead of `t`
and moves `t` no further back. -/
theorem waits_removeLinks {o : ObjectStore} {h t x : Word} {pt : Nat} {q₀ q : List Word}
    {pops arrivals : Nat} (hi : Inv (view o h) q) (hq : ∀ y ∈ q, Live o y) (hxq : x ∈ q)
    (hxt : x ≠ t) (hW : Waits pt t q₀ q pops arrivals) :
    ∃ q', Inv (view (removeLinks o h x) (removeHead o h x)) q' ∧ Waits pt t q₀ q' pops arrivals := by
  obtain ⟨l1, l2, rfl, hinv⟩ := remove_inv hi hq hxq
  exact ⟨_, hinv, Waits.remove hW hxt⟩

/-- **A pop of another waiter is a history step**: one waiter served from the
head. -/
theorem waits_popHead {o : ObjectStore} {h t a : Word} {pt : Nat} {q₀ r : List Word}
    {pops arrivals : Nat} (hi : Inv (view o h) (a :: r)) (hq : ∀ y ∈ a :: r, Live o y)
    (hat : a ≠ t) (hW : Waits pt t q₀ (a :: r) pops arrivals) :
    Inv (view (removeLinks o h a) (removeHead o h a)) r ∧ Waits pt t q₀ r (pops + 1) arrivals := by
  obtain ⟨l1, l2, hqe, hinv⟩ := remove_inv hi hq List.mem_cons_self
  have hl1 : l1 = [] := by
    cases l1 with
    | nil => rfl
    | cons c l =>
        simp only [List.cons_append, List.cons.injEq] at hqe
        obtain ⟨rfl, rfl⟩ := hqe
        exact absurd (List.mem_append_right l List.mem_cons_self) (List.nodup_cons.mp hi.nodup).1
  subst hl1
  simp only [List.nil_append, List.cons.injEq, true_and] at hqe
  subst hqe
  exact ⟨by simpa using hinv, Waits.pop hW hat⟩

end SeLe4n.Kernel.WaitRing
