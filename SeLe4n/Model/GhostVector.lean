-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Model.Erased
import SeLe4n.Prelude

/-!
# Per-core ghost state

`GhostVector α n` is a value of `Vector α n` that proofs read and the compiled
kernel never holds (`Erased`): one slot a core for state the hardware keeps and
the kernel only reasons about, such as what each core's TLB has cached.  Its
operations carry `Vector`'s names, so a per-core field reads the same in a
proof whether the kernel holds it or not; reading a slot is `noncomputable`,
and every write compiles to nothing.
-/

namespace SeLe4n

universe u v

/-- A vector kept for proofs only; erased by the compiler. -/
structure GhostVector (α : Type u) (n : Nat) where
  /-- The vector, erased. -/
  ghost : Erased (Vector α n)

namespace GhostVector

variable {α : Type u} {β : Type v} {n : Nat}

/-- The vector, for proofs. -/
noncomputable def out (g : GhostVector α n) : Vector α n := g.ghost.out

/-- Keep `v` as ghost state. -/
@[inline] def ofVector (v : Vector α n) : GhostVector α n := ⟨Erased.mk v⟩

@[simp] theorem out_ofVector (v : Vector α n) : (ofVector v).out = v := Erased.out_mk v

@[simp] theorem ofVector_out (g : GhostVector α n) : ofVector g.out = g := by
  cases g; simp [ofVector, out]

/-- The vector itself, sealed again: a proof-only computation of `g` handed to
this runs no code, since what `Erased.mk` is given is erased. -/
@[inline] def sealed (g : GhostVector α n) : GhostVector α n := ofVector g.out

@[simp] theorem sealed_eq (g : GhostVector α n) : g.sealed = g := ofVector_out g

/-- Slot `i`, for proofs. -/
noncomputable def get (g : GhostVector α n) (i : Fin n) : α := g.out.get i

/-- Slot `i` replaced by `x`; computes nothing. -/
@[inline] def set (g : GhostVector α n) (i : Nat) (x : α) (h : i < n) : GhostVector α n :=
  ofVector (g.out.set i x h)

/-- Every slot mapped by `f`; computes nothing. -/
@[inline] def map (f : α → β) (g : GhostVector α n) : GhostVector β n := ofVector (g.out.map f)

/-- `x` in every slot. -/
@[inline] def replicate (n : Nat) (x : α) : GhostVector α n := ofVector (Vector.replicate n x)

/-- Slot `i` holding `f i`. -/
@[inline] def ofFn (f : Fin n → α) : GhostVector α n := ofVector (Vector.ofFn f)

/-- Two ghost vectors with equal slots are equal. -/
theorem ext {a b : GhostVector α n} (h : ∀ i, a.get i = b.get i) : a = b := by
  rw [← ofVector_out a, ← ofVector_out b, PerCoreVector.ext h]

@[simp] theorem get_set_eq (g : GhostVector α n) (i : Fin n) (x : α) :
    (g.set i.val x i.isLt).get i = x := by simp [get, set]

theorem get_set_ne (g : GhostVector α n) (i j : Fin n) (x : α) (h : i ≠ j) :
    (g.set i.val x i.isLt).get j = g.get j := by
  simp only [get, set, out_ofVector]; exact PerCoreVector.get_set_ne g.out i j x h

@[simp] theorem replicate_get (m : Nat) (x : α) (i : Fin m) : (replicate m x).get i = x := by
  simp [get, replicate]

@[simp] theorem map_get (f : α → β) (g : GhostVector α n) (i : Fin n) :
    (g.map f).get i = f (g.get i) := by
  simp [get, map, PerCoreVector.get_eq_getElem]

@[simp] theorem ofFn_get (f : Fin n → α) (i : Fin n) : (ofFn f).get i = f i := by
  simp [get, ofFn, PerCoreVector.get_eq_getElem]

instance [Inhabited α] : Inhabited (GhostVector α n) := ⟨replicate n default⟩

end GhostVector

end SeLe4n
