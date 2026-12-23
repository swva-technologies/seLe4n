-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.SchedContext.Types

/-!
# The admission check's utilization, in words

`Bandwidth.utilization` is `⌈budget · 1000 / period⌉`.  The product of a budget
and 1000 need not fit a word, so a compiled `Nat` product can allocate.  Here
the quotient and its remainder are carried through the binary digits of 1000
(`1111101000`): each step doubles the numerator, or adds the budget to it, and
takes at most one period out of the remainder, so every number held stays below
the period or 1000.  `utilizationWord_toNat` proves the result equal to the
specification's, held at 1001: the check refuses any sum above 1000, so holding
a greater one there loses nothing (`cappedAdd`, `cappedAdd_toNat`).
-/

namespace SeLe4n.Kernel

/-- The remainder by `p` of the sum of two remainders by `p`, taken with no sum
that could leave the word. -/
@[inline] def addMod (p r s : UInt64) : UInt64 := if p - s ≤ r then r - (p - s) else r + s
/-- How many times `p` was taken out of that sum: 0 or 1. -/
@[inline] def addCarry (p r s : UInt64) : UInt64 := if p - s ≤ r then 1 else 0

/-- `q` and `r` are the quotient and remainder by `p` of `k` times `b`. -/
structure PerMilleAt (b p : UInt64) (k : Nat) (q r : UInt64) : Prop where
  rem : r.toNat < p.toNat
  sum : q.toNat * p.toNat + r.toNat = b.toNat * k

theorem addMod_spec {p r s : UInt64} (hr : r.toNat < p.toNat) (hs : s.toNat < p.toNat) :
    (addMod p r s).toNat < p.toNat ∧
      (addCarry p r s).toNat * p.toNat + (addMod p r s).toNat = r.toNat + s.toNat ∧
      (addCarry p r s).toNat ≤ 1 := by
  have hp := p.toNat_lt
  have hsub : (p - s).toNat = p.toNat - s.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hs))
  unfold addMod addCarry
  by_cases h : p - s ≤ r
  · rw [if_pos h, if_pos h, UInt64.toNat_sub_of_le _ _ h, hsub]
    rw [UInt64.le_iff_toNat_le, hsub] at h
    simp only [UInt64.reduceToNat]
    omega
  · rw [if_neg h, if_neg h]
    rw [UInt64.le_iff_toNat_le, hsub] at h
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    simp only [UInt64.reduceToNat]
    omega

theorem PerMilleAt.quot_lt {b p : UInt64} {k : Nat} {q r : UInt64} (h : PerMilleAt b p k q r)
    (hb : b.toNat < p.toNat) (hk : 0 < k) : q.toNat < k := by
  have hs := h.sum
  have h1 : q.toNat * p.toNat < k * p.toNat :=
    Nat.lt_of_le_of_lt (by omega : _ ≤ b.toNat * k)
      (by rw [Nat.mul_comm k]; exact Nat.mul_lt_mul_of_pos_right hb hk)
  exact Nat.lt_of_mul_lt_mul_right h1

theorem PerMilleAt.double {b p : UInt64} {k : Nat} {q r : UInt64} (h : PerMilleAt b p k q r)
    (hb : b.toNat < p.toNat) (hk : 0 < k) (hk' : k ≤ 1000) :
    PerMilleAt b p (k * 2) (q + q + addCarry p r r) (addMod p r r) := by
  obtain ⟨h1, h2, h3⟩ := addMod_spec h.rem h.rem
  have hq := h.quot_lt hb hk
  refine ⟨h1, ?_⟩
  have e : (q + q + addCarry p r r).toNat = q.toNat + q.toNat + (addCarry p r r).toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add]; omega
  rw [e, Nat.add_mul, Nat.add_mul, ← Nat.mul_assoc]
  have := h.sum
  omega

theorem PerMilleAt.more {b p : UInt64} {k : Nat} {q r : UInt64} (h : PerMilleAt b p k q r)
    (hb : b.toNat < p.toNat) (hk : 0 < k) (hk' : k ≤ 1000) :
    PerMilleAt b p (k + 1) (q + addCarry p r b) (addMod p r b) := by
  obtain ⟨h1, h2, h3⟩ := addMod_spec h.rem hb
  have hq := h.quot_lt hb hk
  refine ⟨h1, ?_⟩
  have e : (q + addCarry p r b).toNat = q.toNat + (addCarry p r b).toNat := by
    rw [UInt64.toNat_add]; omega
  rw [e, Nat.add_mul, Nat.mul_add, Nat.mul_one]
  have := h.sum
  omega

/-- One doubling of the numerator, handed on. -/
@[inline] def perMilleDouble (p q r : UInt64) (k : UInt64 → UInt64 → UInt64) : UInt64 :=
  k (q + q + addCarry p r r) (addMod p r r)

/-- One more `b` in the numerator, handed on. -/
@[inline] def perMilleMore (b p q r : UInt64) (k : UInt64 → UInt64 → UInt64) : UInt64 :=
  k (q + addCarry p r b) (addMod p r b)

theorem perMilleDouble_spec {b p q r : UInt64} {f : UInt64 → UInt64 → UInt64} {n x : Nat}
    (hb : b.toNat < p.toNat) (hn : 0 < n) (hn' : n ≤ 1000) (h : PerMilleAt b p n q r)
    (hf : ∀ q r, PerMilleAt b p (n * 2) q r → (f q r).toNat = x) :
    (perMilleDouble p q r f).toNat = x :=
  hf _ _ (h.double hb hn hn')

theorem perMilleMore_spec {b p q r : UInt64} {f : UInt64 → UInt64 → UInt64} {n x : Nat}
    (hb : b.toNat < p.toNat) (hn : 0 < n) (hn' : n ≤ 1000) (h : PerMilleAt b p n q r)
    (hf : ∀ q r, PerMilleAt b p (n + 1) q r → (f q r).toNat = x) :
    (perMilleMore b p q r f).toNat = x :=
  hf _ _ (h.more hb hn hn')

theorem PerMilleAt.ceil {b p q r : UInt64} (h : PerMilleAt b p 1000 q r)
    (hb : b.toNat < p.toNat) :
    (if r = 0 then q else q + 1 : UInt64).toNat = (b.toNat * 1000 + p.toNat - 1) / p.toNat := by
  have hq := h.quot_lt hb (by decide)
  have hs := h.sum
  have hr := h.rem
  have hp : 0 < p.toNat := by omega
  symm
  split
  · rename_i h0; subst h0
    simp only [UInt64.reduceToNat, Nat.add_zero] at hs
    rw [show b.toNat * 1000 + p.toNat - 1 = (p.toNat - 1) + q.toNat * p.toNat by omega,
      Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (by omega)]
    omega
  · rename_i h0
    have h0' : r.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [show b.toNat * 1000 + p.toNat - 1 = (r.toNat - 1) + (q.toNat + 1) * p.toNat by
        rw [Nat.add_mul]; omega,
      Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (by omega)]
    omega

/-- `⌈b · 1000 / p⌉` for a budget `b` below its period `p`, by the binary digits
of 1000 after the first. -/
@[noinline] def perMilleBelow (b p : UInt64) : UInt64 :=
  perMilleDouble p 0 b fun q r => perMilleMore b p q r fun q r =>
  perMilleDouble p q r fun q r => perMilleMore b p q r fun q r =>
  perMilleDouble p q r fun q r => perMilleMore b p q r fun q r =>
  perMilleDouble p q r fun q r => perMilleMore b p q r fun q r =>
  perMilleDouble p q r fun q r => perMilleDouble p q r fun q r => perMilleMore b p q r fun q r =>
  perMilleDouble p q r fun q r => perMilleDouble p q r fun q r => perMilleDouble p q r fun q r =>
  if r = 0 then q else q + 1

theorem perMilleBelow_toNat {b p : UInt64} (hb : b.toNat < p.toNat) :
    (perMilleBelow b p).toNat = (b.toNat * 1000 + p.toNat - 1) / p.toNat := by
  have h1 : PerMilleAt b p 1 0 b := ⟨hb, by simp⟩
  refine perMilleDouble_spec hb (by decide) (by decide) h1 fun q r h => ?_
  refine perMilleMore_spec hb (by decide) (by decide) h fun q r h => ?_
  refine perMilleDouble_spec hb (by decide) (by decide) h fun q r h => ?_
  refine perMilleMore_spec hb (by decide) (by decide) h fun q r h => ?_
  refine perMilleDouble_spec hb (by decide) (by decide) h fun q r h => ?_
  refine perMilleMore_spec hb (by decide) (by decide) h fun q r h => ?_
  refine perMilleDouble_spec hb (by decide) (by decide) h fun q r h => ?_
  refine perMilleMore_spec hb (by decide) (by decide) h fun q r h => ?_
  refine perMilleDouble_spec hb (by decide) (by decide) h fun q r h => ?_
  refine perMilleDouble_spec hb (by decide) (by decide) h fun q r h => ?_
  refine perMilleMore_spec hb (by decide) (by decide) h fun q r h => ?_
  refine perMilleDouble_spec hb (by decide) (by decide) h fun q r h => ?_
  refine perMilleDouble_spec hb (by decide) (by decide) h fun q r h => ?_
  refine perMilleDouble_spec hb (by decide) (by decide) h fun q r h => ?_
  exact h.ceil hb

/-- A context's utilization in per-mille, held at 1001: a budget above its
period is already past what admission accepts. -/
def utilizationWord (b p : UInt64) : UInt64 :=
  if p = 0 then 0 else if b < p then perMilleBelow b p else if b = p then 1000 else 1001

theorem utilizationWord_toNat (b p : UInt64) :
    (utilizationWord b p).toNat = min (Bandwidth.mk b.toNat p.toNat).utilization 1001 := by
  unfold utilizationWord Bandwidth.utilization
  simp only [← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt]
  have hBase : (0 : UInt64).toNat = 0 := rfl
  rw [hBase]
  by_cases h0 : p.toNat = 0
  · rw [if_pos h0, if_neg (by omega)]; rfl
  · have hp : 0 < p.toNat := by omega
    rw [if_neg h0, if_pos hp]
    by_cases h1 : b.toNat < p.toNat
    · rw [if_pos h1, perMilleBelow_toNat h1]
      have : (b.toNat * 1000 + p.toNat - 1) / p.toNat < 1001 := by
        rw [Nat.div_lt_iff_lt_mul hp]; omega
      omega
    · rw [if_neg h1]
      by_cases h2 : b.toNat = p.toNat
      · rw [if_pos h2, h2, show p.toNat * 1000 + p.toNat - 1 = (p.toNat - 1) + 1000 * p.toNat by omega,
          Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (by omega)]; rfl
      · rw [if_neg h2]
        have : 1001 ≤ (b.toNat * 1000 + p.toNat - 1) / p.toNat := by
          rw [Nat.le_div_iff_mul_le hp]; omega
        rw [Nat.min_eq_right this]; rfl

/-- A sum of utilizations held at 1001. -/
@[inline] def cappedAdd (a u : UInt64) : UInt64 :=
  if 1000 < a + u then 1001 else a + u

theorem cappedAdd_toNat {a u : UInt64} {m n : Nat} (ha : a.toNat = min m 1001)
    (hu : u.toNat = min n 1001) : (cappedAdd a u).toNat = min (m + n) 1001 := by
  have h : (a + u).toNat = a.toNat + u.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  unfold cappedAdd
  simp only [UInt64.lt_iff_toNat_lt, h]
  have e : (1000 : UInt64).toNat = 1000 := rfl
  rw [e]
  split
  · show 1001 = _; omega
  · rw [h]; omega

end SeLe4n.Kernel
