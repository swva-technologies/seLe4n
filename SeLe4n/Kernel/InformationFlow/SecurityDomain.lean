-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Prelude

/-! # Security domains

The label space of the N-domain policies (`SeLe4n.Kernel.InformationFlow.Policy`). -/

namespace SeLe4n.Kernel

-- ============================================================================
-- WS-E5/H-04: Security domains
-- ============================================================================

/-- WS-E5/H-04: security domain identifier, a machine word.

Domain 0 is conventionally the lowest (most public) domain. The compiled kernel
compares and exports the word; `id` is the proof view. -/
structure SecurityDomain where
  word : UInt64
  deriving DecidableEq

/-- WS-G1: Hash instance for HashMap/HashSet keying. -/
@[inline] instance : Hashable SecurityDomain where
  hash a := hash a.word

namespace SecurityDomain

/-- The domain's number. -/
@[inline] def id (d : SecurityDomain) : Nat := d.word.toNat

/-- The public (lowest) domain. -/
def lowest : SecurityDomain := ⟨0⟩

/-- WS-H14d: Construct a SecurityDomain from a Nat, reduced to a word. -/
@[inline] def ofNat (n : Nat) : SecurityDomain := ⟨UInt64.ofNat n⟩

/-- WS-H14d: Project a SecurityDomain to its number. -/
@[inline] def toNat (d : SecurityDomain) : Nat := d.id

/-- WS-H14d: SecurityDomain roundtrip — construct then project, for a number
that fits the word. -/
theorem toNat_ofNat {n : Nat} (h : n < 2 ^ 64) : (SecurityDomain.ofNat n).toNat = n := by
  simp only [toNat, id, ofNat, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

/-- WS-H14d: SecurityDomain roundtrip — project then reconstruct. -/
theorem ofNat_toNat (d : SecurityDomain) : SecurityDomain.ofNat d.toNat = d := by
  simp only [toNat, id, ofNat, UInt64.ofNat_toNat]

/-- WS-H14d: SecurityDomain injectivity, on numbers that fit the word. -/
theorem ofNat_injective {n₁ n₂ : Nat} (h₁ : n₁ < 2 ^ 64) (h₂ : n₂ < 2 ^ 64)
    (h : SecurityDomain.ofNat n₁ = SecurityDomain.ofNat n₂) : n₁ = n₂ := by
  rw [← toNat_ofNat h₁, h, toNat_ofNat h₂]

/-- WS-H14d: SecurityDomain extensionality. -/
theorem ext {a b : SecurityDomain} (h : a.id = b.id) : a = b := by
  cases a; cases b; exact congrArg _ (UInt64.toNat_inj.mp h)

end SecurityDomain

/-- WS-H14a: EquivBEq for SecurityDomain. -/
instance : EquivBEq SecurityDomain := ⟨⟩
/-- WS-H14a: LawfulBEq for SecurityDomain. -/
instance : LawfulBEq SecurityDomain where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
/-- WS-H14a: LawfulHashable for SecurityDomain. -/
instance : LawfulHashable SecurityDomain where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

end SeLe4n.Kernel
