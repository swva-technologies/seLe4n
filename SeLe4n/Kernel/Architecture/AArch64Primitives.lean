-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

/-!
# AArch64 primitives

Each declaration here is one AArch64 system instruction, issued in place by the
compiled kernel: an `@[extern c inline]` whose body is a `static inline`
function of `aarch64_primitives.h`, beside this file.  No Rust runs between the
kernel and the instruction, and no call is made.  Lean decides every operand:
the callers encode and check them, and the primitive only issues them.

A primitive that only acts answers the word `0` rather than `Unit`: its C
function returns a `uint8_t`, so the compiled C discards a scalar from a plain
call, which the kernel archive's dropped-value census
(`scripts/build_lean_aarch64_archive.py`) accepts; a unit boxed by an inline
expression would be refused.  A caller performs one with `perform`.

Every primitive is a `BaseIO` action, so the compiler keeps the calls in
program order and never drops one whose result is unused; each body is
`asm volatile` with a `memory` clobber, so the C compiler keeps it in order
against every load and store too.  `tests/CompiledReachGate.lean` refuses a
kernel extern that is not a `BaseIO` action.

The header is forced in front of every C file Lean generates (`moreLeancArgs`
in `lakefile.toml`, `compile_flags` in `scripts/build_lean_aarch64_archive.py`).
On a host build each body stops the program, so a host run that reaches one
fails instead of silently skipping the instruction.

The module imports nothing but `Init`: it states instructions, not kernel
policy, so a port to another architecture replaces this file and its header and
nothing else in it.
-/

namespace SeLe4n.Kernel.Architecture.AArch64

/-- The dense index of the core running this code: the first word of the
    per-core block that `TPIDR_EL1` points at, which the boot writes before the
    core runs any kernel code.  The index is not decoded from `MPIDR_EL1`:
    affinity ids need not be dense, so the boot maps them to indices. -/
@[extern c inline "sele4n_prim_current_core_index()"]
opaque currentCoreIndex : BaseIO UInt64

/-- `MRS Xt, CurrentEL`: the level the core runs at now, in bits [3:2] (WS-VZ
    VZ1.3).  Read after `boot.S` has chosen the kernel's level, it is that
    level: EL2 after an EL2 entry on a core with the host extensions, EL1 after
    the drop or an EL1 entry. -/
@[extern c inline "sele4n_prim_read_current_level()"]
opaque readCurrentLevel : BaseIO UInt64

/-- `MRS Xt, ID_AA64ISAR0_EL1`: the instruction-set attribute register, whose
    bits [59:56] say whether the outer-shareable TLB maintenance instructions
    (FEAT_TLBIOS) exist. -/
@[extern c inline "sele4n_prim_read_instruction_set_attributes0()"]
opaque readInstructionSetAttributes0 : BaseIO UInt64

/-- `DSB ISH`: completes every earlier maintenance instruction across the
    inner-shareable domain. -/
@[extern c inline "sele4n_prim_dsb_ish()"]
opaque dsbIsh : BaseIO UInt8

/-- `DSB OSH`: completes every earlier maintenance instruction across the
    outer-shareable domain. -/
@[extern c inline "sele4n_prim_dsb_osh()"]
opaque dsbOsh : BaseIO UInt8

/-- `ISB`: later instructions are fetched after every earlier change has
    taken effect. -/
@[extern c inline "sele4n_prim_isb()"]
opaque isb : BaseIO UInt8

/-- `TLBI VMALLE1IS`: every EL1&0 translation, every core of the
    inner-shareable domain. -/
@[extern c inline "sele4n_prim_tlbi_vmalle1is()"]
opaque tlbiVmalle1is : BaseIO UInt8

/-- `TLBI VAE1IS, Xt`: one page of one address space, inner-shareable. -/
@[extern c inline "sele4n_prim_tlbi_vae1is(#1)"]
opaque tlbiVae1is (operand : UInt64) : BaseIO UInt8

/-- `TLBI ASIDE1IS, Xt`: one address space, inner-shareable. -/
@[extern c inline "sele4n_prim_tlbi_aside1is(#1)"]
opaque tlbiAside1is (operand : UInt64) : BaseIO UInt8

/-- `TLBI VALE1IS, Xt`: the last-level entry of one page of one address space,
    inner-shareable. -/
@[extern c inline "sele4n_prim_tlbi_vale1is(#1)"]
opaque tlbiVale1is (operand : UInt64) : BaseIO UInt8

/-- `TLBI VMALLE1OS`: as `tlbiVmalle1is`, outer-shareable (FEAT_TLBIOS). -/
@[extern c inline "sele4n_prim_tlbi_vmalle1os()"]
opaque tlbiVmalle1os : BaseIO UInt8

/-- `TLBI VAE1OS, Xt`: as `tlbiVae1is`, outer-shareable (FEAT_TLBIOS). -/
@[extern c inline "sele4n_prim_tlbi_vae1os(#1)"]
opaque tlbiVae1os (operand : UInt64) : BaseIO UInt8

/-- `TLBI ASIDE1OS, Xt`: as `tlbiAside1is`, outer-shareable (FEAT_TLBIOS). -/
@[extern c inline "sele4n_prim_tlbi_aside1os(#1)"]
opaque tlbiAside1os (operand : UInt64) : BaseIO UInt8

/-- `TLBI VALE1OS, Xt`: as `tlbiVale1is`, outer-shareable (FEAT_TLBIOS). -/
@[extern c inline "sele4n_prim_tlbi_vale1os(#1)"]
opaque tlbiVale1os (operand : UInt64) : BaseIO UInt8

/-- Issue a primitive that only acts, discarding its word (always `0`). -/
@[inline] def perform (primitive : BaseIO UInt8) : BaseIO Unit := do
  let _ ← primitive
  pure ()

/-- The operand of a by-address TLBI: the ASID in bits [63:48] and the
    address's page number, bits [55:12], in bits [43:0].  Bits [47:44] (the
    TTL hint) stay zero. -/
@[inline] def vaAsidOperand (asid : UInt16) (vaddr : UInt64) : UInt64 :=
  (asid.toUInt64 <<< 48) ||| ((vaddr >>> 12) &&& 0x00000FFFFFFFFFFF)

/-- The operand of a by-ASID TLBI: the ASID in bits [63:48]. -/
@[inline] def asidOperand (asid : UInt16) : UInt64 :=
  asid.toUInt64 <<< 48

/-- Whether an `ID_AA64ISAR0_EL1` value reports FEAT_TLBIOS: its TLB field,
    bits [59:56], is nonzero. -/
@[inline] def tlbiosImplemented (isar0 : UInt64) : Bool :=
  (isar0 >>> 56) &&& 0xF != 0

/-- The ASID field of a by-address operand is the ASID, whatever the address:
    no address bit reaches bits [63:48]. -/
theorem vaAsidOperand_asid (asid : UInt16) (vaddr : UInt64) :
    vaAsidOperand asid vaddr >>> 48 = asid.toUInt64 := by
  unfold vaAsidOperand
  apply UInt64.toBitVec_inj.mp
  ext i hi
  simp only [UInt64.toBitVec_shiftRight, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_and]
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_and]
  have hc : (17592186044415#64).getLsbD (48 + i) = false := by
    rw [BitVec.getLsbD_ofNat]; simp only [Bool.and_eq_false_iff]; right
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 17592186044415 < 2 ^ 44 by decide)
      (Nat.pow_le_pow_right (by decide) (show 44 ≤ 48 + i by omega)))
  rw [hc]
  by_cases h : i < 16
  · simp [show 48 + i < 64 by omega, show ¬ (48 + i < 48) by omega, hi]
  · simp [show ¬ (48 + i < 64) by omega, BitVec.getLsbD_of_ge asid.toBitVec i (by omega)]

/-- A worked operand: ASID `0xCAFE`, page `0x12345`. -/
example : vaAsidOperand 0xCAFE 0x12345000 = 0xCAFE000000012345 := by decide

/-- The Cortex-A76's `ID_AA64ISAR0_EL1` TLB field is zero (no FEAT_TLBIOS);
    the fields beside it do not count. -/
example : tlbiosImplemented 0 = false ∧ tlbiosImplemented 0xF000000000000000 = false ∧
    tlbiosImplemented 0x00FFFFFFFFFFFFFF = false ∧ tlbiosImplemented 0x0100000000000000 = true := by
  decide

end SeLe4n.Kernel.Architecture.AArch64
