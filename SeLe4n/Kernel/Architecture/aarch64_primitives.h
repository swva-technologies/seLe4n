/*
 * seLe4n  - A Lean Microkernel
 * Copyright (C) 2026  Adam Hall
 * This program comes with ABSOLUTELY NO WARRANTY.
 * This is free software, and you are welcome to redistribute it
 * under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
 *
 * The bodies of the AArch64 primitives that
 * `SeLe4n/Kernel/Architecture/AArch64Primitives.lean` declares as
 * `@[extern c inline]`.  Each is one system instruction (or one instruction
 * and the load it names), so the compiled kernel issues it in place, with no
 * call and no Rust in between.  Lean decides every operand.
 *
 * Every C file Lean generates is compiled with this header forced in front:
 * `moreLeancArgs` in `lakefile.toml` for host builds, and `compile_flags` in
 * `scripts/build_lean_aarch64_archive.py` for the kernel archive.
 *
 * Each body is `asm volatile` with a `memory` clobber, so the C compiler keeps
 * it in program order against every load and store; Lean keeps the calls in
 * order because each primitive is a `BaseIO` action.  A host build has none
 * of these instructions: there each primitive stops the program, so a host
 * run that reaches one fails loudly instead of doing nothing.
 */
#pragma once

/* A primitive that only acts answers 0: the kernel archive's dropped-value
 * census accepts a discarded scalar call, not an inline comma expression. */
#include <stdint.h>

#if defined(__aarch64__)

#define SELE4N_PRIM_ASM(text) __asm__ volatile(text ::: "memory")
#define SELE4N_PRIM_ASM_OPERAND(text, op) __asm__ volatile(text :: "r"(op) : "memory")

/* The dense index of the core running this code: the first word of the
 * per-core block that TPIDR_EL1 points at.  The boot writes each core's index
 * there before the core runs any kernel code. */
static inline uint64_t sele4n_prim_current_core_index(void) {
  uint64_t block, index;
  __asm__ volatile("mrs %0, tpidr_el1" : "=r"(block) :: "memory");
  __asm__ volatile("ldr %0, [%1]" : "=r"(index) : "r"(block) : "memory");
  return index;
}

/* CurrentEL: the level the core runs at now, in bits [3:2]. */
static inline uint64_t sele4n_prim_read_current_level(void) {
  uint64_t value;
  __asm__ volatile("mrs %0, CurrentEL" : "=r"(value) :: "memory");
  return value;
}

static inline uint64_t sele4n_prim_read_instruction_set_attributes0(void) {
  uint64_t value;
  __asm__ volatile("mrs %0, id_aa64isar0_el1" : "=r"(value) :: "memory");
  return value;
}

static inline uint8_t sele4n_prim_dsb_ish(void) { SELE4N_PRIM_ASM("dsb ish"); return 0; }
static inline uint8_t sele4n_prim_dsb_osh(void) { SELE4N_PRIM_ASM("dsb osh"); return 0; }
static inline uint8_t sele4n_prim_isb(void) { SELE4N_PRIM_ASM("isb"); return 0; }

static inline uint8_t sele4n_prim_tlbi_vmalle1is(void) { SELE4N_PRIM_ASM("tlbi vmalle1is"); return 0; }
static inline uint8_t sele4n_prim_tlbi_vae1is(uint64_t op) { SELE4N_PRIM_ASM_OPERAND("tlbi vae1is, %0", op); return 0; }
static inline uint8_t sele4n_prim_tlbi_aside1is(uint64_t op) { SELE4N_PRIM_ASM_OPERAND("tlbi aside1is, %0", op); return 0; }
static inline uint8_t sele4n_prim_tlbi_vale1is(uint64_t op) { SELE4N_PRIM_ASM_OPERAND("tlbi vale1is, %0", op); return 0; }

/* The outer-shareable forms need FEAT_TLBIOS; Lean reads ID_AA64ISAR0_EL1
 * and halts before issuing one on a core without it. */
static inline uint8_t sele4n_prim_tlbi_vmalle1os(void) {
  SELE4N_PRIM_ASM(".arch_extension tlb-rmi\n\ttlbi vmalle1os\n\t.arch_extension notlb-rmi");
  return 0;
}
static inline uint8_t sele4n_prim_tlbi_vae1os(uint64_t op) {
  SELE4N_PRIM_ASM_OPERAND(".arch_extension tlb-rmi\n\ttlbi vae1os, %0\n\t.arch_extension notlb-rmi", op);
  return 0;
}
static inline uint8_t sele4n_prim_tlbi_aside1os(uint64_t op) {
  SELE4N_PRIM_ASM_OPERAND(".arch_extension tlb-rmi\n\ttlbi aside1os, %0\n\t.arch_extension notlb-rmi", op);
  return 0;
}
static inline uint8_t sele4n_prim_tlbi_vale1os(uint64_t op) {
  SELE4N_PRIM_ASM_OPERAND(".arch_extension tlb-rmi\n\ttlbi vale1os, %0\n\t.arch_extension notlb-rmi", op);
  return 0;
}

#else

static inline uint64_t sele4n_prim_current_core_index(void) { __builtin_trap(); }
static inline uint64_t sele4n_prim_read_current_level(void) { __builtin_trap(); }
static inline uint64_t sele4n_prim_read_instruction_set_attributes0(void) { __builtin_trap(); }
static inline uint8_t sele4n_prim_dsb_ish(void) { __builtin_trap(); }
static inline uint8_t sele4n_prim_dsb_osh(void) { __builtin_trap(); }
static inline uint8_t sele4n_prim_isb(void) { __builtin_trap(); }
static inline uint8_t sele4n_prim_tlbi_vmalle1is(void) { __builtin_trap(); }
static inline uint8_t sele4n_prim_tlbi_vae1is(uint64_t op) { (void)op; __builtin_trap(); }
static inline uint8_t sele4n_prim_tlbi_aside1is(uint64_t op) { (void)op; __builtin_trap(); }
static inline uint8_t sele4n_prim_tlbi_vale1is(uint64_t op) { (void)op; __builtin_trap(); }
static inline uint8_t sele4n_prim_tlbi_vmalle1os(void) { __builtin_trap(); }
static inline uint8_t sele4n_prim_tlbi_vae1os(uint64_t op) { (void)op; __builtin_trap(); }
static inline uint8_t sele4n_prim_tlbi_aside1os(uint64_t op) { (void)op; __builtin_trap(); }
static inline uint8_t sele4n_prim_tlbi_vale1os(uint64_t op) { (void)op; __builtin_trap(); }

#endif
