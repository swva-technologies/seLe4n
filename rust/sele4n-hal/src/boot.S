// seLe4n ARM64 Boot Assembly
//
// Entry point for the kernel, linked at 0x80000 above the base of RAM
// (`link.ld`; the `config.txt` the image build writes pins the firmware's
// `kernel_address` to it).  The image is not position-independent, so
// `_start` first checks it runs where it was linked and halts if not
// (Step 0.75).  The loader jumps to _start with:
//   x0 = DTB pointer (physical address of device tree blob)
//   x1-x3 = reserved (zero)
//
// Boot sequence:
//   0. Reach the kernel's level (`.L_enter_el1`): an EL1 entry stays at
//       EL1; an EL2 entry (the RPi5 firmware's) stays at EL2 as the host
//       when the core has the Virtualization Host Extensions and drops to
//       EL1h when it has not; an entry at EL3 or any other level halts
//   0.5 Trap FP/SIMD at EL0 and the kernel's level (CPACR_EL1 := 0)
//   1. Read MPIDR_EL1 — park all cores except core 0
//   2. Save DTB pointer in callee-saved register (x19)
//   3. Zero the BSS section
//   4. Set up the kernel stack
//   5. Branch to Rust entry point (rust_boot_main)

.section .text.boot, "ax"
.global _start
.global secondary_entry

_start:
    // =====================================================================
    // The arm64 Image header (Linux `Documentation/arch/arm64/booting.rst`,
    // WS-BP BP8.1).  `_start` is the image's first byte, so the header is
    // its first 64 bytes: a branch past them, then the words a
    // Linux-protocol loader reads — QEMU's `-kernel` places an image carrying
    // this header at `text_offset` above the base of RAM and passes the
    // device tree in x0 (it passes nothing to a headerless one), and the
    // Raspberry Pi firmware reads it too.  `text_offset` is 512 KiB on every
    // board (`link.ld` asserts `ORIGIN(RAM) == RAM_BASE + 0x80000`);
    // `image_size` is the memory the image owns from `_start`, its NOLOAD
    // stacks and Lean heap included (`__kernel_image_size`), so a loader
    // places nothing inside it; `flags` = little-endian, 4 KiB pages.  The
    // branch is the only instruction that runs before the drop to EL1, and
    // it writes no register.  `build.rs` (`IMAGE_HEADER`) pins every word.
    // =====================================================================
    b       .L_image_body           // code0: branch past the header
    .word   0                       // code1
    .quad   0x80000                 // text_offset
    .quad   __kernel_image_size     // image_size
    .quad   0x2                     // flags: little-endian, 4 KiB pages
    .quad   0                       // res2
    .quad   0                       // res3
    .quad   0                       // res4
    .word   0x644d5241              // magic: "ARM\x64"
    .word   0                       // res5
.L_image_body:
    // =====================================================================
    // Step 0: reach the kernel's level before anything else runs.  The
    // Raspberry Pi 5 firmware enters a 64-bit kernel at EL2; QEMU's `virt`
    // machine enters at EL1, or at EL2 with `virtualization=on`.
    // `.L_enter_el1` returns at EL2 (an EL2 entry on a core with the
    // Virtualization Host Extensions, HCR_EL2.{E2H,TGE} = {1,1}) or at EL1
    // (every other entry), with x0 (the DTB pointer) intact and the entry
    // level in x9, or halts this PE if it was entered at EL3 or an
    // unrecognised level.
    //
    // It runs FIRST because the FP trap below is written to a register
    // whose NAME depends on the level: at EL2 with HCR_EL2.E2H = 1 an
    // access spelled `cpacr_el1` is redirected to CPTR_EL2 (ARM ARM
    // D8.2.30, the VHE register redirection), and E2H resets to an
    // architecturally UNKNOWN value — so a write made before the drop
    // could land in the very register `.L_enter_el1` then overwrites,
    // leaving CPACR_EL1 at its UNKNOWN reset value and FP untrapped at
    // EL1 (the v0.36.2 audit).  After the routine E2H is known: 0 at EL1,
    // 1 at EL2.  `build.rs` (`scan_el1_entry`) requires
    // this call to be the first item of both entries and pins the
    // routine's body.
    // =====================================================================
    bl      .L_enter_el1

    // =====================================================================
    // Step 0.5: trap FP/SIMD at EL0 and the kernel's level.  At EL1
    // `cpacr_el1` names CPACR_EL1; at EL2 the routine has set E2H, so it
    // names CPTR_EL2, whose FPEN field has CPACR_EL1's layout and meaning
    // for EL0 and EL2 (ARM ARM D19.2.30, D19.2.32) — the same write traps
    // the same accesses at either level.
    //
    // CPACR_EL1 := 0 sets FPEN (and ZEN / SMEN) to 0b00: every FP, SIMD,
    // SVE and SME access at EL0 or the kernel's level traps (ARM ARM
    // D19.2.30; CPTR_EL2.FPEN under E2H, D19.2.32).  The
    // kernel is built FP-free (aarch64-unknown-none-softfloat), so the
    // trap costs it nothing, and a stray FP instruction becomes a halt
    // (`halt_if_kernel_origin`) instead of a silent clobber of the
    // interrupted thread's q0-q31, which the trap frame does not save.
    // No encoding traps EL1 alone, so EL0 FP traps too until threads
    // carry an FP context (WS-BP BP7); until then an EL0 access is
    // delivered as a userException fault.  The ISB makes the write take
    // effect before the next instruction.  `build.rs`
    // (`scan_fp_trap_prologue`) requires these two statements to follow
    // the `.L_enter_el1` call in both boot entries and refuses any other
    // write to CPACR_EL1.
    // =====================================================================
    msr     cpacr_el1, xzr
    isb
    mov     x20, x9                 // x20 = the level the firmware entered at

    // =====================================================================
    // Step 0.75: the image must run at its link address.
    //
    // The image is linked for one address (`link.ld`'s ORIGIN) and is not
    // position-independent: the boot map (`mmu::IMAGE_ORIGIN`), the
    // exception vectors' and every function pointer's absolute addresses,
    // and the BSS/stack symbols all assume it.  A loader that places it
    // elsewhere — the firmware's default 64-bit `kernel_address` (0x200000)
    // plus the header's `text_offset`, say — would otherwise run on until
    // the first absolute address and fail silently or corrupt memory.  So
    // compare where `_start` actually is (`adr`, PC-relative) with where it
    // was linked (built in x11 from the `movz`/`movk` absolute relocations of
    // `_start`, which the static link resolves — no data word in the text,
    // which `check_fp_simd_free_objects.py` refuses) and halt this PE
    // deterministically on any
    // difference, before BSS is zeroed or a byte of RAM is written.  The
    // UART is not initialised yet, so the halt is silent: a `wfe` loop at
    // `.L_load_address_mismatch`.
    // =====================================================================
    adr     x10, _start             // x10 = where the image runs
    movz    x11, #:abs_g3:_start    // x11 = where it was linked
    movk    x11, #:abs_g2_nc:_start
    movk    x11, #:abs_g1_nc:_start
    movk    x11, #:abs_g0_nc:_start
    cmp     x10, x11
    b.ne    .L_load_address_mismatch

    // =====================================================================
    // Step 1: Core ID check — only cluster-0 core-0 proceeds
    //
    // AK5-I (R-HAL-M02 / MEDIUM): Mask Aff0|Aff1|Aff2 = bits [23:0]. A
    // core whose cluster ID is non-zero but whose per-cluster core number
    // is 0 (e.g., {Aff1=1, Aff0=0} on symmetric BCM2712, or {Aff2=1,
    // Aff0=0} on an asymmetric variant) would previously pass this check
    // because only Aff0 was examined. BCM2712's exact mapping is not
    // fully documented, so we mask all three low-affinity fields — this
    // is strictly more conservative than either Aff1-only or Aff2-only
    // masks and is the safe default.
    //
    // Mask 0x00FFFFFF = bits [23:0]. Bits 24 (MT) and 30 (U) are
    // INTENTIONALLY excluded — they are not part of the core identifier.
    //
    // AN8-B (H-18): The mask is pulled from the Rust `.rodata` symbol
    // `MPIDR_CORE_ID_MASK_SYM` (cpu.rs) via `adrp` + `ldr` instead of an
    // assembly-side literal. This keeps the Rust constant as the single
    // source of truth — any future edit to `MPIDR_CORE_ID_MASK` in Rust
    // automatically propagates here without manual assembly updates.
    // The `build.rs` scanner rejects any regression to the old
    // `mov x2, #0xFFFF ; movk x2, #0xFF, lsl #16` literal pattern.
    // =====================================================================
    mrs     x1, mpidr_el1
    adrp    x2, MPIDR_CORE_ID_MASK_SYM
    ldr     x2, [x2, :lo12:MPIDR_CORE_ID_MASK_SYM]
    and     x1, x1, x2              // x1 = MPIDR & MPIDR_CORE_ID_MASK
    cbnz    x1, .L_secondary_spin   // If not cluster 0 core 0, park

    // =====================================================================
    // Step 2: Save DTB pointer (x0) in callee-saved register
    // =====================================================================
    mov     x19, x0                 // x19 = DTB pointer (preserved across calls)

    // =====================================================================
    // Step 3: Zero BSS section
    //
    // __bss_start and __bss_end are defined in the linker script (link.ld).
    // BSS must be zeroed before any Rust code runs (static variables rely
    // on zero initialization).
    // =====================================================================
    adrp    x0, __bss_start         // x0 = page-aligned address of BSS start
    add     x0, x0, :lo12:__bss_start
    adrp    x1, __bss_end           // x1 = page-aligned address of BSS end
    add     x1, x1, :lo12:__bss_end

.L_bss_zero_loop:
    cmp     x0, x1                  // Check if we've reached the end
    b.ge    .L_bss_done
    stp     xzr, xzr, [x0], #16    // Store 16 bytes of zeros, advance
    b       .L_bss_zero_loop

.L_bss_done:
    // =====================================================================
    // WS-SM SM0.M (closes SMP-M3): Zero the SMP secondary-core stacks.
    //
    // The `.smp_stacks` region (link.ld) is `(NOLOAD)` and therefore not
    // zeroed by the BSS sweep above.  This was harmless while SMP was
    // off by default and secondaries never entered; SM1 landed the PSCI
    // bring-up and SM5.I (v0.32.142) made SMP the default, so the
    // zeroing is now load-bearing rather than defensive — without it
    // the stale RAM contents are observable to secondary cores after
    // PSCI CPU_ON.  Closed structurally here rather than relying on the
    // "secondaries never enter" runtime invariant.
    //
    // Cost on Cortex-A76: 192 KiB / 16 B = 12 288 stp instructions ≈
    // 12 K cycles at one-issue-per-cycle for stp xzr, xzr — negligible
    // compared to the rest of the boot pipeline.
    // =====================================================================
    adrp    x0, __smp_secondary_stacks_bottom
    add     x0, x0, :lo12:__smp_secondary_stacks_bottom
    adrp    x1, __smp_secondary_stack_top
    add     x1, x1, :lo12:__smp_secondary_stack_top

.L_smp_stacks_zero_loop:
    cmp     x0, x1
    b.ge    .L_smp_stacks_done
    stp     xzr, xzr, [x0], #16
    b       .L_smp_stacks_zero_loop

.L_smp_stacks_done:
    // =====================================================================
    // Step 4: Set up kernel stack
    //
    // __stack_top is defined in the linker script, pointing to the top of
    // a 64 KiB stack region. Stack grows downward on AArch64.
    // =====================================================================
    adrp    x0, __stack_top
    add     x0, x0, :lo12:__stack_top

    // Ensure 16-byte alignment (AArch64 SP must be 16-byte aligned)
    // BEFORE the value reaches SP.  `AND (immediate)` accepts SP as its
    // destination but NOT as its source operand (ARM ARM C6.2.13:
    // `AND <Xd|SP>, <Xn>, #imm`), so `and sp, sp, #~0xF` does not
    // assemble.  Masking in the general register also means SP is never
    // transiently misaligned: with SCTLR_EL1.SA set, the first
    // SP-relative access after a misaligned `mov sp, xN` would raise an
    // SP alignment fault before the mask could run.
    and     x0, x0, #~0xF
    mov     sp, x0                  // SP = top of kernel stack

    // PR #904 (`v0.36.41`): SP_EL0 = this PE's fault stack top (core 0's is
    // the first slot's top), held there for as long as the PE runs in the
    // kernel, so a kernel-origin synchronous exception or SError — the
    // kernel's own fault, a stack overflow into the guard page below
    // included — has a stack to halt on (`vectors.S` switches to it with `msr spsel, #0`).
    adrp    x10, __fault_stacks_bottom
    add     x10, x10, :lo12:__fault_stacks_bottom
    add     x10, x10, #0x4000       // + (core 0 + 1) * FAULT_STACK_SIZE
    msr     sp_el0, x10

    // =====================================================================
    // Step 5: Branch to Rust boot entry point
    //
    // rust_boot_main(dtb_ptr: u64, entry_el: u64) -> ! defined in boot.rs;
    // `entry_el` is the CurrentEL value `.L_enter_el1` reported, which
    // decides the PSCI conduit (`psci::select_conduit`).
    // =====================================================================
    mov     x0, x19                 // x0 = DTB pointer (first argument)
    mov     x1, x20                 // x1 = entry CurrentEL (second argument)
    bl      rust_boot_main          // Call Rust entry point

    // rust_boot_main should never return, but if it does:
    b       .L_secondary_spin

// =========================================================================
// Secondary core spin loop — park non-primary cores
//
// Secondary cores enter a low-power WFE loop. Multi-core support (SMP) is
// implemented in WS-SM (tracked in
// docs/planning/SMP_MULTICORE_COMPLETION_PLAN.md). The AN9-J scaffolding
// (DEF-R-HAL-L20) is the substrate; WS-SM activates and verifies it.
// To wake a secondary core, write to a mailbox and issue SEV.
//
// AK5-N (R-HAL-L9 / R-HAL-L16): Wake-storm risk is latent because the
// current kernel never issues SEV; any future WFE-aware spinlock must
// ensure secondary cores gate on a mailbox value before exiting WFE so a
// spurious SEV (or SEVL) does not cause all secondary cores to race into
// boot simultaneously. Documented here until WS-SM SM3 ships per-core
// parking mailboxes alongside the verified TicketLock primitive.
// =========================================================================
.L_secondary_spin:
    wfe
    b       .L_secondary_spin

// Step 0.75's halt: the image was loaded somewhere other than its link
// address.  Nothing has been written; the PE parks with interrupts masked.
.L_load_address_mismatch:
    wfe
    b       .L_load_address_mismatch

// =========================================================================
// AN9-J (DEF-R-HAL-L20): Secondary-core entry point
//
// PSCI CPU_ON (psci.rs::cpu_on) jumps here on each secondary core after
// the primary issues `hvc #0` with PSCI function id 0xC4000003.  The
// firmware sets up x0 = context_id (passed as the third PSCI argument).
//
// x0 is the core's block (`core_block`): the boot core wrote it, with the
// stacks this core runs on, before `CPU_ON`.
//
// Responsibilities:
//   1. Mask interrupts (DAIF = 0xF) so the secondary cannot take an
//      asynchronous trap before its trap-frame storage is set up.
//   2. Check the block (Step 1.5), then take its kernel stack, fault stack
//      and TPIDR_EL1 from it (Step 2).  The stacks are a slot of the
//      per-core range on the Lean-linked image, and the `.smp_stacks` slots
//      in a build without the Lean kernel; the entry reads either the same
//      way.
//   3. Branch to `rust_secondary_main(block)` which performs the remaining
//      per-core initialisation (MMU, GIC, ready-flag spin).
//
// Each secondary core is responsible for its own MMU + GIC bring-up
// inside `rust_secondary_main`; this assembly stub is purely the
// entry-point shim PSCI requires.
//
// AN9-J test discipline: the `bring_up_secondaries` host stub does
// NOT call this function (it cannot — there is no actual core to wake
// on host).  The symbol is reachable only via the production-build
// PSCI HVC path on aarch64 firmware.
// =========================================================================
secondary_entry:
    // Step 0: reach the kernel's level before anything else runs on this
    // PE.  PSCI CPU_ON enters the target at the level of the CPU_ON
    // caller (DEN0022D): EL2 when the boot core stayed at EL2, EL1 when it
    // runs at EL1, and an EL1 entry leaves this PE's EL2 state to the
    // firmware as it does on the boot core.  Every PE takes the same
    // routine as the boot core, so a secondary entered at EL2 configures
    // its own EL2 exactly as the boot core did — and takes it first, for
    // the reason `_start`'s Step 0 gives.
    // x0 (the PSCI context_id) survives it.
    bl      .L_enter_el1

    // Step 0.5: trap FP/SIMD at EL0 and the kernel's level.  The
    // register is per-PE and
    // PSCI CPU_ON gives no guarantee about its value; see `_start`'s
    // Step 0.5.
    msr     cpacr_el1, xzr
    isb

    // Step 1: mask all maskable interrupts.  PSCI returns with DAIF
    // unset on some firmwares; do not assume.  Also mandatory before
    // the Step 1.5 invalid-context_id halt so the halt loop cannot be
    // interrupted into a partially-initialised state.
    msr     daifset, #0xf

    // =====================================================================
    // Step 1.5: the PSCI context is this core's block, which the boot core
    // wrote before `CPU_ON` and cleaned to the point of coherency (this PE
    // reads it with its MMU off).  Checked BEFORE anything is loaded from it:
    // inside the range the boot set up (`core_block::CORE_RANGE`: `[base,
    // base + bytes)`, base 0 while there is none), on the block's 64-byte
    // alignment, and naming itself (`PerCpuData.block_self`, offset 8).  A
    // context that fails any of them parks this PE in `.L_secondary_invalid`
    // before it writes SP, SP_EL0 or TPIDR_EL1 — the entry no longer
    // computes a stack from the context, so no context can steer one onto
    // another core's memory.  `smp::validate_secondary_context_id` checks it
    // again in Rust.
    // =====================================================================
    adrp    x3, CORE_RANGE
    add     x3, x3, :lo12:CORE_RANGE
    ldr     x4, [x3]                 // range base
    ldr     x5, [x3, #8]             // range bytes
    cbz     x4, .L_secondary_invalid // no range: nothing was started
    subs    x6, x0, x4
    b.lo    .L_secondary_invalid     // below the range
    cmp     x6, x5
    b.hs    .L_secondary_invalid     // at or past its end
    tst     x0, #63
    b.ne    .L_secondary_invalid     // not a block's alignment
    ldr     x7, [x0, #8]             // PerCpuData.block_self
    cmp     x7, x0
    b.ne    .L_secondary_invalid     // not a block the boot wrote
    // Translation on before any other read and before any store: with its
    // caches off this core reads memory, not the boot core's cache, and the
    // boot core cleaned exactly two things there before CPU_ON
    // (`core_block::make_visible_to_starting_cores`): the range record, whose
    // last four words are the boot core's translation, and this block's entry
    // words.  The build script refuses any other read on this path.
    ldp     x8, x9, [x3, #32]        // TTBR0, TCR
    ldp     x10, x11, [x3, #48]      // MAIR, SCTLR
    mrs     x12, s3_0_c0_c7_0        // ID_AA64MMFR0_EL1
    and     x12, x12, #0xF           // this PE's PARange
    ubfx    x13, x9, #32, #3         // the recorded TCR.IPS
    cmp     x12, x13
    b.lo    .L_secondary_invalid     // the tables name addresses this PE cannot
    tlbi    vmalle1                  // no translation left from before reset
    ic      iallu                    // nor an instruction line
    dsb     nsh
    isb
    msr     mair_el1, x10
    msr     tcr_el1, x9
    msr     ttbr0_el1, x8
    msr     ttbr1_el1, xzr
    dsb     ish
    isb
    msr     sctlr_el1, x11
    isb

    // Step 2: the stacks and TPIDR_EL1 the block names: SP = its kernel
    // stack top (offset 16), SP_EL0 = its fault stack top (offset 24) — every
    // PE holds SP_EL0 there while it runs at the kernel's level, so a fault
    // the kernel takes has a stack (PR #904) — and TPIDR_EL1 = the block, so
    // `mrs xN, tpidr_el1` names this core from the first Rust instruction.
    ldr     x2, [x0, #16]
    // Align in the general register before the value reaches SP: `AND
    // (immediate)` cannot take SP as its source operand.
    and     x2, x2, #~0xF
    mov     sp, x2
    ldr     x2, [x0, #24]
    msr     sp_el0, x2
    msr     tpidr_el1, x0

    // Step 3: jump to Rust per-core init with the block address.
    //
    // Note: x0 already holds context_id from the PSCI calling
    // convention (DEN0022D §5.1.7), so no register reshuffle is
    // needed — Rust's `extern "C"` ABI takes the first argument in x0.
    bl      rust_secondary_main

    // rust_secondary_main is `-> !` so this should be unreachable.
    // If we ever fall through, halt the core in a low-power loop.
    b       .L_secondary_spin

// =========================================================================
// A PSCI context that is no core's block: park.  DAIF was masked at the top
// of `secondary_entry`, and nothing was written from the context, so this PE
// left no state behind; the boot core's readiness wait counts it short.
// =========================================================================
.L_secondary_invalid:
    wfe
    b       .L_secondary_invalid

// =========================================================================
// WS-BP BP5.5 / WS-VZ VZ1.4: reach the kernel's level from whichever
// level the firmware chose.
//
// Called by `bl` as each entry's first action, ahead of the FP prologue (a
// `cpacr_el1` write at EL2 may denote CPTR_EL2 — see `_start`'s Step 0), with
// no stack (the stack pointer of the level it returns at is UNKNOWN until
// the caller sets it).  Clobbers x9, x10 and x30; preserves every other
// general register, so x0 — the DTB pointer on `_start`, the PSCI
// context_id on `secondary_entry` — reaches the caller unchanged.  `eret`
// writes no general register.  Returns in x9 the CurrentEL value it was
// entered at (#0x4 or #0x8): the PSCI conduit depends on it
// (`psci::select_conduit`) — an EL1 entry calls the EL2 firmware by `hvc`,
// an EL2 entry calls EL3 by `smc` whichever level it then runs at.
//
// CurrentEL[3:2] is the level (ARM ARM D19.2.29):
//   0b01 (#0x4) EL1 — return, at EL1;
//   0b10 (#0x8) EL2 — the registers every EL2 path writes, then:
//       ID_AA64MMFR1_EL1.VH (bits 11:8) not 0 — the core has the
//           Virtualization Host Extensions: stay at EL2 as the host
//           (HCR_EL2.{E2H,TGE} = {1,1}) and return there;
//       otherwise — configure EL2 for a non-virtualised EL1 and `eret` to
//           the caller at EL1h;
//   otherwise       — EL3 (or a value no architecture defines): halt.
// Interrupts are masked first, at every level: nothing below installs a
// vector table, so an exception taken here would have nowhere to go.
//
// Written on every EL2 entry (their layouts do not depend on E2H):
//   CNTVOFF_EL2 := 0: the virtual counter equals the physical one.  Under
//                  E2H/TGE the offset is not applied to EL2&0 reads at all
//                  (ARM ARM D11.1.2); it is zeroed for the EL1 a later
//                  guest runs at.
//   VPIDR_EL2 / VMPIDR_EL2 := MIDR_EL1 / MPIDR_EL1: an EL1 read of MIDR or
//                  MPIDR returns these when EL2 exists, and their reset
//                  values are UNKNOWN — the core-id check in `_start` and
//                  every `current_core_id` read depend on the real MPIDR
//                  when the kernel runs at EL1.  At EL2 the reads return
//                  the real registers.
//   MDCR_EL2    := HPMN = PMCR_EL0.N when a PMU is implemented
//                  (ID_AA64DFR0_EL1.PMUVer not 0 or 0xF), else 0; every
//                  trap bit 0, so the kernel's PMU (`profiling.rs`) and
//                  debug accesses are not trapped, and every counter is
//                  the kernel's at either level.
//
// The EL1 path (no host extensions), each register in its non-VHE layout:
//   HCR_EL2     := RW (bit 31) alone.  EL1 is AArch64; TSC = 0, so an
//                  EL1 `smc` reaches the EL3 firmware; E2H = 0 (the
//                  non-VHE layout every register below is written in, made
//                  effective by the `isb` before CPTR_EL2); VM = 0 (no
//                  stage 2); IMO/FMO/AMO = 0, so IRQ, FIQ and SError are
//                  taken at EL1, where the kernel's vectors are.
//   CPTR_EL2    := 0x33FF.  TFP (bit 10) = 0, so FP/SIMD is not trapped to
//                  EL2 and the CPACR_EL1 trap the prologue set is the one
//                  that fires — an EL0 FP access must reach EL1's vectors,
//                  not an EL2 with no handler.  TTA, TAM and TCPAC are 0.
//                  Bits 13:12, 9:8 and 7:0 are written 1: on the
//                  Cortex-A76 (no SVE, no SME) TZ (bit 8) and TSM (bit 12)
//                  are RES1 with the rest.
//   CNTHCTL_EL2 := EL1PCTEN | EL1PCEN (0x3): EL1 reads the physical counter
//                  and owns the physical timer (`timer.rs`), untrapped.
//   SCTLR_EL1   := 0x30D00800: its RES1 bits, MMU and caches off,
//                  little-endian (EE = E0E = 0).  Its reset value is
//                  UNKNOWN on an EL2 entry and the kernel runs with
//                  translation off until `init_mmu` writes the whole
//                  register.
//   SPSR_EL2    := 0x3C5: M = EL1h (0b0101), D, A, I, F masked.
//   ELR_EL2     := x30: the `eret` returns to the instruction after the
//                  caller's `bl`, now at EL1.
//
// The EL2 path (host extensions present), each register in its E2H layout:
//   HCR_EL2     := E2H (bit 34) | RW (bit 31) | TGE (bit 27).  E2H puts the
//                  EL2&0 translation regime (two ranges, ASIDs) in place of
//                  EL2's own and redirects the EL1 register names the
//                  kernel uses to their EL2 registers (ARM ARM D8.2.30:
//                  SCTLR, TCR, TTBR0/1, MAIR, VBAR, ESR, ELR, SPSR, FAR,
//                  CPACR -> CPTR_EL2, CNTKCTL -> CNTHCTL_EL2, the
//                  physical timer -> CNTHP, INTID 26); TGE routes every
//                  EL0 exception and every interrupt to EL2 and makes the
//                  EL1 TLB operations act on the EL2&0 regime.  VM = 0 (no
//                  stage 2).  The `isb` makes E2H effective before the
//                  writes below, which are in its layouts.
//   CPTR_EL2    := 0: FPEN (bits 21:20) = 0b00 traps FP/SIMD at EL0 and
//                  EL2, as CPACR_EL1 := 0 does at EL1 (the prologue's
//                  `cpacr_el1` write reaches this register again); ZEN,
//                  SMEN, TTA, TAM and TCPAC are 0.
//   CNTHCTL_EL2 := 0: EL0 reads no counter and owns no timer, as
//                  CNTKCTL_EL1 := 0 says at EL1 (`cpu.rs` writes it again
//                  through `cntkctl_el1`); the EL2 kernel's own accesses
//                  are never trapped.
//   SCTLR_EL2   := 0x30D00800: its E2H-layout RES1 bits, MMU and caches
//                  off, little-endian, as SCTLR_EL1 above.
//   No `eret`: the routine returns at EL2 by `ret`.  The kernel sets
//   VBAR_EL2 through the `vbar_el1` name when it installs its vectors.
//
// `build.rs` (`scan_el1_entry`) pins both sequences item for item and
// refuses a write to any EL2 register anywhere else.
// =========================================================================
.L_enter_el1:
    msr     daifset, #0xf
    mrs     x9, currentel
    cmp     x9, #0x4
    b.ne    .L_enter_el1_from_el2
    ret
.L_enter_el1_from_el2:
    cmp     x9, #0x8
    b.ne    .L_unsupported_el
    msr     cntvoff_el2, xzr
    mrs     x9, midr_el1
    msr     vpidr_el2, x9
    mrs     x9, mpidr_el1
    msr     vmpidr_el2, x9
    mov     x10, xzr
    mrs     x9, s3_0_c0_c5_0         // ID_AA64DFR0_EL1 (op0 3, op1 0, CRn 0, CRm 5, op2 0)
    ubfx    x9, x9, #8, #4
    cbz     x9, .L_enter_el1_mdcr
    cmp     x9, #0xf
    b.eq    .L_enter_el1_mdcr
    mrs     x10, pmcr_el0
    ubfx    x10, x10, #11, #5
.L_enter_el1_mdcr:
    msr     mdcr_el2, x10
    mrs     x9, s3_0_c0_c7_1         // ID_AA64MMFR1_EL1 (op0 3, op1 0, CRn 0, CRm 7, op2 1)
    ubfx    x9, x9, #8, #4
    cbnz    x9, .L_enter_el1_stay_el2
    mov     x9, #0x80000000
    msr     hcr_el2, x9
    isb
    mov     x9, #0x33ff
    msr     cptr_el2, x9
    mov     x9, #0x3
    msr     cnthctl_el2, x9
    mov     x9, #0x0800
    movk    x9, #0x30d0, lsl #16
    msr     sctlr_el1, x9
    mov     x9, #0x3c5
    msr     spsr_el2, x9
    msr     elr_el2, x30
    mov     x9, #0x8
    eret
.L_enter_el1_stay_el2:
    mov     x9, #0x88000000
    movk    x9, #0x4, lsl #32
    msr     hcr_el2, x9
    isb
    msr     cptr_el2, xzr
    msr     cnthctl_el2, xzr
    mov     x9, #0x0800
    movk    x9, #0x30d0, lsl #16
    msr     sctlr_el2, x9
    isb
    mov     x9, #0x8
    ret

// Entered at EL3 or an unrecognised level: this kernel neither runs at EL3
// nor knows how to leave it, so the PE halts here with interrupts masked.
.L_unsupported_el:
    wfe
    b       .L_unsupported_el
