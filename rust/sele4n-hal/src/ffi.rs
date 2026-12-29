// SPDX-License-Identifier: GPL-3.0-or-later
//! FFI Bridge: Lean kernel → Rust HAL
//!
//! AG7-A: `#[no_mangle] pub extern "C"` wrappers exposing HAL functions to the
//! Lean kernel via `@[extern]` declarations. Each function has a corresponding
//! Lean declaration in `SeLe4n/Platform/FFI.lean`.
//!
//! ## Function groups
//!
//! Only the symbols the compiled Lean kernel links are exported; each is
//! named in a `@[extern]` declaration that the image's archive references.
//! They fall into: the commit-coupled tick shadow, sharing-domain TLB and
//! instruction-cache maintenance, the boot console, the SGI send, the
//! shootdown round seam, the fatal halt, the boot RAM and region maps, the
//! syscall return frame, the core id and per-core statistics, the
//! context-switch record and remote stall, the entry word buffers and user
//! word capture, the physical-write apply, the translation install, and the
//! context and FP staging and restore.
//!
//! ## Safety
//!
//! All functions wrap safe or internally-unsafe HAL operations. The `extern "C"`
//! ABI ensures stable calling convention for Lean FFI linkage.
//!
//! ## Panic discipline (AK5-M / R-HAL-M11)
//!
//! The workspace `Cargo.toml` sets `panic = "abort"` for `dev` and `release`
//! profiles (AK5-A). Any panic crossing an `extern "C"` boundary is therefore
//! a deterministic abort — NOT undefined behavior. A panic in any FFI
//! entry point here halts the kernel, which is the correct behavior for
//! invariant violations: a corrupted kernel state is safer to stop than to
//! continue with unpredictable behavior.
//!
//! The compile-time guard below enforces that the `panic = "abort"`
//! workspace policy remains in effect. If a downstream user ever tries to
//! re-enable unwinding for a release or dev build, the compile will fail
//! with a clear diagnostic rather than silently producing UB at runtime.
//!
//! Note: cargo test still uses `panic = "unwind"` on stable so
//! `#[should_panic]` tests work. The guard below is gated on
//! `not(debug_assertions)` so it ONLY fires in release builds — test and
//! dev builds (which both have `debug_assertions = true`) bypass it even
//! when compiled with unwind.

// AK5-M compile-time guard:
//
// `cfg(panic = "abort")` is true only when the *currently-compiling* profile
// has `panic = "abort"` — which the workspace `Cargo.toml` sets for dev and
// release but CANNOT set for `cargo test` (Rust's stable test harness forces
// unwind so `#[should_panic]` works).
//
// **WS-RR RR7.24 (register finding 12): the condition is the target, not the
// profile.**  This used to read `not(debug_assertions)` as a stand-in for "a
// release build of the image", and `cargo test --release` is a release build
// that is not the image: cargo inherits `debug_assertions = false` from the
// release profile and forces `panic = unwind` for the test harness, so both
// conjuncts held and the crate refused to compile.  The panic-hang plan's
// definition of done asks for `cargo test --workspace --release` five times
// over and for `ITER_OVERRIDE=1000 cargo test --release …`; neither could ever
// have run.
//
// The fact the guard is about is the **bare-metal image**: a `no_std` kernel
// has no unwinder, so `panic = "abort"` is not a preference there but a
// requirement, and the value of the guard is its actionable message rather
// than the link error that would follow.  `target_os = "none"` names exactly
// that build (`aarch64-unknown-none-softfloat`) and nothing else — no host profile, test
// or otherwise, can satisfy it, and no test profile can suppress it on the
// target.
//
// In practice: if anyone ever edits Cargo.toml to remove `panic = "abort"`
// from `[profile.release]`, the cross build fires with the message below;
// `scripts/test_aarch64_cross_build.sh` is the lane that would see it.
#[cfg(all(target_os = "none", not(panic = "abort")))]
compile_error!(
    "seLe4n HAL requires panic = \"abort\" for the bare-metal target: a no_std \
     kernel has no unwinder. See rust/Cargo.toml [profile.release] and AK5-A in \
     the WS-AN AN9 portfolio (closed at v0.30.11; see docs/REGISTERED_DEBT.md)."
);

// ============================================================================
// AG7-A-i: Timer FFI export
// ============================================================================

/// Advance the global tick counter by one — the commit-coupled shadow
/// advance (PR #880 follow-up).
///
/// Called by the Lean per-core run-loop entry (`perCoreTimerTickEntry`)
/// **iff** the just-committed step advanced the model clock
/// (`machine.timer`) — the boot core's committed success arm and nothing
/// else; the flag the entry branches on is definitionally the committed
/// state's clock delta (`perCoreTimerTickStepWithClockAdvance_flag_def`),
/// computed inside the same atomic state commit (`modifyGetKernelState`),
/// under the kernel-entry lock the ISR already holds around the Lean call.
/// The shadow therefore tracks the model clock exactly on every arm:
/// pre-readiness ticks run no entry, non-boot cores and fail-closed
/// entries report no advance, and a failed entry can no longer leave the
/// shadow one ahead (the residual the invocation-coupled design carried).
///
/// This is the sole live-path incrementer of `TICK_COUNT` (AI1-C/M-26
/// single path, owner relocated from the boot-core ISR invocation);
/// the timer re-arm stays re-arm-only, and
/// `timer::per_core_timer_tick_isr` no longer touches the counter.
/// Lock-free (one atomic fetch-add), so calling it from Lean while the
/// kernel-entry lock is held violates no lock-ordering rule.
///
/// Semantics + single-authority are pinned in `timer.rs`'s test module
/// (the shared timer-state mutex lives there, so the assertions cannot
/// race the other timer-state tests).
/// Lean binding: `SeLe4n.Platform.FFI.ffiTimerAdvanceTickCount`
#[no_mangle]
pub extern "C" fn ffi_timer_advance_tick_count() -> crate::lean_runtime::Obj {
    let _ = crate::timer::increment_tick_count();
    crate::lean_runtime::base_io_unit()
}

// ============================================================================
// WS-SM SM1.E.4 — Sharing-domain-routed TLBI FFI exports
// ============================================================================
//
// The Lean kernel calls these FFI exports through the typed
// `Architecture.tlbiForSharing` wrapper, which encodes the
// (SharingDomain, TlbInvalidation) pair as a tag + operand pair
// suitable for C-callable transmission.
//
// Discriminant encoding (matches `SeLe4n.Kernel.Architecture` Lean
// wrapper; pinned by `tests/SmpFoundationsSuite.lean` runtime checks):
//
//   domain_tag : 0 = Inner, 1 = Outer
//   op_tag     : 0 = Vmalle1, 1 = Vae1, 2 = Aside1, 3 = Vale1
//   asid       : 16-bit ASID (RES0 for Vmalle1)
//   vaddr      : page-aligned VA (RES0 for Vmalle1, Aside1)
//
// **Fail-closed contract**: unknown tags PANIC rather than silently
// falling back.  Audit-pass-1 reasoning: the FFI is a security
// boundary; silent fallbacks (e.g., "unknown op → no-op") create
// silent correctness violations because the caller assumed the TLB
// was invalidated.  Per the project's `panic = "abort"` release
// profile, the panic halts the kernel — the correct response to a
// corrupted FFI ABI call.  A well-formed Lean caller using
// `Architecture.tlbiForSharing` cannot reach the panic arm because
// the tag-encoding theorems (`SharingDomain.toTag_in_range`,
// `TlbInvalidation.toOpTag_in_range`) prove every emitted tag is
// in-range at the Lean type level.
//
// The decoder helpers below are factored out as `Option`-returning
// pure functions so unit tests can verify their behaviour (including
// the failure paths) without crossing the FFI boundary, which Rust
// edition 2021 treats as `non-unwinding panic. aborting.` even
// under the test profile.

/// **WS-SM SM1.E.4 audit-pass-1**: Decode an FFI `domain_tag` into a
/// typed `SharingDomain`, returning `None` on out-of-range input.
///
/// This is the testable inner form of the FFI dispatcher's first
/// stage.  Calling `ffi_tlbi_for_sharing(2, _, _, _)` would panic
/// (the FFI wrapper does `match decode_sharing_domain_tag(tag) {
/// Some => use, None => panic! }`); calling
/// `decode_sharing_domain_tag(2)` directly returns `None` cleanly
/// so tests can exercise the rejection path without crashing the
/// test runner (panic-across-`extern "C"` is `non-unwinding panic.
/// aborting.` under Rust edition 2021).
#[inline]
const fn decode_sharing_domain_tag(tag: u32) -> Option<crate::tlb::SharingDomain> {
    match tag {
        0 => Some(crate::tlb::SharingDomain::Inner),
        1 => Some(crate::tlb::SharingDomain::Outer),
        _ => None,
    }
}

/// **WS-SM SM1.E.4 audit-pass-1**: Decode an FFI `(op_tag, asid, vaddr)`
/// triple into a typed `TlbInvalidation`, returning `None` on
/// out-of-range `op_tag`.
///
/// Testable inner form of the FFI dispatcher's second stage.  See
/// `decode_sharing_domain_tag` for the rationale.
///
/// The unused operands for each variant are simply ignored: the
/// resulting `TlbInvalidation::Vmalle1` (op_tag=0) discards both
/// `asid` and `vaddr`; `Aside1` discards `vaddr`.  This matches the
/// Lean-side `TlbInvalidation.toAsid` / `toVaddr` semantics which
/// return `0` for unused fields.
#[inline]
const fn decode_tlb_invalidation_tag(
    op_tag: u32,
    asid: u16,
    vaddr: u64,
) -> Option<crate::tlb::TlbInvalidation> {
    // WS-SM SM7.B: single source of truth shared with the per-descriptor
    // handler retire path (`shootdown.rs`), so the FFI dispatcher and the
    // handler decode operands identically.
    crate::tlb::decode_tlb_invalidation(op_tag, asid, vaddr)
}

/// **WS-SM SM1.E.4**: Sharing-domain-routed TLBI dispatcher FFI export.
///
/// Routes the Lean-side `Architecture.tlbiForSharing` call to one of
/// the eight IS/OS TLBI variants based on `domain_tag` and `op_tag`.
/// See the module-level comment above for the discriminant encoding.
///
/// `asid` and `vaddr` are consumed only by the variants that need them;
/// `Vmalle1` ignores both, `Aside1` ignores `vaddr`.  The Lean caller
/// passes `0` for unused fields.
///
/// # Panics
///
/// Panics (which under `panic = "abort"` aborts the kernel) if either
/// `domain_tag >= 2` or `op_tag >= 4`.  Both bounds are structurally
/// guaranteed by the Lean-side typed `Architecture.tlbiForSharing`
/// wrapper via `SharingDomain.toTag_in_range` and
/// `TlbInvalidation.toOpTag_in_range`, so a well-formed Lean caller
/// never trips them — the panics are defense-in-depth against FFI
/// ABI corruption.
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiTlbiForSharing`
#[no_mangle]
pub extern "C" fn ffi_tlbi_for_sharing(
    domain_tag: u32,
    op_tag: u32,
    asid: u16,
    vaddr: u64,
) -> crate::lean_runtime::Obj {
    // Audit-pass-1: fail-closed on unknown tags.  Silent fallback
    // (the pre-audit behaviour) violated the kernel's correctness
    // contract — the caller assumed the TLB was invalidated.
    let domain = match decode_sharing_domain_tag(domain_tag) {
        Some(d) => d,
        None => panic!(
            "WS-SM SM1.E.4: ffi_tlbi_for_sharing: domain_tag must be \
             0 (Inner) or 1 (Outer), got {}",
            domain_tag
        ),
    };
    let op = match decode_tlb_invalidation_tag(op_tag, asid, vaddr) {
        Some(o) => o,
        None => panic!(
            "WS-SM SM1.E.4: ffi_tlbi_for_sharing: op_tag must be 0..=3 \
             (Vmalle1=0, Vae1=1, Aside1=2, Vale1=3), got {}",
            op_tag
        ),
    };
    // The initiator leaves an address space the flush retires first, by the
    // rule every flush follows (`shootdown::leave_retired_translation`): a
    // collapsed lane's full flush retires every ASID.
    crate::shootdown::leave_retired_translation(op_tag, asid);
    crate::shootdown::note_flush(op_tag, asid);
    crate::tlb::tlbi_for_sharing(domain, op);
    crate::lean_runtime::base_io_unit()
}

// ============================================================================
// WS-SM SM1.F.6 — SGI primitive FFI exports
// ============================================================================
//
// The send-SGI export Lean calls.  It forwards directly to
// `gic::send_sgi`, which emits
// `dsb ish` BEFORE the GICD_SGIR write per SM1.F.8 / ARM ARM B2.7.5,
// so prior kernel-state writes are observable on every IS-domain PE
// before the SGI fires on the receiver.

/// **WS-SM SM1.F.6**: Send an SGI to one or more target CPU
/// interfaces by explicit bitmask.
///
/// `target_mask` — 8-bit bitmask of target CPU interfaces (bit i =
/// CPU i).  On RPi5 only bits 0..3 are meaningful.
/// `intid` — SGI INTID (`0..15`).
///
/// Forwards to [`crate::gic::send_sgi`], inheriting the panic-on-
/// out-of-range-INTID contract.  Panics here cross the FFI boundary
/// as a clean abort under `panic = "abort"` (production) or unwind
/// (test); both halt the kernel rather than corrupt the GIC.
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiSendSgi`
#[no_mangle]
pub extern "C" fn ffi_send_sgi(target_mask: u8, intid: u8) -> crate::lean_runtime::Obj {
    crate::gic::send_sgi(target_mask, intid);
    crate::lean_runtime::base_io_unit()
}

// ============================================================================
// WS-SM SM7.A.3 — TLB-shootdown acknowledgment-flag FFI exports
// ============================================================================
//
// The Lean ↔ Rust seam for the per-core [`crate::shootdown::SHOOTDOWN_ACK`]
// slots — the runtime realisation of the Lean model's
// `TlbShootdownState.shootdownAck` vector, refined by SM7.F.3 into a
// monotone *acknowledged round generation* per core.
//
// The generation compared here is the **runtime** one, allocated from
// [`crate::shootdown::SHOOTDOWN_ROUND_SEQ`] under the round lock: a
// target has serviced the round iff `acked_gen[c] >= that round's
// runtime generation`.  It is deliberately NOT the Lean
// `TlbShootdownState.roundGeneration` (PR #854 review P1), which orders
// *commits* rather than hardware rounds and keys the SM7.F.3 window
// drain.  Passing the commit-time generation into this channel is
// precisely what let a newer round's acknowledgments certify an older
// round nobody had executed, so the two must not be equated here.  The
// SM7.B protocol calls these
// through the typed `CoreId` wrappers in
// `SeLe4n/Kernel/Concurrency/Runtime.lean` (`shootdownAckRound` /
// `shootdownSelfServiceRound`), whose `Fin numCores` argument typing
// makes the panic arms below structurally unreachable from well-typed
// kernel code (`shootdownAck_ffi_core_in_range` on the Lean side).
//
// Bound checks run in `u64` space BEFORE the `usize` cast (the same
// defense as `ffi_per_core_irq_count`: a hypothetical 32-bit port must
// not truncate an out-of-range probe onto an in-range slot).  Unlike
// the informational stats accessors, out-of-range here PANICS
// (fail-closed): a silently ignored ack-set would hang the initiator's
// wait loop, and an aliased one would falsely acknowledge a core whose
// TLB may still hold the stale entry — the SMP-C4 hazard itself.
// A panic inside an `extern "C"` frame aborts (no unwind across the C
// ABI) — the desired halt-don't-corrupt behaviour in production, but
// untestable via `#[should_panic]`, so the check lives in the ordinary
// Rust inner form below (unwinds normally under host tests).

/// **WS-SM SM7.A.3** (testable inner form): the fail-closed u64-space
/// core-id validation shared by every shootdown FFI export.  Returns
/// the in-range `usize` index; panics (production: aborts at the FFI
/// boundary) on out-of-range input.
#[inline]
fn shootdown_core_id_checked(core_id: u64, caller: &str) -> usize {
    assert!(
        core_id < crate::shootdown::SHOOTDOWN_ACK.len() as u64,
        "WS-SM SM7.A.3: {}: core_id {} out of range",
        caller,
        core_id
    );
    core_id as usize
}

/// **WS-SM SM7.B.7 + SM7.F.3**: The cooperative round-lock acquire's
/// self-service arm — if this core has not yet acknowledged the
/// currently published round, flush its own TLB and acknowledge that
/// round.  Returns `1` when it serviced a round, `0` when nothing was
/// outstanding.
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiShootdownSelfServiceRound`
#[no_mangle]
pub extern "C" fn ffi_shootdown_self_service_round(core_id: u64) -> u64 {
    crate::shootdown::self_service_round(shootdown_core_id_checked(
        core_id,
        "ffi_shootdown_self_service_round",
    )) as u64
}

/// **WS-SM SM7.B.7**: Try to acquire THE global shootdown-round lock
/// (the CAS try-lock behind the Lean `ShootdownRoundLockId`; `1` =
/// acquired, `0` = held by an in-flight round).  Never blocks — the
/// Lean caller's cooperative loop interleaves retries with servicing
/// its own pending shootdown obligation (see
/// `shootdown.rs::SHOOTDOWN_ROUND_LOCK` for why a blocking acquire
/// would deadlock into the wait-timeout panic).  The winner must
/// bracket the entire hardware round — reset, SGI fires, local TLBI,
/// all-acked wait — and release only after `all_acked`.
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiShootdownRoundLockTryAcquire`
#[no_mangle]
pub extern "C" fn ffi_shootdown_round_lock_try_acquire() -> u64 {
    crate::shootdown::round_lock_try_acquire() as u64
}

/// **WS-SM SM7.F.3** (PR #854 review P1): allocate the next runtime
/// shootdown round generation.
///
/// Called by the Lean seam immediately **after** it acquires the round
/// lock, so the allocation order is the hardware execution order — which
/// is what the monotone `acked_gen >= gen` wait requires.  Using the
/// model's commit-time generation here instead would let a round that
/// committed earlier but executed later be certified by the acks of a
/// round that committed later and executed first.  Fails closed on wrap.
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiShootdownAllocateRoundGeneration`
#[no_mangle]
pub extern "C" fn ffi_shootdown_allocate_round_generation() -> u64 {
    crate::shootdown::allocate_round_generation()
}

/// **WS-SM SM7.B.7**: Release the global shootdown-round lock —
/// **only** after the initiator observed all-acked.
///
/// The timeout path is not a second caller. It retains the lock
/// permanently: a target that never certified its invalidation leaves a
/// stale translation, so every other core's round must block rather
/// than run alongside it, and holding the lock is what quarantines the
/// subsystem. Releasing here — which this contract permitted until the
/// PR #854 review, and which the runtime did until v0.32.130 — reopens
/// the mailbox for the next round while that translation is still live.
///
/// A caller written to this contract must treat a timeout as terminal
/// (`halt_fail_closed`), never as a path that unwinds.
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiShootdownRoundLockRelease`
#[no_mangle]
pub extern "C" fn ffi_shootdown_round_lock_release() -> crate::lean_runtime::Obj {
    crate::shootdown::round_lock_release();
    crate::lean_runtime::base_io_unit()
}

/// **WS-SM SM0.H + SM7.B.6/B.7 (PR #854 review)**: broadcast `haltAll`
/// to every other PE, then park this one. **Never returns.**
///
/// This is what the shootdown barriers call. Parking only the detecting
/// core leaves the rest of the machine running against a TLB that core
/// has just declared it could not clean — the hazard the barrier exists
/// to stop — so the halt has to be system-wide to be a barrier at all.
///
/// **The fatal record**: `code` is the Lean kernel's reason
/// (`SeLe4n.Platform.FFI.FatalCode`), recorded before the halt
/// (`fatal::FatalReason::LeanKernel`); the Lean kernel prints nothing, so a
/// debug build prints the code here.
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiFatalHaltAll`
#[no_mangle]
pub extern "C" fn ffi_fatal_halt_all(code: u64) -> ! {
    let _ = crate::fatal::record(crate::fatal::FatalReason::LeanKernel, [code, 0, 0, 0]);
    crate::kprintln!("[FATAL] the Lean kernel stopped: reason ", code);
    crate::gic::halt_all()
}

/// **WS-BP BP4.6**: extend the boot identity map over `[base, base + size)` as
/// Normal RAM and widen the cacheable window to match
/// ([`crate::mmu::extend_boot_ram_map`]).
///
/// The verified Lean boot calls it once per RAM region outside the kernel's
/// reserved extent (WS-BP BP7.10), of the configuration the device tree selected — before the boot state is
/// installed and before any secondary exists.  A refusal is a disagreement
/// between the verified map and the tables this image built, which no caller
/// can recover from, so it halts the system rather than returning: a kernel
/// that went on would hand out untypeds over memory it cannot address.
///
/// The region allocator's map of the extension is reserved separately, by
/// [`ffi_reserve_region_map`], which the boot calls next.
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiExtendBootRamMap`
#[no_mangle]
pub extern "C" fn ffi_extend_boot_ram_map(base: u64, size: u64) -> crate::lean_runtime::Obj {
    if let Err(refusal) = crate::mmu::extend_boot_ram_map(base, size) {
        crate::kprintln!(
            "[boot] FATAL: the boot map refuses RAM [",
            crate::uart::hex(base),
            ", +",
            crate::uart::hex(size),
            "): ",
            refusal
        );
        crate::gic::halt_all();
    }
    crate::lean_runtime::base_io_unit()
}

/// Reserve the region allocator's map of one RAM extension from physical RAM
/// ([`crate::region::register_reserved_map`]), as seL4 reserves its boot-time
/// kernel structures: `[covered_base, covered_base + covered_size)` is the
/// part of the extension its untyped covers, and the map takes the pages from
/// `map_base` up to the extension's end.  On every extension but the last,
/// `map_base` is the untyped's end; on the last, the root server's four pages
/// lie between them (`Platform.untypedExtentsOf`, WS-SX SX5.1), which no
/// untyped covers and the map does not describe.  The layout is
/// the verified boot's (`Platform.Boot.RegionMapReservation`); this checks it
/// rather than trusting it.
///
/// The verified Lean boot calls it right after [`ffi_extend_boot_ram_map`] for
/// the same extension, before any untyped exists.  The map is then kernel-only:
/// the thread-memory decodes refuse every page of it
/// ([`crate::region::thread_ram_covered`]).  A reservation that does not fit —
/// not page-aligned, outside the mapped RAM, or meeting covered RAM or another
/// reservation — halts the system rather than truncating the map, since a map
/// that covered less than its untyped would leave carved ranges unfindable.
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiReserveRegionMap`
#[no_mangle]
pub extern "C" fn ffi_reserve_region_map(
    covered_base: u64,
    covered_size: u64,
    map_base: u64,
) -> crate::lean_runtime::Obj {
    // SAFETY: the boot calls this once per extension, before any untyped
    // exists and before any secondary runs; `register_reserved_map` checks
    // that both ranges are mapped RAM before it writes the map's pages.
    let reserved = unsafe {
        crate::region::register_reserved_map(
            covered_base as usize,
            covered_size as usize,
            map_base as usize,
        )
    };
    if let Err(fault) = reserved {
        crate::kprintln!(
            "[boot] FATAL: the region map refuses RAM [",
            crate::uart::hex(covered_base),
            ", +",
            crate::uart::hex(covered_size),
            ") with its map at ",
            crate::uart::hex(map_base),
            ": ",
            fault
        );
        crate::gic::halt_all();
    }
    crate::lean_runtime::base_io_unit()
}

/// **WS-SM SM7.B.5 + B.6 + SM7.F.3**: Bounded acquire-poll for round
/// generation `gen` acknowledged — spins up to `timeout_ticks`
/// generic-timer ticks.  Returns `1` on observed all-acked-for-`gen`,
/// `0` on a genuine timeout (the Lean caller's fail-closed panic
/// trigger).
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiShootdownWaitAllAcked`
#[no_mangle]
pub extern "C" fn ffi_shootdown_wait_all_acked(
    gen: u64,
    initiator: u64,
    online_mask: u64,
    timeout_ticks: u64,
) -> u64 {
    crate::shootdown::wait_all_acked_bounded(
        gen,
        shootdown_core_id_checked(initiator, "ffi_shootdown_wait_all_acked"),
        online_mask,
        timeout_ticks,
    ) as u64
}

/// **WS-SM SM7.B.2**: The online-core bitmask (bit `c` ⇔ core `c`
/// IRQ-serviceable; boot core always set) — the Lean entry's SGI target
/// mask (the SM7.A PR #838 P1 online-targets obligation).  Backed by
/// `smp::CORE_IRQ_READY` (published after `enable_irq`), not the
/// `CORE_READY` release handshake (PR #839 review P1).
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiShootdownOnlineMask`
#[no_mangle]
pub extern "C" fn ffi_shootdown_online_mask() -> u64 {
    crate::shootdown::online_mask()
}

/// **WS-SM SM7.B (debt (1))**: begin publishing the round's operand set
/// into the per-descriptor mailbox — bumps the seqlock to
/// writers-in-progress.  The initiator calls this under the global round
/// lock, BEFORE it fires the `.tlbShootdownReq` SGIs (the `dsb ish` in
/// `send_sgi` orders the publish before any target can take the SGI).
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiShootdownPublishBegin`
#[no_mangle]
pub extern "C" fn ffi_shootdown_publish_begin() -> crate::lean_runtime::Obj {
    crate::shootdown::publish_begin_in(&crate::shootdown::SHOOTDOWN_OPS);
    crate::lean_runtime::base_io_unit()
}

/// **WS-SM SM7.B (debt (1))**: write one operand at slot `index` into the
/// mailbox (the initiator loops over the round's collapsed operands).
/// The `op_tag` matches the Lean `TlbInvalidation.toOpTag`; out-of-range
/// indices are dropped (the commit collapses an over-length round to a
/// single `vmalle1`).
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiShootdownPublishSlot`
#[no_mangle]
pub extern "C" fn ffi_shootdown_publish_slot(
    index: u64,
    op_tag: u32,
    asid: u16,
    vaddr: u64,
) -> crate::lean_runtime::Obj {
    crate::shootdown::publish_slot_in(
        &crate::shootdown::SHOOTDOWN_OPS,
        index as usize,
        crate::shootdown::ShootdownOp {
            op_tag,
            asid,
            vaddr,
        },
    );
    crate::lean_runtime::base_io_unit()
}

/// **WS-SM SM7.B (debt (1)) + SM7.F.3**: commit the publish of `len`
/// operands belonging to round generation `gen` — bumps the seqlock to
/// stable (Release), then publishes the generation.  `len` above capacity
/// collapses to one `vmalle1`; `len == 0` leaves the mailbox empty
/// (handler falls back to `vmalle1`).
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiShootdownPublishCommit`
#[no_mangle]
pub extern "C" fn ffi_shootdown_publish_commit(len: u64, gen: u64) -> crate::lean_runtime::Obj {
    crate::shootdown::publish_commit_in(&crate::shootdown::SHOOTDOWN_OPS, len as usize, gen);
    crate::lean_runtime::base_io_unit()
}

// ============================================================================
// WS-RA: syscall return-frame mailbox FFI export
// ============================================================================

/// **WS-RA** (plan §3.3): publish the syscall return frame (`x0`-`x5`)
/// into the calling core's slot of
/// [`crate::svc_dispatch::RETURN_FRAMES`].
///
/// Called by `syscallDispatchCrossCoreEntry` immediately after its atomic
/// commit; `dispatch_svc` reads the slot back inside the same
/// `with_kernel_entry` critical section and hands the frame to the trap
/// layer for the `x0`-`x5` writeback.  Same-core writer and reader, so
/// the slot needs no cross-core ordering (see `ReturnFrameMailbox`).
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiSyscallReturnFrame`
#[no_mangle]
pub extern "C" fn ffi_syscall_return_frame(
    x0: u64,
    x1: u64,
    x2: u64,
    x3: u64,
    x4: u64,
    x5: u64,
) -> crate::lean_runtime::Obj {
    // Deliberately the SAME core-id source as the mailbox's reader
    // (`dispatch_svc` keys both its entry-lock bracket and its
    // `return_frame_read_in` on `per_cpu::current_core_id_from_tpidr()`).
    // One source, no two-sources-agree obligation — the v0.33.39 audit's
    // unification, with the source corrected by the PR #866 round-2
    // review: `cpu::current_core_id()` is the *packed* MPIDR affinity
    // (Aff1:Aff0), whose own contract forbids array indexing — on a
    // second-cluster core it reads e.g. `0x100`, which
    // `return_frame_publish_in`'s bounds assert turns into an abort on
    // every syscall from that core.  The TPIDR-derived id is the
    // validated logical index (`core_id < coreCount`, checked at boot by
    // `check_per_cpu_invariants`) and is the SAME space as the
    // `executingCore : Fin numCores` the Lean dispatch identifies the
    // caller by (`ffi_current_core_id` below reads it), so writer,
    // reader, and the kernel's own caller identification agree by
    // construction.
    let core = crate::per_cpu::current_core_id_from_tpidr() as usize;
    crate::svc_dispatch::return_frame_publish_in(
        &crate::svc_dispatch::RETURN_FRAMES,
        core,
        [x0, x1, x2, x3, x4, x5],
    );
    crate::lean_runtime::base_io_unit()
}

// ============================================================================
// WS-SM SM1.B.5 (closes SMP-M4): per-CPU core-id FFI export
// ============================================================================

/// **WS-SM SM1.B.5**: return the calling core's id, read from
/// `TPIDR_EL1` on aarch64.
///
/// Routes through `per_cpu::current_core_id_from_tpidr` so the
/// Lean kernel can identify which core it is running on without
/// reading MPIDR + masking.  The Lean side wraps the raw `u64`
/// return in a typed `CoreId = Fin numCores` via the
/// `Concurrency.currentCoreId : BaseIO CoreId` definition; that
/// wrapper performs the `core_id < numCores` range check (which
/// always succeeds under the post-boot invariants enforced by
/// `check_per_cpu_invariants`).
///
/// **Range invariant**: the returned value satisfies
/// `result < PlatformBinding.coreCount`.  On aarch64 this is enforced
/// by `check_per_cpu_invariants()` (verifying every slot's `core_id`
/// matches its array index, where the index is itself
/// `< MAX_SECONDARY_CORES + 1 = coreCount`).  On host the function
/// returns 0 deterministically.
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiCurrentCoreId`.
#[no_mangle]
pub extern "C" fn ffi_current_core_id() -> u64 {
    crate::per_cpu::current_core_id_from_tpidr()
}

// ============================================================================
// WS-SM SM1.I.4 — Per-core stats FFI exports
// ============================================================================
//
// Read accessors so a future hardware-side debug interface (or a
// Lean-side verified read API) can sample per-core counters without
// reaching into the static array directly.  All accessors return 0
// for out-of-range `core_id`; the inner-form `record_*` writers are
// not exposed via FFI because the production write path is the
// `handle_irq_per_core` Rust-side entry.

/// **WS-SM SM1.I.4**: read a specific core's total IRQ count.
///
/// Returns a Relaxed snapshot of the per-core `irq_count` counter.
/// Out-of-range `core_id` returns 0.
///
/// **Defense-in-depth narrowing**: the FFI accepts `u64` but the
/// inner accessor takes `usize`.  Sele4n's only target is aarch64
/// (64-bit, `usize == u64`), so the cast is identity in practice;
/// however, a hypothetical 32-bit port would truncate `core_id` to
/// `u32` and could silently alias an out-of-range probe (e.g.,
/// `core_id = 0x1_0000_0001` truncated to `1`) to an in-range slot.
/// We perform the bound check in `u64` space FIRST so the
/// out-of-range contract holds regardless of `usize` width.
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiPerCoreIrqCount`.
#[no_mangle]
pub extern "C" fn ffi_per_core_irq_count(core_id: u64) -> u64 {
    if core_id >= crate::per_cpu_stats::PER_CPU_STATS.len() as u64 {
        return 0;
    }
    crate::per_cpu_stats::irq_count_for(core_id as usize)
}

/// **WS-SM SM1.I.4**: read a specific core's timer-tick count.
///
/// Subset of `irq_count` (timer PPI INTID 30 only).  Same
/// defense-in-depth `u64` bound check as `ffi_per_core_irq_count`.
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiPerCoreTimerTickCount`.
#[no_mangle]
pub extern "C" fn ffi_per_core_timer_tick_count(core_id: u64) -> u64 {
    if core_id >= crate::per_cpu_stats::PER_CPU_STATS.len() as u64 {
        return 0;
    }
    crate::per_cpu_stats::timer_tick_count_for(core_id as usize)
}

/// **WS-SM SM1.I.4**: read a specific core's SGI count.
///
/// Subset of `irq_count` (SGI INTIDs 0..15 only).  Same
/// defense-in-depth `u64` bound check as `ffi_per_core_irq_count`.
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiPerCoreSgiCount`.
#[no_mangle]
pub extern "C" fn ffi_per_core_sgi_count(core_id: u64) -> u64 {
    if core_id >= crate::per_cpu_stats::PER_CPU_STATS.len() as u64 {
        return 0;
    }
    crate::per_cpu_stats::sgi_count_for(core_id as usize)
}

/// **WS-SM SM1.I.4**: read a specific core's syscall (SVC) count.
///
/// Same defense-in-depth `u64` bound check as
/// `ffi_per_core_irq_count`.
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiPerCoreSyscallCount`.
#[no_mangle]
pub extern "C" fn ffi_per_core_syscall_count(core_id: u64) -> u64 {
    if core_id >= crate::per_cpu_stats::PER_CPU_STATS.len() as u64 {
        return 0;
    }
    crate::per_cpu_stats::syscall_count_for(core_id as usize)
}

// ============================================================================
// WS-SM SM5.B.7 — Per-core context-switch FFI seam
// ============================================================================
//
// The verified Lean kernel computes the new per-core scheduler state via
// `switchToThreadOnCore` (`Scheduler/Operations/Selection.lean`); on hardware
// the HAL must record which thread each core is now running so the
// trap-return path and the SM5.C cross-core dispatch loop can resume it.
// `ffi_switch_to_thread(tid, core_id)` records the per-core current-thread id
// into `PER_CPU_CURRENT_THREAD[core_id]`; `per_core_current_thread` reads
// it back.  At SM5.B no Lean caller is wired yet (the per-core scheduler
// runtime is SM5.C+); the slot + accessors are the seam SM5.C consumes, and
// the Rust unit tests exercise them directly.

/// WS-SM SM5.B.7: sentinel for "no thread currently recorded for this core".
pub const NO_CURRENT_THREAD: u64 = u64::MAX;

/// WS-SM SM5.B.7: per-core current-thread id, as recorded by the most recent
/// `ffi_switch_to_thread` for that core.  One `AtomicU64` slot per core
/// (`MAX_SECONDARY_CORES + 1` = `PlatformBinding.coreCount`), initialised to
/// `NO_CURRENT_THREAD`.
///
/// Relaxed ordering: this is an observability / dispatch pointer, not a
/// synchronisation primitive — the verified happens-before ordering lives in
/// the Lean `switchToThreadOnCore` lock-set discipline
/// (`switchToThreadOnCoreLockSet`), not here.
///
/// **Why a separate `AtomicU64` array, not a field in [`crate::per_cpu::PerCpuData`].**
/// `PerCpuData` is the *owner-accessed* per-CPU block reached via `TPIDR_EL1`:
/// a core reads/writes only its own slot, non-atomically.  This pointer is
/// instead **cross-core readable** — `per_core_current_thread(core_id)`
/// (and SM5.C's dispatch loop) read *other* cores' current-thread slots, which
/// would race with the owning core's writes.  A dedicated `AtomicU64` array is
/// the right structure for cross-core reads; `PerCpuData`'s non-atomic
/// owner-only fields are not.
static PER_CPU_CURRENT_THREAD: [core::sync::atomic::AtomicU64;
    crate::smp::MAX_SECONDARY_CORES + 1] = [
    core::sync::atomic::AtomicU64::new(NO_CURRENT_THREAD),
    core::sync::atomic::AtomicU64::new(NO_CURRENT_THREAD),
    core::sync::atomic::AtomicU64::new(NO_CURRENT_THREAD),
    core::sync::atomic::AtomicU64::new(NO_CURRENT_THREAD),
];

// Compile-time pin: one slot per core (matches the Lean `numCores` topology).
// The array type `[_; MAX_SECONDARY_CORES + 1]` above already enforces the
// element count at the literal (a wrong number of `AtomicU64::new` entries is a
// hard compile error).  We deliberately do NOT write
// `const _: () = assert!(PER_CPU_CURRENT_THREAD.len() == ...)`: reading a
// `static` from a const context needs `feature(const_refs_to_statics)`
// (rust-lang/rust#119618, stabilised in Rust 1.83), and Sele4n's MSRV is 1.82
// — the same constraint documented in `per_cpu_stats.rs`.

/// WS-SM SM5.B.7: record that core `core_id` is now running thread `tid`.
///
/// The Lean kernel calls this after `switchToThreadOnCore` has computed the
/// new per-core scheduler state, so the HAL's trap-return / dispatch path
/// knows which thread to resume on this core.  Returns `0` on success, or `1`
/// on an out-of-range `core_id` — fail-closed: nothing is recorded for a bad
/// core, so a malformed call cannot alias another core's slot.
///
/// **Defense-in-depth narrowing**: the bound check is performed in `u64` space
/// before the `as usize` cast.  Sele4n targets aarch64 (`usize == u64`), so the
/// cast is identity; a hypothetical 32-bit port would otherwise truncate a
/// high-bit `core_id` and could alias an in-range slot.  Mirrors
/// `ffi_per_core_irq_count`.
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiSwitchToThread`.
#[no_mangle]
pub extern "C" fn ffi_switch_to_thread(tid: u64, core_id: u64) -> u64 {
    if core_id >= PER_CPU_CURRENT_THREAD.len() as u64 {
        return 1;
    }
    PER_CPU_CURRENT_THREAD[core_id as usize].store(tid, core::sync::atomic::Ordering::Relaxed);
    0
}

/// WS-SM SM5.B.7: read the per-core current-thread id recorded for `core_id`.
///
/// Returns `NO_CURRENT_THREAD` for an out-of-range `core_id`, or for a core
/// that has not had a switch recorded yet.  Same `u64` defense-in-depth bound
/// check as `ffi_switch_to_thread`.
///
/// The register-preservation exerciser reads it to tell which thread a
/// return resumed; the Lean kernel reads the committed state instead.
pub fn per_core_current_thread(core_id: u64) -> u64 {
    if core_id >= PER_CPU_CURRENT_THREAD.len() as u64 {
        return NO_CURRENT_THREAD;
    }
    PER_CPU_CURRENT_THREAD[core_id as usize].load(core::sync::atomic::Ordering::Relaxed)
}

/// The remote-core stall's check of one core (seL4's `remoteTCBStall`):
/// called by every committing entry after its commit, under the kernel-entry
/// lock, once per other core with the thread link word (`0` none, else the id) the
/// committed state runs there.  When that is not what the core last decided
/// to run (its `PER_CPU_CURRENT_THREAD` record), the commit took a thread off
/// it: the core is asked to reschedule before it next returns to EL0 and,
/// when it is at EL0 now, poked with the `.reschedule` SGI and waited on
/// until it has entered the kernel; either way its save epoch is sampled
/// here, under the lock, and the executing core's exit gate waits, outside
/// the lock, until the core has completed a locked entry after the sample —
/// the entry that saves the thread into its TCB ([`crate::remote_stall`]).
/// The executing core and an out-of-range core are skipped.  A core that does
/// not enter within the poll budget is wedged, and the system halts
/// fail-closed.
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiStallIfChanged`.
#[no_mangle]
pub extern "C" fn ffi_stall_if_changed(
    core_id: u64,
    committed_code: u64,
) -> crate::lean_runtime::Obj {
    let executing = crate::per_cpu::current_core_id_from_tpidr();
    if core_id != executing && core_id < PER_CPU_CURRENT_THREAD.len() as u64 {
        let decided = crate::remote_stall::recorded_code(per_core_current_thread(core_id));
        let outcome = crate::remote_stall::stall_if_changed_in(
            &crate::remote_stall::AT_USER,
            &crate::remote_stall::STALL_REQUESTED,
            core_id as usize,
            decided != committed_code,
            crate::remote_stall::STALL_WAIT_FUEL,
            |target| {
                #[allow(clippy::cast_possible_truncation)]
                crate::gic::send_sgi(1u8 << (target as u8), crate::trap::RESCHEDULE_INTID);
            },
        );
        if matches!(
            outcome,
            crate::remote_stall::StallOutcome::NotAtUser | crate::remote_stall::StallOutcome::Left
        ) {
            crate::remote_stall::record_pending_save(executing as usize, core_id as usize);
        }
        if outcome == crate::remote_stall::StallOutcome::TimedOut {
            crate::kprintln!(
                "[FATAL] remote stall: core ",
                core_id,
                " did not leave user mode after its thread was taken off it; halting fail-closed"
            );
            crate::gic::halt_all()
        }
    }
    crate::lean_runtime::base_io_unit()
}

// ===========================================================================
// WS-SM SM7.D.1: typed instruction-cache maintenance dispatcher
//
// Discriminant encoding — MUST stay in lockstep with the Lean
// `Architecture.ICacheInvalidation.toOpTag` / `.toPaddr` / `.toSize`
// (`SeLe4n/Kernel/Architecture/CacheInvalidation.lean`):
//
//   op_tag : 0 = Iallu           (invalidate all, IS-broadcast)
//            1 = IvauPage        (invalidate one page by VA to PoU, broadcast)
//            2 = UnifyPage       (clean one page to PoU, then invalidate it)
//            3 = CleanRangeIallu (clean [addr, addr+size) to PoU, then
//                                 invalidate all — the re-type's operand)
//   addr   : virtual address operand, or the range base for tag 3
//            (RES0 for Iallu)
//   size   : range length in bytes (tag 3 only; RES0 otherwise)
//
// **Fail-closed contract**: an unknown tag PANICs rather than silently
// skipping the maintenance, for the same reason `ffi_tlbi_for_sharing`
// does — a caller that believes a cache was invalidated when it was not
// has a silent correctness violation it cannot detect.  A well-formed
// Lean caller cannot reach the panic arm: `ICacheInvalidation.toOpTag_in_range`
// proves every emitted tag is in [0, 4).
// ===========================================================================

/// **WS-SM SM7.D.1**: typed instruction-cache maintenance dispatcher FFI
/// export.
///
/// Routes the Lean-side broadcast operand to `IC IALLUIS` or `IC IVAU`,
/// optionally preceded by a `DC CVAU` clean of the page or range, each sequence
/// followed by the completing `DSB ISH` + `ISB`.
///
/// # Panics
///
/// Panics on an `op_tag` outside `[0, 4)` — fail-closed (see the module
/// comment above).
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiIcMaintenance`
#[no_mangle]
pub extern "C" fn cache_ic_maintenance(
    op_tag: u32,
    addr: u64,
    size: u64,
) -> crate::lean_runtime::Obj {
    match crate::cache::decode_icache_invalidation(op_tag, addr, size) {
        Some(op) => crate::cache::apply_icache_invalidation(op),
        None => panic!("cache_ic_maintenance: invalid op_tag {op_tag}"),
    }
    crate::lean_runtime::base_io_unit()
}

// ==========================================================================
// The scalar-words boundary shape: a Lean structure of `N` `UInt64` fields
// ==========================================================================
//
// A Lean structure whose fields are all `UInt64` compiles to one constructor
// object (tag `0`) with no object fields and `8 · N` scalar bytes, field `i` at
// scalar offset `8 · i` — the layout the compiled Lean reads with
// `lean_ctor_get_uint64` and writes with `lean_ctor_set_uint64`.  Two contexts
// cross the boundary in that shape, the general-purpose
// `SeLe4n.RegisterFile` (37 words) and the FP/SIMD `FpContext` (66
// words), and the question "is this object a constructor of exactly that
// shape" has the one owner below, `scalar_words_of_lean`.

/// The bytes a Lean constructor of `words` `UInt64` fields and no object
/// fields occupies: its header and `8 · words` scalar bytes.
#[must_use]
pub const fn scalar_words_object_bytes(words: usize) -> usize {
    crate::lean_runtime::HEADER_BYTES + 8 * words
}

/// A Lean constructor of `N` `UInt64` fields holding `words`, field `i` at
/// scalar offset `8 · i`.
#[must_use]
pub fn scalar_words_to_lean<const N: usize>(words: &[u64; N]) -> crate::lean_runtime::Obj {
    let o = crate::lean_runtime::alloc_ctor(0, 0, 8 * N);
    for (i, word) in words.iter().enumerate() {
        // SAFETY: `o` is a fresh constructor with `8 · N` scalar bytes and no
        // object fields, and `8 · i` is below that.
        unsafe { crate::lean_runtime::ctor_set_u64(o, 8 * i, *word) };
    }
    o
}

/// **`words` written into the Lean scalar-words object `o`**, which the caller
/// hands over: when `o` has the constructor's shape ([`scalar_words_of_lean`])
/// and the reference is the only one (`lean_is_exclusive`), its fields are
/// rewritten where they stand and `o` itself is answered, so nothing is
/// allocated; otherwise the reference is released and a fresh object is built
/// ([`scalar_words_to_lean`]).  Either way the answer holds `words`.
///
/// # Safety
///
/// `o` is an owned reference: a scalar, or a live heap object whose one
/// reference the caller gives up.
pub unsafe fn scalar_words_into_lean<const N: usize>(
    o: crate::lean_runtime::Obj,
    words: &[u64; N],
) -> crate::lean_runtime::Obj {
    let reusable =
        // SAFETY: `o` is live for the call by the caller's contract; the shape
        // test refuses a scalar before `is_exclusive` reads a header.
        unsafe { scalar_words_of_lean::<N>(o).is_some() && crate::lean_runtime::is_exclusive(o) };
    if reusable {
        for (i, word) in words.iter().enumerate() {
            // SAFETY: `o` is an exclusive constructor of `8 · N` scalar bytes and
            // no object fields (checked above), and `8 · i` is below that.
            unsafe { crate::lean_runtime::ctor_set_u64(o, 8 * i, *word) };
        }
        return o;
    }
    // SAFETY: the caller's one reference, given up here.
    unsafe { crate::lean_runtime::dec(o) };
    scalar_words_to_lean(words)
}

/// The `N` words of the Lean constructor `o`, or `None` when `o` is not a
/// constructor of `N` `UInt64` fields — a boundary defect the caller halts on.
///
/// The shape is three facts, each checked before anything past it is read:
/// `o` is a live kernel-heap allocation of exactly
/// [`scalar_words_object_bytes`]`(N)` bytes (the allocator's record, the only
/// one the header cannot overwrite: the deletion list reuses `m_cs_sz`),
/// and its header names constructor tag `0` with no object fields.  The size
/// check is what keeps the read in bounds and what catches a size drift: the
/// header cannot tell the context from another tag-0 constructor with no
/// object fields, so a shorter object is refused rather than read past its
/// end, and a longer one — a field added to the Lean structure without the
/// same change here — is refused rather than read as a permuted context.  The
/// exact-size refusal is sound only where `scalar_words_object_bytes(N)` is
/// itself a small-object size class — a multiple of
/// [`OBJECT_SIZE_DELTA`](crate::lean_heap::OBJECT_SIZE_DELTA) no larger than
/// [`MAX_SMALL_OBJECT_SIZE`](crate::lean_heap::MAX_SMALL_OBJECT_SIZE) — which
/// each caller's `const` assertions hold for its `N`.  What the check does
/// **not** see is a same-size permutation applied consistently on one side;
/// that the compiled Lean places field `i` at `8 · i` is executed against
/// these offsets by `rust/sele4n-lean-boundary` on the host.
///
/// # Safety
///
/// `o` may be any pointer.  If it is a live kernel-heap object it must stay
/// live for the duration of the call — that is the one obligation, and the
/// caller's (the stage entries have it from the Lean binding's `@&`).  Any
/// other value — a scalar, a freed object, an address outside the heap, a
/// pointer into the middle of an object — is refused on the allocator's
/// out-of-band metadata (`allocated_bytes`) and never dereferenced, which is
/// what the refusal tests below exercise.
#[must_use]
pub unsafe fn scalar_words_of_lean<const N: usize>(
    o: crate::lean_runtime::Obj,
) -> Option<[u64; N]> {
    if crate::lean_runtime::is_scalar(o) {
        return None;
    }
    if crate::lean_runtime::allocated_bytes(o)? != scalar_words_object_bytes(N) {
        return None;
    }
    // SAFETY: `o` is a live heap allocation of exactly
    // `scalar_words_object_bytes(N) ≥ HEADER_BYTES` bytes, checked above, and
    // the object is read, never written.
    let header = unsafe { crate::lean_runtime::header_ref(o) };
    if header.tag != 0 || header.other != 0 {
        return None;
    }
    // SAFETY: with no object fields the scalar area starts at `HEADER_BYTES`,
    // and every offset `8 · i + 8 ≤ 8 · N`, so each read lies inside the
    // `scalar_words_object_bytes(N)` the allocation was checked to hold.
    Some(core::array::from_fn(|i| unsafe {
        crate::lean_runtime::ctor_get_u64(o, 8 * i)
    }))
}

/// **The scalar bytes of the Lean `SeLe4n.RegisterFile` constructor**: a
/// structure of [`TRAP_FRAME_CONTEXT_WORDS`](crate::trap::TRAP_FRAME_CONTEXT_WORDS)
/// `UInt64` fields, in the scalar-words shape above.
pub const TRAP_CONTEXT_SCALAR_BYTES: usize = 8 * crate::trap::TRAP_FRAME_CONTEXT_WORDS as usize;
// The layout pin on this side, checked by the compiler: eight bytes per word of
// the 37-word context (`trap.rs` holds `TRAP_FRAME_CONTEXT_WORDS` to 37).
const _: () =
    assert!(TRAP_CONTEXT_SCALAR_BYTES == 8 * crate::trap::TRAP_FRAME_CONTEXT_WORDS as usize);
const _: () = assert!(TRAP_CONTEXT_SCALAR_BYTES == 296);

/// A Lean `SeLe4n.RegisterFile` holding `words`: the host tests' way to
/// build the object the kernel hands the restore seam.
#[cfg(test)]
#[must_use]
pub(crate) fn trap_context_to_lean(
    words: &crate::trap::TrapContextWords,
) -> crate::lean_runtime::Obj {
    scalar_words_to_lean(words)
}

/// The bytes a Lean `SeLe4n.RegisterFile` object occupies: its header and
/// [`TRAP_CONTEXT_SCALAR_BYTES`] scalar bytes, no object fields.
///
/// The exact-size refusal in [`trap_context_of_lean`] is sound because this is
/// itself a small-object size class: the heap's classes are the multiples of
/// [`OBJECT_SIZE_DELTA`](crate::lean_heap::OBJECT_SIZE_DELTA) (8) up to
/// [`MAX_SMALL_OBJECT_SIZE`](crate::lean_heap::MAX_SMALL_OBJECT_SIZE) (4096),
/// and `lean_alloc_ctor(0, 0, 296)` asks for exactly 304 bytes, so the
/// allocator records 304 for a `RegisterFile` and a different class for any
/// object of another size.  The compiler checks the two facts.
pub const TRAP_CONTEXT_OBJECT_BYTES: usize =
    scalar_words_object_bytes(crate::trap::TRAP_FRAME_CONTEXT_WORDS as usize);
const _: () = assert!(TRAP_CONTEXT_OBJECT_BYTES == 304);
const _: () =
    assert!(TRAP_CONTEXT_OBJECT_BYTES.is_multiple_of(crate::lean_heap::OBJECT_SIZE_DELTA));
const _: () = assert!(TRAP_CONTEXT_OBJECT_BYTES <= crate::lean_heap::MAX_SMALL_OBJECT_SIZE);

/// The words of the Lean `SeLe4n.RegisterFile` `o`, or `None` when `o` is
/// not a constructor of that shape — [`scalar_words_of_lean`] at the
/// context's 37 words, so a `RegisterFile` is refused at any allocated size but
/// [`TRAP_CONTEXT_OBJECT_BYTES`].
///
/// # Safety
///
/// [`scalar_words_of_lean`]'s: `o` may be any pointer, which must stay live
/// for the call if it is a live heap object (`ffi_restore_stage_context` has
/// that from the Lean binding's `@&`).
#[must_use]
pub unsafe fn trap_context_of_lean(
    o: crate::lean_runtime::Obj,
) -> Option<crate::trap::TrapContextWords> {
    // SAFETY: forwarded from the caller.
    unsafe { scalar_words_of_lean(o) }
}

/// `ffi_trap_context` over the given slots and objects (the testable form): the
/// context of the frame published in `slots[core]`, as a Lean `Option
/// InFlightContext` — `none` (`lean_box(0)`) when no frame is published, else
/// core `core`'s persistent `some` around its context object, rewritten with
/// the frame's words (`trap::InFlightContextObjects::publish`).  Allocates
/// nothing.
///
/// # Safety
///
/// As for `InFlightContextObjects::publish`: the caller is core `core`'s own
/// kernel entry (or a test that is the only user of `objects`), and nothing
/// else uses core `core`'s objects for the duration of the call.
#[must_use]
pub unsafe fn ffi_trap_context_in(
    slots: &crate::trap::InFlightSlots,
    objects: &crate::trap::InFlightContextObjects,
    core: usize,
) -> crate::lean_runtime::Obj {
    crate::trap::in_flight_context_in(slots, core)
        // SAFETY: forwarded from this function's contract.
        .and_then(|words| unsafe { objects.publish(core, &words) })
        .unwrap_or(crate::lean_runtime::boxed(0))
}

/// **WS-BP BP7.3**: the executing PE's in-flight context, in one call — Lean
/// `some` a `Kernel.Architecture.InFlightContext` inside a trap handler
/// (`trap::InFlightFrame`), `none` otherwise.  The Lean entry saves the
/// outgoing context only from a published frame.  **WS-CV CV3.1**: the `some`
/// and the context are the core's persistent objects, so nothing is allocated.
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiTrapContext`.
#[no_mangle]
pub extern "C" fn ffi_trap_context() -> crate::lean_runtime::Obj {
    let core = crate::per_cpu::current_core_id_from_tpidr() as usize;
    // SAFETY: this is core `core`'s own kernel entry — the core reads its own
    // id — running with IRQs masked and never nested, so nothing else uses the
    // core's objects during the call.
    unsafe {
        ffi_trap_context_in(
            crate::trap::in_flight_frames(),
            crate::trap::in_flight_context_objects(),
            core,
        )
    }
}

/// The core a core code names (`0` none, `core + 1`), unless it is
/// `executing` or past the last core.
fn stalled_core_of_code(code: u64, executing: u64) -> Option<usize> {
    let core = code.checked_sub(1)?;
    (core != executing && core < crate::remote_stall::STALL_CORES as u64).then_some(core as usize)
}

/// **WS-SX SX74.1: stall core `code - 1` and say what its frame is** (seL4's
/// `remoteTCBStall`), run by the syscall entry under the kernel-entry lock
/// before its step ([`crate::remote_stall::stall_and_capture_in`]).  Answers a
/// `remote_stall::FRAME_KIND_*` word, `0` for nothing captured; halts every
/// PE when the target never leaves user mode, as the post-commit stall does.
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiStallAndCapture`.
#[no_mangle]
pub extern "C" fn ffi_stall_and_capture(code: u64) -> u64 {
    let executing = crate::per_cpu::current_core_id_from_tpidr();
    let Some(core) = stalled_core_of_code(code, executing) else {
        return crate::remote_stall::FRAME_KIND_NONE;
    };
    let frames = crate::trap::in_flight_frames();
    match crate::remote_stall::stall_and_capture_in(
        &crate::remote_stall::AT_USER,
        &crate::remote_stall::STALL_REQUESTED,
        &crate::remote_stall::FRAME_KIND,
        core,
        crate::remote_stall::STALL_WAIT_FUEL,
        |target| {
            #[allow(clippy::cast_possible_truncation)]
            crate::gic::send_sgi(1u8 << (target as u8), crate::trap::RESCHEDULE_INTID);
        },
        |target| crate::trap::in_flight_published_in(frames, target),
    ) {
        crate::remote_stall::Capture::Frame(kind) => kind,
        crate::remote_stall::Capture::Nothing => crate::remote_stall::FRAME_KIND_NONE,
        crate::remote_stall::Capture::TimedOut => {
            crate::kprintln!(
                "[FATAL] remote stall: core ",
                core,
                " did not leave user mode for a register operation; halting fail-closed"
            );
            crate::gic::halt_all()
        }
    }
}

/// **WS-SX SX74.1: the frame of core `code - 1`**, stalled by
/// [`ffi_stall_and_capture`] — Lean `some` its context, written into the
/// stalled core's persistent object (`trap::stalled_context_objects`), or
/// `none` for code `0`, the executing core, a code past the cores, or a core
/// with no frame published.  Allocates nothing.
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiStalledContext`.
#[no_mangle]
pub extern "C" fn ffi_stalled_context(code: u64) -> crate::lean_runtime::Obj {
    let executing = crate::per_cpu::current_core_id_from_tpidr();
    let Some(core) = stalled_core_of_code(code, executing) else {
        return crate::lean_runtime::boxed(0);
    };
    // SAFETY: the caller holds the kernel-entry lock (the syscall entry runs
    // under it), so it is the only core writing the stalled objects, and core
    // `core` waits on that lock with its frame published, so the frame stays
    // live and unwritten for the read.
    unsafe {
        ffi_trap_context_in(
            crate::trap::in_flight_frames(),
            crate::trap::stalled_context_objects(),
            core,
        )
    }
}

/// `ffi_restore_stage_context` over the given staging buffers (the testable
/// form): stage the Lean `RegisterFile` `context` into `staging[core]`, or
/// **halt every PE** (`gic::halt_all`) on an object of any other shape or a
/// refused stage.
///
/// # Safety
///
/// `context` is handed to [`trap_context_of_lean`] and carries its contract:
/// any pointer, which must stay live for the call if it is a live heap object.
pub unsafe fn ffi_restore_stage_context_in(
    staging: &crate::trap::RestoreStaging,
    core: usize,
    context: crate::lean_runtime::Obj,
) -> crate::lean_runtime::Obj {
    // SAFETY: forwarded from the caller.
    let Some(words) = (unsafe { trap_context_of_lean(context) }) else {
        crate::gic::halt_all();
    };
    if crate::trap::restore_stage_context_in(staging, core, &words).is_err() {
        crate::gic::halt_all();
    }
    crate::lean_runtime::base_io_unit()
}

/// **WS-BP BP7.4**: stage the executing PE's whole resume context
/// (`trap::restore_stage_context_in`), from the borrowed Lean
/// `SeLe4n.RegisterFile` `context`.  A context of any other shape, or a
/// refused stage, is a kernel defect, so it **halts every PE** rather than
/// resuming a context that was not staged.
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiRestoreStageContext`.  This and
/// `ffi_fp_stage_context` are the two Lean-called entries in this file that
/// take an object pointer.  It is not an `unsafe fn` because the C ABI cannot
/// express one and compiled Lean is its only caller; the contract is the
/// binding's `@&` type — a live `RegisterFile`, borrowed for the call — and the
/// dereference is gated by the heap's liveness record in
/// `trap_context_of_lean`, so no value of the parameter type is read before
/// the heap vouches for it.
#[no_mangle]
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub extern "C" fn ffi_restore_stage_context(
    context: crate::lean_runtime::Obj,
) -> crate::lean_runtime::Obj {
    let core = crate::per_cpu::current_core_id_from_tpidr() as usize;
    // SAFETY: the Lean binding's argument is a borrowed `RegisterFile`, live
    // for the duration of this call.
    unsafe { ffi_restore_stage_context_in(crate::trap::restore_staging(), core, context) }
}

/// **The scalar bytes of the Lean `FpContext` constructor**: a structure of
/// [`FP_CONTEXT_WORDS`](crate::fp_context::FP_CONTEXT_WORDS) `UInt64` fields,
/// in the scalar-words shape above (`v0`–`v31` as two doublewords each, then
/// `FPCR`, then `FPSR`, the `FpContext.word` layout).
pub const FP_CONTEXT_SCALAR_BYTES: usize = 8 * crate::fp_context::FP_CONTEXT_WORDS;
// The layout pin on this side, checked by the compiler: eight bytes per word of
// the 66-word context (`fp_context.rs` holds `FP_CONTEXT_WORDS` to 66).
const _: () = assert!(FP_CONTEXT_SCALAR_BYTES == 8 * crate::fp_context::FP_CONTEXT_WORDS);
const _: () = assert!(FP_CONTEXT_SCALAR_BYTES == 528);

/// The bytes a Lean `FpContext` object occupies: its header and
/// [`FP_CONTEXT_SCALAR_BYTES`] scalar bytes, no object fields — 536, itself a
/// small-object size class (a multiple of
/// [`OBJECT_SIZE_DELTA`](crate::lean_heap::OBJECT_SIZE_DELTA) below
/// [`MAX_SMALL_OBJECT_SIZE`](crate::lean_heap::MAX_SMALL_OBJECT_SIZE)), which
/// is what makes the exact-size refusal in [`fp_context_of_lean`] sound.  The
/// compiler checks the three facts.
pub const FP_CONTEXT_OBJECT_BYTES: usize =
    scalar_words_object_bytes(crate::fp_context::FP_CONTEXT_WORDS);
const _: () = assert!(FP_CONTEXT_OBJECT_BYTES == 536);
const _: () = assert!(FP_CONTEXT_OBJECT_BYTES.is_multiple_of(crate::lean_heap::OBJECT_SIZE_DELTA));
const _: () = assert!(FP_CONTEXT_OBJECT_BYTES <= crate::lean_heap::MAX_SMALL_OBJECT_SIZE);

/// A Lean `FpContext` holding `words`: the tests' way to build one.  The
/// kernel never builds a context from words — a release rewrites the owner's
/// own context in place ([`ffi_fp_capture_into`]) — so no image carries this.
#[cfg(test)]
#[must_use]
pub fn fp_context_to_lean(words: &crate::fp_context::FpContextWords) -> crate::lean_runtime::Obj {
    scalar_words_to_lean(words)
}

/// The words of the Lean `FpContext` `o`, or `None` when `o` is not a
/// constructor of that shape — [`scalar_words_of_lean`] at the context's 66
/// words, so an `FpContext` is refused at any allocated size but
/// [`FP_CONTEXT_OBJECT_BYTES`].
///
/// # Safety
///
/// [`scalar_words_of_lean`]'s: `o` may be any pointer, which must stay live
/// for the call if it is a live heap object (`ffi_fp_stage_context` has that
/// from the Lean binding's `@&`).
#[must_use]
pub unsafe fn fp_context_of_lean(
    o: crate::lean_runtime::Obj,
) -> Option<crate::fp_context::FpContextWords> {
    // SAFETY: forwarded from the caller.
    unsafe { scalar_words_of_lean(o) }
}

/// **WS-BP BP7.9 / WS-ZA ZA6.31**: save the executing PE's live FP/SIMD
/// registers into its capture buffer, arming the trap (`fp_context::capture`),
/// and write the whole context, in one call, into the context the Lean side hands
/// over — the switched-out owner's own saved context, taken out of its TCB
/// (`Concurrency.fpTakeOwnerCell`).  Held by no one else, it is rewritten in
/// place and handed back ([`scalar_words_into_lean`]), so a release allocates
/// nothing; a shared or misshapen one is released and a fresh context built.
///
/// # Safety
///
/// `context` is an owned reference ([`scalar_words_into_lean`]'s contract),
/// which the compiled Lean binding (an owned argument) supplies.
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiFpCaptureInto`.
#[no_mangle]
pub unsafe extern "C" fn ffi_fp_capture_into(
    context: crate::lean_runtime::Obj,
) -> crate::lean_runtime::Obj {
    // SAFETY: forwarded from the caller.
    unsafe { scalar_words_into_lean(context, &crate::fp_context::capture()) }
}

/// `ffi_fp_stage_context` over the given load buffers (the testable form):
/// stage the Lean `FpContext` `context` into `buffers[core]`, or **halt every
/// PE** (`gic::halt_all`) on an object of any other shape or a core past the
/// buffers.
///
/// # Safety
///
/// `context` is handed to [`fp_context_of_lean`] and carries its contract:
/// any pointer, which must stay live for the call if it is a live heap object.
pub unsafe fn ffi_fp_stage_context_in(
    buffers: &crate::fp_context::FpBuffers,
    core: usize,
    context: crate::lean_runtime::Obj,
) -> crate::lean_runtime::Obj {
    // SAFETY: forwarded from the caller.
    let Some(words) = (unsafe { fp_context_of_lean(context) }) else {
        crate::gic::halt_all();
    };
    if !crate::fp_context::stage_context_in(buffers, core, &words) {
        crate::gic::halt_all();
    }
    crate::lean_runtime::base_io_unit()
}

/// **WS-BP BP7.9**: stage the FP/SIMD context the executing PE loads, whole,
/// from the borrowed Lean `FpContext` `context` (`fp_context::stage_context`);
/// the seam used to take one word per call.  A context of any other shape is a
/// kernel defect, so it **halts every PE** rather than loading a context that
/// was not staged — the same refusal as `ffi_restore_stage_context`'s.
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiFpStageContext`.  As for
/// `ffi_restore_stage_context`, not an `unsafe fn` because the C ABI cannot
/// express one; the contract is the binding's `@&` type and the dereference is
/// gated by the heap's liveness record in `fp_context_of_lean`.
#[no_mangle]
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub extern "C" fn ffi_fp_stage_context(
    context: crate::lean_runtime::Obj,
) -> crate::lean_runtime::Obj {
    let core = crate::per_cpu::current_core_id_from_tpidr() as usize;
    // SAFETY: the Lean binding's argument is a borrowed `FpContext`, live for
    // the duration of this call.
    unsafe { ffi_fp_stage_context_in(crate::fp_context::load_buffers(), core, context) }
}

/// **WS-BP BP7.9**: load the staged FP/SIMD context into the executing PE's
/// registers, re-arming the trap for the restore commit to lift
/// (`fp_context::load_commit`).
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiFpLoadCommit`.
#[no_mangle]
pub extern "C" fn ffi_fp_load_commit() -> crate::lean_runtime::Obj {
    crate::fp_context::load_commit();
    crate::lean_runtime::base_io_unit()
}

/// **WS-BP BP7.4**: commit the executing PE's staged resume into the frame
/// its handler will `eret` through (`trap::restore_commit`) — kind `0` a user
/// thread, kind `1` the idle loop, and (WS-BP BP7.9) kind `2` a user thread
/// whose FP/SIMD values the registers hold, for which the trap is lifted.  An
/// unknown kind **halts the system**.
///
/// **PR #904 (`v0.36.41`)**: the translation the resumed thread runs under
/// rides with the commit — `(0, 0)` for the kernel's own — and is validated
/// (`user_translation::decode_install`) before anything is written, then
/// installed by `trap::restore_commit` only once the frame is replaced.  The
/// idle loop runs under the kernel's translation, so an idle commit naming any
/// other is a kernel defect and halts, as a refused install does.
///
/// Lean binding: `SeLe4n.Platform.FFI.ffiRestoreCommit`.
#[no_mangle]
pub extern "C" fn ffi_restore_commit(
    kind: u32,
    table_base: u64,
    asid: u64,
) -> crate::lean_runtime::Obj {
    let translation = match crate::user_translation::decode_install(
        table_base,
        asid,
        crate::region::thread_ram_covered,
    ) {
        Ok(t) => t,
        Err(_) => crate::gic::halt_all(),
    };
    if kind == crate::trap::RESTORE_KIND_IDLE
        && translation != crate::user_translation::Translation::Kernel
    {
        crate::gic::halt_all();
    }
    if crate::trap::restore_commit(kind, translation).is_err() {
        crate::gic::halt_all();
    }
    crate::lean_runtime::base_io_unit()
}

/// **WS-BP BP7.2**: perform one physical write a committed transition
/// recorded — `Platform.FFI.ffiApplyPhysicalWrite`, driven by the syscall
/// seam's `completePhysicalWrites`.  The operands are validated against the
/// pages the kernel may write for a thread
/// (`user_translation::decode_physical_write`) before anything is written, and
/// a refusal **halts the system**: the Lean kernel names only pages it owns, so
/// a refused operand is a kernel defect, and performing it would write memory
/// the kernel did not mean to touch.
///
/// WS-SX SX5.3 (D15): a write performed before the boot map is sealed is one
/// the boot owed — the root server's page scrubs and descriptors, which the
/// boot entry performs before it installs the drained state — and is counted
/// ([`boot_physical_writes`]), so the boot transcript shows the target did
/// them.
#[no_mangle]
pub extern "C" fn mmu_apply_physical_write(
    tag: u64,
    addr: u64,
    value: u64,
) -> crate::lean_runtime::Obj {
    match crate::user_translation::decode_physical_write(
        tag,
        addr,
        value,
        crate::region::thread_ram_covered,
    ) {
        Ok(write) => crate::user_translation::apply_physical_write(write),
        Err(_) => crate::gic::halt_all(),
    }
    if !crate::mmu::boot_map_sealed() {
        BOOT_PHYSICAL_WRITES.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
    } else {
        // The exerciser image holds each entry's writes to its proved bound.
        #[cfg(feature = "smp_exercisers")]
        crate::kernel_entry::ledger_high_water::note_write(
            crate::per_cpu::current_core_id_from_tpidr() as usize,
        );
    }
    crate::lean_runtime::base_io_unit()
}

/// The physical writes performed before the boot map was sealed: one writer,
/// the boot core during the install.
static BOOT_PHYSICAL_WRITES: core::sync::atomic::AtomicUsize =
    core::sync::atomic::AtomicUsize::new(0);

/// **WS-SX SX5.3 (D15)**: how many physical writes the boot performed — the
/// writes the boot entry drained, which `boot.rs` prints after the install.
#[must_use]
pub fn boot_physical_writes() -> usize {
    BOOT_PHYSICAL_WRITES.load(core::sync::atomic::Ordering::Relaxed)
}

/// **WS-ZA ZA5.2**: the executing PE's entry-word buffer —
/// `Platform.FFI.ffiEntryWordBuffer` — the persistent `ByteArray` its kernel
/// entry reads the overflow words into
/// ([`crate::user_translation::EntryWordBuffers`]).  Allocates nothing.
#[no_mangle]
pub extern "C" fn ffi_entry_word_buffer() -> crate::lean_runtime::Obj {
    let core = crate::per_cpu::current_core_id_from_tpidr() as usize;
    match crate::user_translation::entry_word_buffers().object(core) {
        Some(o) => o,
        None => crate::gic::halt_all(),
    }
}

/// **The kernel heap's free bytes** — `Platform.FFI.ffiKernelHeapFreeBytes`,
/// which the syscall entry reads before its atomic step so a retype refuses a
/// carve the heap could not hold
/// ([`crate::lean_heap::reported_kernel_heap_free_bytes`]: `0` when the heap
/// cannot be taken into service).  Allocates nothing.
#[no_mangle]
pub extern "C" fn ffi_kernel_heap_free_bytes() -> u64 {
    crate::lean_heap::reported_kernel_heap_free_bytes()
}

/// `ffi_capture_user_words` over the given buffers and coverage predicate (the
/// testable form): read the run of `count` words at `base` into core `core`'s
/// buffer from pair `index`, or `None` on a refusal.
///
/// # Safety
///
/// [`crate::user_translation::EntryWordBuffers::capture`]'s.
pub unsafe fn capture_user_words_in(
    buffers: &crate::user_translation::EntryWordBuffers,
    core: usize,
    index: u64,
    base: u64,
    count: u64,
    covered: impl Fn(u64, u64) -> bool,
) -> Option<()> {
    // SAFETY: forwarded from the caller.
    unsafe { buffers.capture(core, index, base, count, covered) }
}

/// **WS-BP BP7.8, batched at the `v0.36.47` audit, into a persistent buffer at
/// WS-ZA ZA5.2**: read the `count` user words at `base` — a contiguous run of
/// a sender's message registers past the four its trap frame carries — into
/// the executing PE's entry-word buffer as pairs `index, …`
/// (`Platform.FFI.ffiCaptureUserWords`).  The Lean kernel names only runs of a
/// thread's own RAM frame that stay in one page and fit the buffer
/// (`IpcBufferRead.overflowRuns`, `overflowRuns_within_page`), so a refused
/// run is a kernel defect and **halts the system**, for the reason
/// [`mmu_apply_physical_write`] gives.  Allocates nothing.
#[no_mangle]
pub extern "C" fn ffi_capture_user_words(
    index: u64,
    base: u64,
    count: u64,
) -> crate::lean_runtime::Obj {
    let core = crate::per_cpu::current_core_id_from_tpidr() as usize;
    // SAFETY: this is core `core`'s own kernel entry, before its atomic step,
    // with IRQs masked and never nested, so nothing else uses the core's buffer.
    let captured = unsafe {
        capture_user_words_in(
            crate::user_translation::entry_word_buffers(),
            core,
            index,
            base,
            count,
            crate::region::thread_ram_covered,
        )
    };
    if captured.is_none() {
        crate::gic::halt_all();
    }
    crate::lean_runtime::base_io_unit()
}

/// **WS-BP BP7.2**: install a translation on the executing PE —
/// `Platform.FFI.ffiInstallTranslation`.  `(0, 0)` is the kernel's own boot
/// tables; anything else is an address space's top-level table page and its
/// ASID, validated (`user_translation::decode_install`) before `TTBR0_EL1` is
/// written, with a refusal halting the system for the reason
/// [`mmu_apply_physical_write`] gives.
#[no_mangle]
pub extern "C" fn mmu_install_translation(table_base: u64, asid: u64) -> crate::lean_runtime::Obj {
    match crate::user_translation::decode_install(
        table_base,
        asid,
        crate::region::thread_ram_covered,
    ) {
        Ok(translation) => crate::user_translation::install_translation(translation),
        Err(_) => crate::gic::halt_all(),
    }
    crate::lean_runtime::base_io_unit()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
extern crate std;

#[cfg(test)]
mod tests {
    use super::*;

    /// The bulk context boundary loses nothing: words marshalled into a Lean
    /// `RegisterFile` read back as the same words, at offsets `8 · i`, and the
    /// object has the constructor shape the compiled Lean allocates
    /// (`lean_alloc_ctor(0, 0, 296)`).
    #[test]
    fn a_trap_context_round_trips_through_its_lean_object() {
        let words: crate::trap::TrapContextWords =
            core::array::from_fn(|i| 0x0123_4567_89AB_CDEF ^ ((i as u64) << 56) ^ i as u64);
        let o = trap_context_to_lean(&words);
        // SAFETY: `o` is the live `RegisterFile` just built.
        unsafe {
            let header = crate::lean_runtime::header_ref(o);
            assert_eq!((header.tag, header.other), (0, 0));
            assert_eq!(
                crate::lean_runtime::allocated_bytes(o),
                Some(TRAP_CONTEXT_OBJECT_BYTES)
            );
            for (i, word) in words.iter().enumerate() {
                assert_eq!(crate::lean_runtime::ctor_get_u64(o, 8 * i), *word);
            }
            assert_eq!(trap_context_of_lean(o), Some(words));
            crate::lean_runtime::dec(o);
        }
    }

    /// A boundary object that is not a `RegisterFile`'s shape is refused, not
    /// read: a scalar, another constructor tag, a constructor with object
    /// fields.
    #[test]
    fn a_trap_context_of_another_shape_is_refused() {
        // SAFETY: each argument is a scalar or a live object built here.
        unsafe {
            assert_eq!(trap_context_of_lean(crate::lean_runtime::boxed(0)), None);
            let tagged = crate::lean_runtime::alloc_ctor(1, 0, TRAP_CONTEXT_SCALAR_BYTES);
            assert_eq!(trap_context_of_lean(tagged), None);
            crate::lean_runtime::dec(tagged);
            let with_fields = crate::lean_runtime::alloc_ctor(0, 1, TRAP_CONTEXT_SCALAR_BYTES);
            crate::lean_runtime::ctor_set(with_fields, 0, crate::lean_runtime::boxed(0));
            assert_eq!(trap_context_of_lean(with_fields), None);
            crate::lean_runtime::dec(with_fields);
        }
    }

    /// A tag-0 constructor with no object fields — the header a `RegisterFile`
    /// carries — but fewer scalar bytes is refused on its allocated size, not
    /// read past its end: the header alone cannot tell the two apart.  The
    /// one-word-short case is the boundary: a 296-byte object (header plus 288
    /// scalar bytes) sits in the 296-byte class, one word below
    /// `TRAP_CONTEXT_OBJECT_BYTES`.
    #[test]
    fn a_shorter_tag_zero_constructor_is_refused_on_its_size() {
        for scalar_bytes in [0, 8, TRAP_CONTEXT_SCALAR_BYTES - 8] {
            let short = crate::lean_runtime::alloc_ctor(0, 0, scalar_bytes);
            // SAFETY: `short` is a live object built here.
            unsafe {
                let header = crate::lean_runtime::header_ref(short);
                assert_eq!((header.tag, header.other), (0, 0));
                assert!(
                    crate::lean_runtime::allocated_bytes(short).unwrap()
                        < TRAP_CONTEXT_OBJECT_BYTES
                );
                assert_eq!(trap_context_of_lean(short), None);
                crate::lean_runtime::dec(short);
            }
        }
    }

    /// A pointer the heap does not hold as a live allocation is refused before
    /// it is dereferenced: an address no heap serves, and an object already
    /// freed.
    #[test]
    fn a_trap_context_pointer_outside_the_heap_is_refused() {
        let words = [0u64; crate::trap::TRAP_FRAME_CONTEXT_WORDS as usize];
        let outside = core::ptr::addr_of!(words)
            .cast_mut()
            .cast::<crate::lean_runtime::LeanObject>();
        // SAFETY: `outside` is refused on the heap's metadata, never read.
        assert_eq!(unsafe { trap_context_of_lean(outside) }, None);
        let freed = trap_context_to_lean(&words);
        // SAFETY: `freed` is the live object just built; the release frees it,
        // and the refusal below reads only the heap's metadata.
        unsafe {
            crate::lean_runtime::dec(freed);
            assert_eq!(crate::lean_runtime::allocated_bytes(freed), None);
            assert_eq!(trap_context_of_lean(freed), None);
        }
    }

    /// A tag-0 constructor with no object fields and **more** scalar bytes is
    /// refused on its size as a shorter one is: a 38th or 46th `UInt64` field
    /// added to the Lean structure alone would reach here as a 312- or
    /// 376-byte object, and reading 37 words from it would be a permuted
    /// context when the field was not appended last.  Break-the-relation:
    /// with `!=` weakened to `<` the objects below are accepted.
    #[test]
    fn a_longer_tag_zero_constructor_is_refused_on_its_size() {
        for scalar_bytes in [
            TRAP_CONTEXT_SCALAR_BYTES + 8,
            TRAP_CONTEXT_SCALAR_BYTES + 72,
        ] {
            let long = crate::lean_runtime::alloc_ctor(0, 0, scalar_bytes);
            // SAFETY: `long` is a live object built here.
            unsafe {
                let header = crate::lean_runtime::header_ref(long);
                assert_eq!((header.tag, header.other), (0, 0));
                assert!(
                    crate::lean_runtime::allocated_bytes(long).unwrap() > TRAP_CONTEXT_OBJECT_BYTES
                );
                assert_eq!(trap_context_of_lean(long), None);
                crate::lean_runtime::dec(long);
            }
        }
    }

    /// The frame published in a slot with distinct values in every register.
    fn distinct_frame() -> crate::trap::TrapFrame {
        crate::trap::TrapFrame {
            gprs: core::array::from_fn(|i| 0x1000 + i as u64),
            sp_el0: 0x101F,
            elr_el1: 0x1020,
            spsr_el1: 0x2000_0000,
            esr_el1: 0x5600_0000,
            far_el1: 0xDEAD,
            tpidr_el0: 0x1022,
            fault_ip: 0x1023,
            tpidrro_el0: 0x1024,
            reserved: 0,
        }
    }

    fn fresh_slots() -> crate::trap::InFlightSlots {
        [const { core::sync::atomic::AtomicPtr::new(core::ptr::null_mut()) };
            crate::svc_dispatch::RETURN_FRAME_CORES]
    }

    fn fresh_staging() -> crate::trap::RestoreStaging {
        [const {
            [const { core::sync::atomic::AtomicU64::new(0) };
                crate::trap::TRAP_FRAME_CONTEXT_WORDS as usize]
        }; crate::svc_dispatch::RETURN_FRAME_CORES]
    }

    /// WS-ZA ZA5.2: a run of user words lands in the core's persistent
    /// buffer as address/word pairs, and a run the HAL refuses writes nothing.
    #[test]
    fn ffi_capture_user_words_writes_the_cores_buffer() {
        const PAGE: u64 = 4096;
        let ram_page = crate::mmu::KERNEL_RESERVED_END + 0x5000;
        let covered =
            |base: u64, size: u64| base >= crate::mmu::KERNEL_RESERVED_END && size <= PAGE;
        let buffers = crate::user_translation::EntryWordBuffers::new();
        // SAFETY: this test is the only user of `buffers`.
        unsafe {
            buffers.install_headers();
            assert_eq!(
                capture_user_words_in(&buffers, 1, 0, ram_page + 16, 3, covered),
                Some(())
            );
            assert!(
                capture_user_words_in(&buffers, 1, 3, ram_page + PAGE - 8, 2, covered).is_none()
            );
            assert!(capture_user_words_in(&buffers, 1, 3, ram_page + 4, 1, covered).is_none());
        }
        let o = buffers.object(1).expect("core 1");
        // SAFETY: `o` is core 1's live, persistent scalar array.
        unsafe {
            assert_eq!(crate::lean_runtime::header_ref(o).rc, 0);
            let data = crate::lean_runtime::array::sarray_bytes(o);
            assert_eq!(data[..8], (ram_page + 16).to_le_bytes());
            assert_eq!(data[32..40], (ram_page + 32).to_le_bytes());
            assert!(data[48..64].iter().all(|b| *b == 0));
        }
    }

    /// `ffi_trap_context`'s `Option` encoding, which the compiled Lean
    /// switches on with `lean_obj_tag`: no published frame is `none`
    /// (`lean_box(0)`); a published frame is `some` — tag `1`, one object
    /// field — holding the frame's 37 words in layout order, each at its
    /// own offset (every register of the frame is distinct, so a word read
    /// from the wrong position fails).  **WS-CV CV3.1**: both objects are the
    /// core's persistent ones — non-heap headers (`m_rc = 0`, `m_cs_sz` 304
    /// and 16), unchanged by `lean_dec`, the same two objects on every trap,
    /// and no allocation made (the monotone counter, which an object
    /// allocated and freed inside the call would still advance).
    #[test]
    fn ffi_trap_context_answers_the_cores_persistent_objects() {
        let slots = fresh_slots();
        let objects = crate::trap::InFlightContextObjects::new();
        // SAFETY: this test is the only user of `objects`.
        let none = unsafe { ffi_trap_context_in(&slots, &objects, 1) };
        assert!(crate::lean_runtime::is_scalar(none));
        assert_eq!(none, crate::lean_runtime::boxed(0));

        let mut frame = distinct_frame();
        let expected = crate::trap::trap_frame_context(&frame);
        let before = crate::lean_platform::allocations();
        let some = {
            let _g = crate::trap::InFlightFrame::publish_in(&slots, 1, &mut frame);
            // SAFETY: this test is the only user of `objects`.
            unsafe { ffi_trap_context_in(&slots, &objects, 1) }
        };
        assert_eq!(
            crate::lean_platform::allocations(),
            before,
            "nothing allocated"
        );
        assert!(!crate::lean_runtime::is_scalar(some));
        let context = objects.context_object(1).expect("core 1 has an object");
        // SAFETY: `some` and `context` are core 1's persistent objects.
        unsafe {
            let header = crate::lean_runtime::header_ref(some);
            assert_eq!(
                (header.rc, header.cs_sz, header.tag, header.other),
                (0, 16, 1, 1)
            );
            assert_eq!(crate::lean_runtime::ctor_get(some, 0), context);
            let header = crate::lean_runtime::header_ref(context);
            assert_eq!(
                (header.rc, header.cs_sz, header.tag, header.other),
                (0, 304, 0, 0)
            );
            let words: crate::trap::TrapContextWords =
                core::array::from_fn(|i| crate::lean_runtime::ctor_get_u64(context, 8 * i));
            assert_eq!(words, expected);
            assert_eq!(crate::lean_runtime::ctor_get_u64(context, 8 * 7), 0x1007);
            assert_eq!(
                crate::lean_runtime::ctor_get_u64(context, 8 * 33),
                0x2000_0000
            );
            // Persistence: the compiled Lean's `lean_dec` leaves both alone.
            crate::lean_runtime::dec(some);
            crate::lean_runtime::dec(context);
            assert_eq!(crate::lean_runtime::header_ref(some).rc, 0);
            assert_eq!(crate::lean_runtime::header_ref(context).rc, 0);
        }

        // The next trap on the core rewrites the same object.
        let mut frame2 = distinct_frame();
        frame2.gprs[7] = 0x7777;
        let again = {
            let _g = crate::trap::InFlightFrame::publish_in(&slots, 1, &mut frame2);
            // SAFETY: this test is the only user of `objects`.
            unsafe { ffi_trap_context_in(&slots, &objects, 1) }
        };
        assert_eq!(again, some);
        // SAFETY: `context` is core 1's persistent object.
        let rewritten = unsafe { crate::lean_runtime::ctor_get_u64(context, 8 * 7) };
        assert_eq!(rewritten, 0x7777);

        // Another core's slot and objects are not this core's.
        // SAFETY: this test is the only user of `objects`.
        let other = unsafe { ffi_trap_context_in(&slots, &objects, 0) };
        assert_eq!(other, crate::lean_runtime::boxed(0));
        assert_ne!(objects.context_object(0), Some(context));
        assert_eq!(
            objects.context_object(crate::svc_dispatch::RETURN_FRAME_CORES),
            None
        );
    }

    /// `ffi_restore_stage_context` stages the words of the object it is
    /// handed, in layout order, into the core's staging buffer, and answers
    /// the `BaseIO Unit` value.
    #[test]
    fn ffi_restore_stage_context_stages_the_objects_words() {
        let staging = fresh_staging();
        let words: crate::trap::TrapContextWords =
            core::array::from_fn(|i| 0x8000_0000_0000_0100 + (i as u64) * 0x11);
        let context = trap_context_to_lean(&words);
        // SAFETY: `context` is the live object just built.
        let unit = unsafe { ffi_restore_stage_context_in(&staging, 2, context) };
        assert_eq!(unit, crate::lean_runtime::base_io_unit());
        for (i, word) in words.iter().enumerate() {
            assert_eq!(
                staging[2][i].load(core::sync::atomic::Ordering::Relaxed),
                *word
            );
        }
        assert_eq!(staging[1][0].load(core::sync::atomic::Ordering::Relaxed), 0);
        // SAFETY: the object is borrowed by the stage; the owner releases it.
        unsafe { crate::lean_runtime::dec(context) };
    }

    /// A refused object halts (`gic::halt_all`, which on the host lane panics
    /// in `cpu::fatal_halt`) rather than staging anything: here `none`, the
    /// scalar the Lean caller could only hand over by a defect.
    #[test]
    #[should_panic(expected = "fail-closed halt reached")]
    fn ffi_restore_stage_context_halts_on_a_refused_object() {
        let staging = fresh_staging();
        // SAFETY: a scalar is refused before any dereference.
        let _ = unsafe { ffi_restore_stage_context_in(&staging, 0, crate::lean_runtime::boxed(0)) };
    }

    /// A refused stage — a core outside the staging buffers — halts too.
    #[test]
    #[should_panic(expected = "fail-closed halt reached")]
    fn ffi_restore_stage_context_halts_on_a_refused_stage() {
        let staging = fresh_staging();
        let context = trap_context_to_lean(&[0; crate::trap::TRAP_FRAME_CONTEXT_WORDS as usize]);
        // SAFETY: `context` is the live object just built.
        let _ = unsafe {
            ffi_restore_stage_context_in(&staging, crate::svc_dispatch::RETURN_FRAME_CORES, context)
        };
    }

    /// An FP/SIMD context with a distinct value in every one of its 66 words.
    fn distinct_fp_words() -> crate::fp_context::FpContextWords {
        core::array::from_fn(|i| 0x4000_0000_0000_0000 + (i as u64) * 0x0101)
    }

    fn fresh_fp_buffers() -> crate::fp_context::FpBuffers {
        [const { crate::fp_context::FpBuffer::new() }; crate::svc_dispatch::RETURN_FRAME_CORES]
    }

    /// The FP/SIMD context boundary loses nothing: 66 words marshalled into a
    /// Lean `FpContext` read back as the same words, at offsets `8 · i`, and
    /// the object has the constructor shape the compiled Lean allocates
    /// (`lean_alloc_ctor(0, 0, 528)`, 536 bytes).
    #[test]
    fn an_fp_context_round_trips_through_its_lean_object() {
        let words = distinct_fp_words();
        let o = fp_context_to_lean(&words);
        // SAFETY: `o` is the live `FpContext` just built.
        unsafe {
            let header = crate::lean_runtime::header_ref(o);
            assert_eq!((header.tag, header.other), (0, 0));
            assert_eq!(
                crate::lean_runtime::allocated_bytes(o),
                Some(FP_CONTEXT_OBJECT_BYTES)
            );
            for (i, word) in words.iter().enumerate() {
                assert_eq!(crate::lean_runtime::ctor_get_u64(o, 8 * i), *word);
            }
            assert_eq!(fp_context_of_lean(o), Some(words));
            crate::lean_runtime::dec(o);
        }
    }

    /// An object that is not an `FpContext`'s shape is refused, not read: a
    /// scalar, another constructor tag, a constructor with object fields —
    /// and a `RegisterFile`, the other scalar-words context, on its size.
    #[test]
    fn an_fp_context_of_another_shape_is_refused() {
        // SAFETY: each argument is a scalar or a live object built here.
        unsafe {
            assert_eq!(fp_context_of_lean(crate::lean_runtime::boxed(0)), None);
            let tagged = crate::lean_runtime::alloc_ctor(1, 0, FP_CONTEXT_SCALAR_BYTES);
            assert_eq!(fp_context_of_lean(tagged), None);
            crate::lean_runtime::dec(tagged);
            let with_fields = crate::lean_runtime::alloc_ctor(0, 1, FP_CONTEXT_SCALAR_BYTES);
            crate::lean_runtime::ctor_set(with_fields, 0, crate::lean_runtime::boxed(0));
            assert_eq!(fp_context_of_lean(with_fields), None);
            crate::lean_runtime::dec(with_fields);
            let trap = trap_context_to_lean(&[0; crate::trap::TRAP_FRAME_CONTEXT_WORDS as usize]);
            assert_eq!(fp_context_of_lean(trap), None);
            let fp = fp_context_to_lean(&[0; crate::fp_context::FP_CONTEXT_WORDS]);
            assert_eq!(trap_context_of_lean(fp), None);
            crate::lean_runtime::dec(trap);
            crate::lean_runtime::dec(fp);
        }
    }

    /// A tag-0 constructor with no object fields — the header an `FpContext`
    /// carries — but fewer scalar bytes is refused on its allocated size, not
    /// read past its end; the one-word-short case (528 bytes, one class below
    /// `FP_CONTEXT_OBJECT_BYTES`) is the boundary.
    #[test]
    fn a_shorter_fp_context_is_refused_on_its_size() {
        for scalar_bytes in [0, 8, FP_CONTEXT_SCALAR_BYTES - 8] {
            let short = crate::lean_runtime::alloc_ctor(0, 0, scalar_bytes);
            // SAFETY: `short` is a live object built here.
            unsafe {
                let header = crate::lean_runtime::header_ref(short);
                assert_eq!((header.tag, header.other), (0, 0));
                assert!(
                    crate::lean_runtime::allocated_bytes(short).unwrap() < FP_CONTEXT_OBJECT_BYTES
                );
                assert_eq!(fp_context_of_lean(short), None);
                crate::lean_runtime::dec(short);
            }
        }
    }

    /// A tag-0 constructor with no object fields and **more** scalar bytes is
    /// refused on its size as a shorter one is: a 67th `UInt64` field added to
    /// the Lean structure alone would reach here as a 544-byte object.
    /// Break-the-relation: with `!=` weakened to `<` the objects below are
    /// accepted.
    #[test]
    fn a_longer_fp_context_is_refused_on_its_size() {
        for scalar_bytes in [FP_CONTEXT_SCALAR_BYTES + 8, FP_CONTEXT_SCALAR_BYTES + 72] {
            let long = crate::lean_runtime::alloc_ctor(0, 0, scalar_bytes);
            // SAFETY: `long` is a live object built here.
            unsafe {
                let header = crate::lean_runtime::header_ref(long);
                assert_eq!((header.tag, header.other), (0, 0));
                assert!(
                    crate::lean_runtime::allocated_bytes(long).unwrap() > FP_CONTEXT_OBJECT_BYTES
                );
                assert_eq!(fp_context_of_lean(long), None);
                crate::lean_runtime::dec(long);
            }
        }
    }

    /// A pointer the heap does not hold as a live allocation is refused
    /// before it is dereferenced: an address no heap serves, and an object
    /// already freed.
    #[test]
    fn an_fp_context_pointer_outside_the_heap_is_refused() {
        let words = [0u64; crate::fp_context::FP_CONTEXT_WORDS];
        let outside = core::ptr::addr_of!(words)
            .cast_mut()
            .cast::<crate::lean_runtime::LeanObject>();
        // SAFETY: `outside` is refused on the heap's metadata, never read.
        assert_eq!(unsafe { fp_context_of_lean(outside) }, None);
        let freed = fp_context_to_lean(&words);
        // SAFETY: `freed` is the live object just built; the release frees it,
        // and the refusal below reads only the heap's metadata.
        unsafe {
            crate::lean_runtime::dec(freed);
            assert_eq!(crate::lean_runtime::allocated_bytes(freed), None);
            assert_eq!(fp_context_of_lean(freed), None);
        }
    }

    /// The capture into an exclusive context rewrites that very object; into a
    /// shared one it leaves the shared object as it was and answers a fresh one.
    #[test]
    fn ffi_fp_capture_into_rewrites_an_exclusive_context_in_place() {
        let words = distinct_fp_words();
        let owned = fp_context_to_lean(&words);
        // SAFETY: `owned` is the live object just built, its one reference
        // handed over.
        let o = unsafe { ffi_fp_capture_into(owned) };
        assert_eq!(o, owned);
        // SAFETY: `o` is live.
        unsafe {
            assert_eq!(
                fp_context_of_lean(o),
                Some([0; crate::fp_context::FP_CONTEXT_WORDS])
            );
            crate::lean_runtime::dec(o);
        }
        let shared = fp_context_to_lean(&words);
        // SAFETY: `shared` is live; the extra reference is the one kept here.
        unsafe { crate::lean_runtime::inc(shared) };
        // SAFETY: one of the two references is handed over.
        let fresh = unsafe { ffi_fp_capture_into(shared) };
        assert_ne!(fresh, shared);
        // SAFETY: both are live.
        unsafe {
            assert_eq!(fp_context_of_lean(shared), Some(words));
            assert_eq!(
                fp_context_of_lean(fresh),
                Some([0; crate::fp_context::FP_CONTEXT_WORDS])
            );
            crate::lean_runtime::dec(fresh);
            crate::lean_runtime::dec(shared);
        }
    }

    /// `ffi_fp_stage_context` stages the 66 words of the object it is handed,
    /// each at its own position, into the core's load buffer and no other
    /// core's, and answers the `BaseIO Unit` value.
    #[test]
    fn ffi_fp_stage_context_stages_the_objects_words() {
        let buffers = fresh_fp_buffers();
        let words = distinct_fp_words();
        let context = fp_context_to_lean(&words);
        // SAFETY: `context` is the live object just built.
        let unit = unsafe { ffi_fp_stage_context_in(&buffers, 2, context) };
        assert_eq!(unit, crate::lean_runtime::base_io_unit());
        assert_eq!(buffers[2].words(), words);
        assert_eq!(buffers[1].words(), [0; crate::fp_context::FP_CONTEXT_WORDS]);
        // SAFETY: the object is borrowed by the stage; the owner releases it.
        unsafe { crate::lean_runtime::dec(context) };
    }

    /// A refused object halts rather than staging anything: here a
    /// `RegisterFile`, the other scalar-words context, refused on its size.
    #[test]
    #[should_panic(expected = "fail-closed halt reached")]
    fn ffi_fp_stage_context_halts_on_a_refused_object() {
        let buffers = fresh_fp_buffers();
        let trap = trap_context_to_lean(&[0; crate::trap::TRAP_FRAME_CONTEXT_WORDS as usize]);
        // SAFETY: `trap` is the live object just built, refused on its size.
        let _ = unsafe { ffi_fp_stage_context_in(&buffers, 0, trap) };
    }

    /// A core outside the load buffers halts too.
    #[test]
    #[should_panic(expected = "fail-closed halt reached")]
    fn ffi_fp_stage_context_halts_on_a_refused_core() {
        let buffers = fresh_fp_buffers();
        let context = fp_context_to_lean(&[0; crate::fp_context::FP_CONTEXT_WORDS]);
        // SAFETY: `context` is the live object just built.
        let _ = unsafe {
            ffi_fp_stage_context_in(&buffers, crate::svc_dispatch::RETURN_FRAME_CORES, context)
        };
    }

    // ========================================================================
    // WS-SM SM1.B.5 — ffi_current_core_id export tests
    // ========================================================================

    #[test]
    fn ffi_current_core_id_returns_zero_on_host() {
        // SM1.B.5: on host the FFI export returns 0 because
        // `current_core_id_from_tpidr` reads from
        // `PER_CPU_DATA[0].core_id` = 0.  Asserting equality (not
        // just `<`) makes the host stub's behaviour explicit so a
        // future regression that breaks the stub surfaces here.
        assert_eq!(ffi_current_core_id(), 0);
    }

    #[test]
    fn ffi_current_core_id_in_range() {
        // SM1.B.5: the returned core_id must satisfy
        // `core_id < PlatformBinding.coreCount`.  The Lean wrapper
        // (`Concurrency.currentCoreId`) re-checks this to recover
        // a typed `Fin numCores`; a regression that returned an
        // out-of-range value would panic at the Lean side, but we
        // double-check on the Rust side too.
        let id = ffi_current_core_id();
        assert!(
            (id as usize) < crate::per_cpu::PER_CPU_DATA.len(),
            "ffi_current_core_id() = {} ≥ coreCount = {}",
            id,
            crate::per_cpu::PER_CPU_DATA.len()
        );
    }

    #[test]
    fn ffi_current_core_id_matches_per_cpu_accessor() {
        // SM1.B.5: the FFI export must agree with the underlying
        // `current_core_id_from_tpidr` accessor.  This catches a
        // future regression where one is updated but not the other.
        assert_eq!(
            ffi_current_core_id(),
            crate::per_cpu::current_core_id_from_tpidr()
        );
    }

    // ========================================================================
    // WS-SM SM1.E.4 — `ffi_tlbi_for_sharing` dispatcher tests
    //
    // The dispatcher routes the (domain_tag, op_tag, asid, vaddr) tuple
    // to one of the eight underlying IS/OS TLBI variants.  Tests
    // exercise every combination + the defensive fallback for
    // unrecognised tags.
    // ========================================================================

    #[test]
    fn ffi_tlbi_for_sharing_inner_vmalle1_no_panic() {
        // (Inner, Vmalle1) → tlbi_vmalle1is via the dispatcher.
        ffi_tlbi_for_sharing(0, 0, 0, 0);
    }

    #[test]
    fn ffi_tlbi_for_sharing_outer_vmalle1_no_panic() {
        // (Outer, Vmalle1) → tlbi_vmalle1os via the dispatcher.
        ffi_tlbi_for_sharing(1, 0, 0, 0);
    }

    #[test]
    fn ffi_tlbi_for_sharing_inner_vae1_no_panic() {
        ffi_tlbi_for_sharing(0, 1, 42, 0x1000);
    }

    #[test]
    fn ffi_tlbi_for_sharing_outer_vae1_no_panic() {
        ffi_tlbi_for_sharing(1, 1, 42, 0x1000);
    }

    #[test]
    fn ffi_tlbi_for_sharing_inner_aside1_no_panic() {
        ffi_tlbi_for_sharing(0, 2, 7, 0);
    }

    #[test]
    fn ffi_tlbi_for_sharing_outer_aside1_no_panic() {
        ffi_tlbi_for_sharing(1, 2, 7, 0);
    }

    #[test]
    fn ffi_tlbi_for_sharing_inner_vale1_no_panic() {
        ffi_tlbi_for_sharing(0, 3, 3, 0x4000);
    }

    #[test]
    fn ffi_tlbi_for_sharing_outer_vale1_no_panic() {
        ffi_tlbi_for_sharing(1, 3, 3, 0x4000);
    }

    // ----------------------------------------------------------------
    // SM1.E.4 audit-pass-1: fail-closed contract for unknown tags.
    //
    // The pre-audit `ffi_tlbi_for_sharing` had silent fallbacks for
    // unknown domain_tag (→ Inner) and op_tag (→ no-op).  Both were
    // unsafe: the caller assumed the TLB was invalidated, but the
    // fallbacks silently changed the broadcast scope (Inner on a
    // multi-cluster topology leaves stale translations on other
    // clusters) or skipped the invalidation entirely.
    //
    // The post-audit dispatcher panics on out-of-range tags (fails
    // closed under `panic = "abort"`).  The panic itself cannot be
    // exercised here because Rust edition 2021 treats panic-across-
    // `extern "C"` as `non-unwinding panic. aborting.` — the test
    // process would abort with SIGABRT.
    //
    // Instead we test the FACTORED-OUT decoder helpers
    // (`decode_sharing_domain_tag`, `decode_tlb_invalidation_tag`)
    // which return `Option` and can be exercised cleanly.  The FFI
    // wrapper's `match ... { Some => use, None => panic!() }`
    // pattern means decoder coverage is a faithful proxy for FFI
    // coverage.

    #[test]
    fn decode_sharing_domain_tag_accepts_0_and_1() {
        // Audit-pass-1: the only valid tags are 0 (Inner) and 1 (Outer).
        assert_eq!(
            decode_sharing_domain_tag(0),
            Some(crate::tlb::SharingDomain::Inner)
        );
        assert_eq!(
            decode_sharing_domain_tag(1),
            Some(crate::tlb::SharingDomain::Outer)
        );
    }

    #[test]
    fn decode_sharing_domain_tag_rejects_out_of_range() {
        // Audit-pass-1: every other value rejects via None.  The FFI
        // wrapper translates None into a panic that aborts the kernel.
        assert_eq!(decode_sharing_domain_tag(2), None);
        assert_eq!(decode_sharing_domain_tag(3), None);
        assert_eq!(decode_sharing_domain_tag(99), None);
        assert_eq!(decode_sharing_domain_tag(u32::MAX), None);
    }

    #[test]
    fn decode_sharing_domain_tag_const_callable() {
        // Audit-pass-1: decoder is `const fn` so call sites with
        // literal arguments evaluate at compile time.
        const D0: Option<crate::tlb::SharingDomain> = decode_sharing_domain_tag(0);
        const D2: Option<crate::tlb::SharingDomain> = decode_sharing_domain_tag(2);
        assert_eq!(D0, Some(crate::tlb::SharingDomain::Inner));
        assert_eq!(D2, None);
    }

    #[test]
    fn decode_tlb_invalidation_tag_accepts_0_to_3() {
        // Audit-pass-1: the four valid op_tags map to typed variants.
        assert_eq!(
            decode_tlb_invalidation_tag(0, 0, 0),
            Some(crate::tlb::TlbInvalidation::Vmalle1)
        );
        assert_eq!(
            decode_tlb_invalidation_tag(1, 42, 0x1000),
            Some(crate::tlb::TlbInvalidation::Vae1 {
                asid: 42,
                vaddr: 0x1000
            })
        );
        assert_eq!(
            decode_tlb_invalidation_tag(2, 7, 0),
            Some(crate::tlb::TlbInvalidation::Aside1 { asid: 7 })
        );
        assert_eq!(
            decode_tlb_invalidation_tag(3, 3, 0x4000),
            Some(crate::tlb::TlbInvalidation::Vale1 {
                asid: 3,
                vaddr: 0x4000
            })
        );
    }

    #[test]
    fn decode_tlb_invalidation_tag_rejects_out_of_range() {
        // Audit-pass-1: any tag >= 4 returns None.  The FFI wrapper
        // translates None into a panic.
        assert_eq!(decode_tlb_invalidation_tag(4, 0, 0), None);
        assert_eq!(decode_tlb_invalidation_tag(5, 0, 0), None);
        assert_eq!(decode_tlb_invalidation_tag(99, 0, 0), None);
        assert_eq!(decode_tlb_invalidation_tag(u32::MAX, 0, 0), None);
    }

    #[test]
    fn decode_tlb_invalidation_tag_const_callable() {
        // Audit-pass-1: decoder is `const fn`.
        const OP_VMALLE1: Option<crate::tlb::TlbInvalidation> =
            decode_tlb_invalidation_tag(0, 0, 0);
        const OP_BAD: Option<crate::tlb::TlbInvalidation> = decode_tlb_invalidation_tag(4, 0, 0);
        assert_eq!(OP_VMALLE1, Some(crate::tlb::TlbInvalidation::Vmalle1));
        assert_eq!(OP_BAD, None);
    }

    #[test]
    fn decode_tlb_invalidation_tag_vmalle1_discards_operands() {
        // Audit-pass-1: Vmalle1 (op_tag=0) ignores asid and vaddr.
        // Verify the variant is identical regardless of operand inputs.
        let with_zeros = decode_tlb_invalidation_tag(0, 0, 0);
        let with_data = decode_tlb_invalidation_tag(0, 0xFFFF, 0xDEAD_BEEF);
        assert_eq!(with_zeros, Some(crate::tlb::TlbInvalidation::Vmalle1));
        assert_eq!(with_data, Some(crate::tlb::TlbInvalidation::Vmalle1));
        assert_eq!(with_zeros, with_data);
    }

    #[test]
    fn decode_tlb_invalidation_tag_aside1_discards_vaddr() {
        // Audit-pass-1: Aside1 (op_tag=2) carries asid but ignores vaddr.
        let with_zero = decode_tlb_invalidation_tag(2, 5, 0);
        let with_data = decode_tlb_invalidation_tag(2, 5, 0xDEAD_BEEF);
        assert_eq!(
            with_zero,
            Some(crate::tlb::TlbInvalidation::Aside1 { asid: 5 })
        );
        assert_eq!(
            with_data,
            Some(crate::tlb::TlbInvalidation::Aside1 { asid: 5 })
        );
        assert_eq!(with_zero, with_data);
    }

    #[test]
    fn decode_signature_pins() {
        // Audit-pass-1: pin decoder signatures so a future refactor
        // (e.g., changing Option to Result) breaks compilation here.
        let _: fn(u32) -> Option<crate::tlb::SharingDomain> = decode_sharing_domain_tag;
        let _: fn(u32, u16, u64) -> Option<crate::tlb::TlbInvalidation> =
            decode_tlb_invalidation_tag;
    }

    #[test]
    fn ffi_tlbi_for_sharing_signature_pin() {
        // Pin the FFI signature.  A future ABI change would break
        // every Lean caller — pinning here surfaces the regression
        // at compile time.
        let _: extern "C" fn(u32, u32, u16, u64) -> crate::lean_runtime::Obj = ffi_tlbi_for_sharing;
    }

    #[test]
    fn ffi_tlbi_for_sharing_combinatorial_coverage() {
        // SM1.E.4: cover every valid (domain, op) combination in one
        // tight loop.  This is the structural witness that the
        // dispatcher's match expression is exhaustive over the
        // documented tag range.
        for domain_tag in [0u32, 1] {
            for op_tag in [0u32, 1, 2, 3] {
                ffi_tlbi_for_sharing(domain_tag, op_tag, 1, 0x1000);
            }
        }
    }

    // ========================================================================
    // WS-SM SM1.F.6 — SGI primitive FFI export tests
    // ========================================================================

    #[test]
    fn ffi_send_sgi_no_panic_on_host() {
        // Host stub: GICD_SGIR write is a no-op via mmio_write32;
        // verify the FFI boundary doesn't panic.
        ffi_send_sgi(0x0F, 0); // INTID 0 (reschedule) to all cores
        ffi_send_sgi(0x01, 4); // INTID 4 (haltAll) to CPU 0 only
    }

    // ----------------------------------------------------------------
    // SM1.F.6: out-of-range INTID rejection.
    //
    // The FFI exports forward to `gic::send_sgi*` which panics on
    // INTID >= 16.  We do NOT exercise the panic via #[should_panic]
    // here because Rust's behaviour on panic across an `extern "C"`
    // boundary is `non-unwinding panic. aborting.` even under the
    // test profile (the `extern "C"` ABI does not support unwind by
    // default at edition 2021).
    //
    // The bound enforcement is tested via the underlying
    // `gic::tests::sm1f{2,3,4}_send_sgi*_panics_on_intid_16` tests
    // which exercise the panic at the safe Rust call site, before
    // the FFI boundary is crossed.  We pin the FFI signature here
    // and rely on the underlying gic test suite for the bound proof.

    #[test]
    fn ffi_send_sgi_signature_pin() {
        // Pin every FFI export's signature.
        let _: extern "C" fn(u8, u8) -> crate::lean_runtime::Obj = ffi_send_sgi;
    }

    #[test]
    fn ffi_send_sgi_covers_every_kernel_reserved_intid() {
        // SM0.H reserves SGI INTIDs 0..4 for kernel coordination.
        // Verify every reserved INTID is callable through the FFI.
        for intid in 0..5u8 {
            ffi_send_sgi(0x0F, intid);
        }
    }

    // ========================================================================
    // WS-SM SM1.I.4 — per-core stats FFI export tests
    // ========================================================================
    //
    // All four FFI exports forward to `per_cpu_stats::*_count_for(core_id)`.
    // Tests verify:
    //   1. Out-of-range `core_id` returns 0 (defensive contract).
    //   2. In-range `core_id` returns a valid u64 (cannot panic).
    //   3. FFI signatures are pinned.
    //
    // We do NOT exercise the WRITE path (record_*) via the FFI because
    // the production write path is `handle_irq_per_core` /
    // `handle_synchronous_exception`, not the FFI surface.

    #[test]
    fn ffi_per_core_irq_count_in_range_returns_snapshot() {
        // The counter may have been advanced by other tests running
        // in parallel; we just verify the call returns a u64 without
        // panicking.
        for core_id in 0..4u64 {
            let _ = ffi_per_core_irq_count(core_id);
        }
    }

    #[test]
    fn ffi_per_core_irq_count_out_of_range_returns_zero() {
        assert_eq!(ffi_per_core_irq_count(4), 0);
        assert_eq!(ffi_per_core_irq_count(100), 0);
        assert_eq!(ffi_per_core_irq_count(u64::MAX), 0);
    }

    #[test]
    fn ffi_per_core_timer_tick_count_out_of_range_returns_zero() {
        assert_eq!(ffi_per_core_timer_tick_count(4), 0);
        assert_eq!(ffi_per_core_timer_tick_count(u64::MAX), 0);
    }

    #[test]
    fn ffi_per_core_sgi_count_out_of_range_returns_zero() {
        assert_eq!(ffi_per_core_sgi_count(4), 0);
        assert_eq!(ffi_per_core_sgi_count(u64::MAX), 0);
    }

    #[test]
    fn ffi_per_core_syscall_count_out_of_range_returns_zero() {
        assert_eq!(ffi_per_core_syscall_count(4), 0);
        assert_eq!(ffi_per_core_syscall_count(u64::MAX), 0);
    }

    #[test]
    fn ffi_per_core_stats_signatures_pinned() {
        // Pin every per-core stats FFI export signature.  A future
        // ABI change that broke the Lean caller would surface here.
        let _: extern "C" fn(u64) -> u64 = ffi_per_core_irq_count;
        let _: extern "C" fn(u64) -> u64 = ffi_per_core_timer_tick_count;
        let _: extern "C" fn(u64) -> u64 = ffi_per_core_sgi_count;
        let _: extern "C" fn(u64) -> u64 = ffi_per_core_syscall_count;
    }

    // ----------------------------------------------------------------
    // SM1.I.4 audit-pass-1: u64 truncation defense for FFI bound check.
    //
    // The FFI accepts `u64` but the inner accessor takes `usize`.  A
    // hypothetical 32-bit port would truncate `core_id` to `u32` via
    // `as usize`, so a probe like `0x1_0000_0001` would alias slot
    // 1.  The defense-in-depth fix performs the bound check in u64
    // space BEFORE the cast.  On the only target (aarch64, 64-bit),
    // u64 == usize so the cast is identity; these tests still
    // exercise the bound-check path for adversarial inputs.
    // ----------------------------------------------------------------

    #[test]
    fn ffi_per_core_irq_count_rejects_u64_with_high_bits_aliasing_slot() {
        // 0x1_0000_0001 on a 32-bit target would truncate to 1 (in-
        // range).  On aarch64 the value is far out of range so the
        // bound check returns 0.
        assert_eq!(ffi_per_core_irq_count(0x1_0000_0001), 0);
        assert_eq!(ffi_per_core_irq_count(0x1_0000_0000), 0);
        assert_eq!(ffi_per_core_irq_count(0xFFFF_FFFF_0000_0000), 0);
    }

    #[test]
    fn ffi_per_core_timer_tick_count_rejects_u64_with_high_bits_aliasing_slot() {
        assert_eq!(ffi_per_core_timer_tick_count(0x1_0000_0001), 0);
        assert_eq!(ffi_per_core_timer_tick_count(0xFFFF_FFFF_0000_0000), 0);
    }

    #[test]
    fn ffi_per_core_sgi_count_rejects_u64_with_high_bits_aliasing_slot() {
        assert_eq!(ffi_per_core_sgi_count(0x1_0000_0001), 0);
        assert_eq!(ffi_per_core_sgi_count(0xFFFF_FFFF_0000_0000), 0);
    }

    #[test]
    fn ffi_per_core_syscall_count_rejects_u64_with_high_bits_aliasing_slot() {
        assert_eq!(ffi_per_core_syscall_count(0x1_0000_0001), 0);
        assert_eq!(ffi_per_core_syscall_count(0xFFFF_FFFF_0000_0000), 0);
    }

    // ========================================================================
    // WS-SM SM5.B.7 — Per-core context-switch FFI seam tests
    //
    // `ffi_switch_to_thread` records a per-core current-thread id; tests that
    // mutate + observe `PER_CPU_CURRENT_THREAD` are serialised through
    // `SWITCH_TARGET_TEST_MUTEX` so cargo's parallel runner cannot race two
    // writers/readers on the same core slot.
    // ========================================================================

    static SWITCH_TARGET_TEST_MUTEX: std::sync::Mutex<()> = std::sync::Mutex::new(());

    #[test]
    fn ffi_switch_to_thread_records_and_reads_back_per_core() {
        let _guard = SWITCH_TARGET_TEST_MUTEX
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        // Distinct tids to distinct cores; each core reads back exactly its own
        // recorded tid (no cross-core aliasing — the per-core isolation).
        for core_id in 0..4u64 {
            let tid = 0x100 + core_id;
            assert_eq!(
                ffi_switch_to_thread(tid, core_id),
                0,
                "record must succeed for core {core_id}"
            );
        }
        for core_id in 0..4u64 {
            assert_eq!(
                per_core_current_thread(core_id),
                0x100 + core_id,
                "core {core_id} must read back its own recorded tid"
            );
        }
    }

    #[test]
    fn ffi_switch_to_thread_out_of_range_returns_error_status() {
        // Out-of-range core_id returns the non-zero (1) status and records nothing.
        assert_eq!(ffi_switch_to_thread(7, 4), 1);
        assert_eq!(ffi_switch_to_thread(7, 100), 1);
        assert_eq!(ffi_switch_to_thread(7, u64::MAX), 1);
    }

    #[test]
    fn ffi_switch_to_thread_out_of_range_records_nothing() {
        let _guard = SWITCH_TARGET_TEST_MUTEX
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        // Record a known value on core 0, then attempt an out-of-range switch:
        // core 0's slot must be untouched (the out-of-range path stores nothing).
        assert_eq!(ffi_switch_to_thread(0xABC, 0), 0);
        assert_eq!(ffi_switch_to_thread(0xDEF, 4), 1);
        assert_eq!(per_core_current_thread(0), 0xABC);
    }

    #[test]
    fn per_core_current_thread_out_of_range_returns_sentinel() {
        assert_eq!(per_core_current_thread(4), NO_CURRENT_THREAD);
        assert_eq!(per_core_current_thread(100), NO_CURRENT_THREAD);
        assert_eq!(per_core_current_thread(u64::MAX), NO_CURRENT_THREAD);
    }

    #[test]
    fn ffi_switch_to_thread_rejects_u64_high_bits_aliasing_slot() {
        // Same u64-before-cast defense as the per-core stats FFI: a high-bit
        // core_id (which a 32-bit `as usize` would truncate to an in-range slot)
        // is rejected in u64 space — switch returns 1 and records nothing; read
        // returns the sentinel.
        assert_eq!(ffi_switch_to_thread(9, 0x1_0000_0001), 1);
        assert_eq!(ffi_switch_to_thread(9, 0xFFFF_FFFF_0000_0000), 1);
        assert_eq!(per_core_current_thread(0x1_0000_0001), NO_CURRENT_THREAD);
        assert_eq!(
            per_core_current_thread(0xFFFF_FFFF_0000_0000),
            NO_CURRENT_THREAD
        );
    }

    #[test]
    fn ffi_switch_signatures_pinned() {
        // Pin the SM5.B.7 FFI export signatures; an ABI change breaking the
        // Lean `@[extern]` callers would surface here.
        let _: extern "C" fn(u64, u64) -> u64 = ffi_switch_to_thread;
        let _: fn(u64) -> u64 = per_core_current_thread;
    }

    // ----------------------------------------------------------------
    // WS-SM SM7.A.3 / SM7.F.3 — shootdown acknowledgment FFI exports.
    //
    // Mutating valid-input coverage lives in shootdown.rs on
    // stack-local slices; the tests here pin the FFI contract only —
    // the fail-closed u64-space validation (exercised on the ordinary
    // Rust inner form `shootdown_core_id_checked`, because a panic
    // inside the `extern "C"` wrappers cannot unwind across the C ABI
    // and would abort the test process), the read-only boot-state
    // observations, and the ABI signatures.
    // ----------------------------------------------------------------

    #[test]
    #[should_panic(expected = "ffi_shootdown_self_service_round: core_id 4 out of range")]
    fn shootdown_core_id_checked_panics_out_of_range() {
        let _ = shootdown_core_id_checked(4, "ffi_shootdown_self_service_round");
    }

    #[test]
    #[should_panic(
        expected = "ffi_shootdown_self_service_round: core_id 18446744073709551615 out of range"
    )]
    fn shootdown_core_id_checked_panics_at_u64_max() {
        let _ = shootdown_core_id_checked(u64::MAX, "ffi_shootdown_self_service_round");
    }

    #[test]
    #[should_panic(expected = "ffi_shootdown_wait_all_acked: core_id 4294967297 out of range")]
    fn shootdown_core_id_checked_rejects_u64_with_high_bits_aliasing_slot() {
        // 0x1_0000_0001 would truncate to slot 1 on a 32-bit usize;
        // the u64-space bound check must reject it BEFORE the cast.
        let _ = shootdown_core_id_checked(0x1_0000_0001, "ffi_shootdown_wait_all_acked");
    }

    #[test]
    fn shootdown_core_id_checked_passes_every_valid_core() {
        for core in 0..4u64 {
            assert_eq!(
                shootdown_core_id_checked(core, "test"),
                core as usize,
                "in-range core {} must pass through unchanged",
                core
            );
        }
    }

    #[test]
    fn ffi_shootdown_signatures_pinned() {
        // Pin every shootdown FFI export signature; an ABI change
        // that broke the Lean @[extern] bindings would surface here.
        let _: extern "C" fn(u64) -> u64 = ffi_shootdown_self_service_round;
        // PR #854 review: the wait carries the round's own online mask
        // (gen, initiator, online_mask, timeout_ticks) rather than
        // re-reading CORE_IRQ_READY on the Rust side.
        let _: extern "C" fn(u64, u64, u64, u64) -> u64 = ffi_shootdown_wait_all_acked;
        let _: extern "C" fn(u64, u64) -> crate::lean_runtime::Obj = ffi_shootdown_publish_commit;
    }

    /// **PR #854 review**: the fail-closed halt seam is non-returning
    /// at the ABI, not merely by convention — `-> !` cannot be satisfied
    /// by a function that falls through, so this fails to compile if
    /// it is ever softened.
    #[test]
    fn ffi_fatal_halt_signatures_are_never_returning() {
        let _: extern "C" fn(u64) -> ! = ffi_fatal_halt_all;
    }
}
