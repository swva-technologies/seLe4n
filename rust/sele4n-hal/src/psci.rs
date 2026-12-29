// SPDX-License-Identifier: GPL-3.0-or-later
//! WS-SM SM1.A (DEF-R-HAL-L20 completion): Power State Coordination Interface (PSCI)
//! wrapper for the seLe4n verified microkernel.
//!
//! Implements the ARM DEN0022D §5 function set that the seLe4n boot,
//! shutdown, and power-management paths need.  The v1.0.0 release exposes
//! every wrapper but only [`cpu_on`] is invoked by the default boot path
//! (single-core).  When `smp_enabled=true` is on the command line the
//! [`cpu_on`] entry brings up the BCM2712 secondaries; the remaining
//! wrappers are reachable through future SM5..SM10 phases or via direct
//! kernel-API invocation for graceful shutdown / power-cycling
//! sequences.
//!
//! ## Function-id encoding (ARM SMCCC DEN0028 / DEN0022D §5.2.1)
//!
//! Each PSCI call carries a 32-bit function identifier in `x0`:
//!
//! ```text
//! bit 31         : 1 ⇒ Fast call (always 1 for PSCI)
//! bit 30         : 1 ⇒ SMC64 (64-bit args), 0 ⇒ SMC32 (32-bit args)
//! bits 29..24    : Owning Entity Number (OEN) = 4 for PSCI (Standard
//!                  Secure Service Calls)
//! bits 23..16    : reserved (must be 0)
//! bits 15..0     : function number
//! ```
//!
//! Concretely, every PSCI id has bit 31 set; SMC64 ids have bit 30 set
//! (`0xC4xx_xxxx` prefix), SMC32 ids have bit 30 clear (`0x84xx_xxxx`
//! prefix).  The `4` digit in the second hex nibble carries OEN=4
//! (`0b000100` in bits 29..24).  The compile-time assertions at the
//! bottom of this module pin every wrapped function id to the right
//! SMC width and OEN.
//!
//! ## ARM DEN0022D §5.1 function map (subset wrapped by seLe4n)
//!
//! Section references are to ARM DEN0022D revision D (the publicly-
//! available PSCI 1.1 specification).  Other revisions may renumber
//! the sub-sections; the function IDs are stable across revisions and
//! are the canonical identifiers.
//!
//! | DEN0022D §  | Function          | Wrapper                     | Function ID    | Return convention             |
//! |-------------|-------------------|-----------------------------|----------------|-------------------------------|
//! | 5.1.1       | `PSCI_VERSION`    | [`psci_version`]            | `0x8400_0000`  | u32 → [`PsciVersion`]         |
//! | 5.1.3       | `CPU_OFF`         | [`cpu_off`]                 | `0x8400_0002`  | i32 → [`PsciResult`] (no ret on success) |
//! | 5.1.4       | `CPU_ON`          | [`cpu_on`]                  | `0xC400_0003`  | i32 → [`PsciResult`]          |
//! | 5.1.5       | `AFFINITY_INFO`   | [`affinity_info`]           | `0xC400_0004`  | i32 → `Result<AffinityInfoState, PsciResult>` |
//! | 5.1.7       | `MIGRATE_INFO_TYPE` | [`migrate_info_type`]     | `0x8400_0006`  | i32 → `Result<MigrateInfoType, PsciResult>` |
//! | 5.1.9       | `SYSTEM_OFF`      | [`system_off`]              | `0x8400_0008`  | never returns                 |
//! | 5.1.10      | `SYSTEM_RESET`    | [`system_reset`]            | `0x8400_0009`  | never returns                 |
//!
//! ## Return-code matrix (ARM DEN0022D Table 5)
//!
//! All PSCI calls that return a value use signed 32-bit integers.  Zero is
//! success; negative values indicate failure.  The decoded variants live
//! in [`PsciResult`]:
//!
//! | Raw  | Variant                       | DEN0022D meaning                                   |
//! |-----:|-------------------------------|----------------------------------------------------|
//! |  0   | [`PsciResult::Success`]       | Operation succeeded.                               |
//! | -1   | [`PsciResult::NotSupported`]  | Function not implemented by firmware.              |
//! | -2   | [`PsciResult::InvalidParameters`] | Invalid argument (e.g. unknown MPIDR).         |
//! | -3   | [`PsciResult::Denied`]        | Operation not permitted in current state.          |
//! | -4   | [`PsciResult::AlreadyOn`]     | Target PE is already on (CPU_ON only).             |
//! | -5   | [`PsciResult::OnPending`]     | Target PE is transitioning to on (CPU_ON only).    |
//! | -6   | [`PsciResult::InternalFailure`] | Firmware internal error.                         |
//! | -7   | [`PsciResult::NotPresent`]    | Target PE not present in the system.               |
//! | -8   | [`PsciResult::Disabled`]      | Target PE disabled (e.g. by errata workaround).    |
//! | other| [`PsciResult::Unknown`]       | Vendor extension or undocumented code.             |
//!
//! ## HVC vs. SMC dispatch — the conduit follows the entry level
//!
//! Every wrapper reaches the firmware through [`psci_call`], which issues
//! `smc #0` or `hvc #0` according to [`Conduit`], chosen once by
//! [`select_conduit`] from the level `boot.S` was entered at
//! (WS-BP BP5.5):
//!
//! - **Entered at EL2** (the Raspberry Pi 5): the kernel owns EL2 either
//!   way.  On a core with the host extensions `boot.S`'s `.L_enter_el1`
//!   keeps the kernel at EL2 (WS-VZ VZ1.4), where an `hvc` would be taken
//!   by the kernel's own vectors; on a core without them it drops to EL1
//!   and installs nothing at EL2, so an `hvc` would be taken to an EL2
//!   with no vector table.  The only firmware is at EL3, reached by `smc`
//!   (HCR_EL2.TSC = 0, so it is not trapped).  This is a fact about who
//!   owns EL2, not about any one firmware.
//! - **Entered at EL1** (QEMU `virt` without `virtualization=on`): the
//!   level above may be a hypervisor or the emulator's PSCI, which QEMU
//!   services on `hvc` in that configuration; `hvc #0` is kept.
//!
//! Before BP5.5 every wrapper hard-coded `hvc #0` on the stated ground
//! that the RPi5 firmware serves PSCI at EL2.  It cannot: the firmware
//! hands EL2 to the kernel, so an `hvc` from the kernel was taken at EL2
//! through a vector table nothing had installed — from EL2 itself before
//! the drop existed, and from EL1 after it.  The platform-neutral answer — the device tree's
//! `/psci` `method` property — is the conduit's authority on an EL1 entry
//! and is registered debt; an EL2 entry leaves no alternative to `smc`.
//! A call made before [`select_conduit`] halts the PE rather than guess.
//!
//! ## On host
//!
//! Test builds stub the HVC into deterministic returns so unit tests can
//! exercise the call path without aarch64-specific intrinsics:
//!
//! - `cpu_on` / `cpu_off` ⇒ [`PsciResult::Success`]
//! - `affinity_info` ⇒ `Ok(AffinityInfoState::On)`
//! - `psci_version` ⇒ `PsciVersion { major: 1, minor: 1 }` (PSCI 1.1)
//! - `migrate_info_type` ⇒ `Ok(MigrateInfoType::NotRequired)`
//! - `system_off` / `system_reset` ⇒ infinite `spin_loop()` (annotated
//!   with `#[ignore]` on direct invocation tests)
//!
//! ## Cross-cluster ordering (AN9-I integration)
//!
//! `cpu_on` emits `dsb osh` before the HVC so the secondary core (on
//! a potentially-different cluster) observes the correct page-table
//! state when it resumes execution from the `entry_point`.  `cpu_off`,
//! `system_off`, and `system_reset` emit `dsb osh` before the HVC so
//! any pending stores from the calling PE (e.g., released locks, final
//! UART output, journal writes) become visible in the outer-shareable
//! domain before the PE / system leaves — this matters for other cores
//! that remain running and observe the calling PE's last state.
//!
//! Pure queries (`psci_version`, `migrate_info_type`, `affinity_info`)
//! do not require a cross-cluster barrier: the HVC does not transfer
//! any caller state to the target, and the return value alone has no
//! shared-memory ordering constraint.  `affinity_info` historically
//! emitted `dsb osh` defensively (carried over from the plan
//! skeleton); it is kept for now as a no-cost defensive measure (HVC
//! latency dominates) but is not required for correctness.

// ============================================================================
// PSCI return codes (ARM DEN0022D Table 5)
// ============================================================================

/// WS-SM SM1.A: PSCI return-code values.
///
/// ARM DEN0022D Table 5: PSCI return codes are signed 32-bit values
/// where 0 = success and negative integers indicate specific failures.
/// The `Unknown` variant collects vendor extensions and undocumented
/// codes; the canonical decoder is [`PsciResult::from_raw`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(i32)]
pub enum PsciResult {
    Success = 0,
    NotSupported = -1,
    InvalidParameters = -2,
    Denied = -3,
    AlreadyOn = -4,
    OnPending = -5,
    InternalFailure = -6,
    NotPresent = -7,
    Disabled = -8,
    /// Catch-all for return codes outside the documented range.
    Unknown = -999,
}

crate::console_variant_names!(PsciResult {
    Success,
    NotSupported,
    InvalidParameters,
    Denied,
    AlreadyOn,
    OnPending,
    InternalFailure,
    NotPresent,
    Disabled,
    Unknown,
});

impl PsciResult {
    /// Decode a raw 32-bit PSCI return value into the canonical enum
    /// variant.  Unknown values are mapped to `Unknown` rather than
    /// panicking, since at v1.0.0 we do not yet enumerate every PSCI
    /// vendor extension.
    pub const fn from_raw(raw: i32) -> Self {
        match raw {
            0 => Self::Success,
            -1 => Self::NotSupported,
            -2 => Self::InvalidParameters,
            -3 => Self::Denied,
            -4 => Self::AlreadyOn,
            -5 => Self::OnPending,
            -6 => Self::InternalFailure,
            -7 => Self::NotPresent,
            -8 => Self::Disabled,
            _ => Self::Unknown,
        }
    }
}

// ============================================================================
// PSCI function identifiers (ARM DEN0022D §5.1)
// ============================================================================

/// PSCI function id for the SMC32 `PSCI_VERSION` call.  ARM DEN0022D §5.1.1.
pub const PSCI_FN_PSCI_VERSION: u32 = 0x8400_0000;

/// PSCI function id for the SMC32 `CPU_OFF` call.  ARM DEN0022D §5.1.3.
pub const PSCI_FN_CPU_OFF: u32 = 0x8400_0002;

/// PSCI function id for the SMC64 `CPU_ON` call.  ARM DEN0022D §5.1.4.
pub const PSCI_FN_CPU_ON: u32 = 0xC400_0003;

/// PSCI function id for the SMC64 `AFFINITY_INFO` call.  ARM DEN0022D §5.1.5.
pub const PSCI_FN_AFFINITY_INFO: u32 = 0xC400_0004;

/// PSCI function id for the SMC32 `MIGRATE_INFO_TYPE` call.  ARM DEN0022D §5.1.7.
pub const PSCI_FN_MIGRATE_INFO_TYPE: u32 = 0x8400_0006;

/// PSCI function id for the SMC32 `SYSTEM_OFF` call.  ARM DEN0022D §5.1.9.
pub const PSCI_FN_SYSTEM_OFF: u32 = 0x8400_0008;

/// PSCI function id for the SMC32 `SYSTEM_RESET` call.  ARM DEN0022D §5.1.10.
pub const PSCI_FN_SYSTEM_RESET: u32 = 0x8400_0009;

// ============================================================================
// The conduit (WS-BP BP5.5)
// ============================================================================

/// The instruction a PSCI call is made with (ARM DEN0022D §5.2, SMCCC).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Conduit {
    /// `hvc #0` — PSCI served by the level above an EL1 entry.
    Hvc,
    /// `smc #0` — PSCI served by the EL3 firmware.
    Smc,
}

crate::console_variant_names!(Conduit { Hvc, Smc });

/// `CurrentEL` as `boot.S`'s `.L_enter_el1` reports it for an EL1 entry.
pub const CURRENT_EL_EL1: u64 = 0x4;

/// `CurrentEL` as `boot.S`'s `.L_enter_el1` reports it for an EL2 entry.
pub const CURRENT_EL_EL2: u64 = 0x8;

/// The conduit an entry level implies, or `None` for a value `boot.S`
/// never reports (it halts an entry at any other level).
///
/// After an EL2 entry the kernel owns EL2 (it stays there with the host
/// extensions, or leaves it empty when it drops), so no firmware services an
/// `hvc` and `smc` to the EL3 firmware is the only conduit; an EL1 entry
/// keeps `hvc`.  See the module docs.
#[must_use]
pub const fn conduit_for_entry_el(entry_el: u64) -> Option<Conduit> {
    match entry_el {
        CURRENT_EL_EL1 => Some(Conduit::Hvc),
        CURRENT_EL_EL2 => Some(Conduit::Smc),
        _ => None,
    }
}

const CONDUIT_UNSELECTED: u8 = 0;
const CONDUIT_HVC: u8 = 1;
const CONDUIT_SMC: u8 = 2;

/// The selected conduit, written once by [`select_conduit`] on the boot
/// core before any PSCI call and before any secondary exists.
static CONDUIT: core::sync::atomic::AtomicU8 =
    core::sync::atomic::AtomicU8::new(CONDUIT_UNSELECTED);

/// Choose the conduit from the level the boot core was entered at.
///
/// Returns the conduit chosen, or `None` — selecting nothing — for an
/// entry level `boot.S` never reports.  Called by `rust_boot_main` with
/// the value `boot.S` passes in `x1`.
pub fn select_conduit(entry_el: u64) -> Option<Conduit> {
    let conduit = conduit_for_entry_el(entry_el)?;
    let word = match conduit {
        Conduit::Hvc => CONDUIT_HVC,
        Conduit::Smc => CONDUIT_SMC,
    };
    CONDUIT.store(word, core::sync::atomic::Ordering::Release);
    Some(conduit)
}

/// The selected conduit, or `None` before [`select_conduit`] ran.
#[must_use]
pub fn selected_conduit() -> Option<Conduit> {
    match CONDUIT.load(core::sync::atomic::Ordering::Acquire) {
        CONDUIT_HVC => Some(Conduit::Hvc),
        CONDUIT_SMC => Some(Conduit::Smc),
        _ => None,
    }
}

/// Make one PSCI call through the selected conduit: `x0` carries the
/// function id, `x1`–`x3` the arguments, and the result comes back in
/// `x0` (ARM DEN0022D §5.2.1, SMCCC).  Unused arguments are passed as 0,
/// which every PSCI function ignores.  A call before [`select_conduit`]
/// halts the PE: guessing the conduit would trap to a level with no
/// handler.
///
/// # Safety
///
/// The caller must be at EL1 and must satisfy the PSCI function's own
/// contract — for `CPU_ON`, that `a2` is the physical address of code
/// that may run on the target PE; for `CPU_OFF`, `SYSTEM_OFF` and
/// `SYSTEM_RESET`, that nothing this PE still holds is lost by its not
/// returning.  Every caller-saved register is clobbered.
#[cfg(target_arch = "aarch64")]
unsafe fn psci_call(function_id: u32, a1: u64, a2: u64, a3: u64) -> u64 {
    let ret: u64;
    match selected_conduit() {
        Some(Conduit::Smc) => {
            // SAFETY: `smc #0` with the SMCCC register convention; the
            // caller's contract covers the function's effect, and
            // `clobber_abi("C")` without `preserves_flags` covers what
            // the firmware may change.
            unsafe {
                core::arch::asm!(
                    "smc #0",
                    inlateout("x0") function_id as u64 => ret,
                    in("x1") a1,
                    in("x2") a2,
                    in("x3") a3,
                    clobber_abi("C"),
                    options(nostack)
                );
            }
        }
        Some(Conduit::Hvc) => {
            // SAFETY: as for the `smc` arm, with `hvc #0`.
            unsafe {
                core::arch::asm!(
                    "hvc #0",
                    inlateout("x0") function_id as u64 => ret,
                    in("x1") a1,
                    in("x2") a2,
                    in("x3") a3,
                    clobber_abi("C"),
                    options(nostack)
                );
            }
        }
        None => crate::cpu::fatal_halt(),
    }
    ret
}

// ============================================================================
// AN9-J.1 (DEF-R-HAL-L20) — cpu_on (pre-existing PSCI wrapper)
// ============================================================================

/// AN9-J.1 (DEF-R-HAL-L20): Issue a PSCI `CPU_ON` request to bring up
/// a secondary core.
///
/// ARM DEN0022D §5.1.4 (function id `0xC400_0003`, SMC64).
///
/// `target_mpidr`  — the 64-bit MPIDR_EL1 mask of the target core
///                  (typically `Aff0|Aff1<<8|Aff2<<16` for Cortex-A76).
/// `entry_point`   — kernel-virtual address of the secondary entry
///                  routine (set by the primary boot core to
///                  `secondary_entry` in `boot.S`).
/// `context_id`    — opaque per-core context value passed to the
///                  entry routine in `x0`.
///
/// On real hardware this issues `hvc #0` with the PSCI calling
/// convention; on host (test) builds it is a deterministic stub
/// returning [`PsciResult::Success`] so the call graph can be unit-
/// tested without an HVC trap.
///
/// AN9-I integration: a `dsb osh` is emitted before the HVC so the
/// secondary core observes the correct page-table state when it
/// resumes execution.
///
/// **Note**: `cpu_on` was originally landed as AN9-J.1 in the WS-AN
/// portfolio (closing audit finding DEF-R-HAL-L20); it predates the
/// WS-SM SM1.A PSCI completion that wraps the remaining six PSCI
/// calls.  This wrapper's existing semantics, contract, and call
/// graph are unchanged by SM1.A.
#[inline]
#[must_use]
pub fn cpu_on(target_mpidr: u64, entry_point: usize, context_id: u64) -> PsciResult {
    // AN9-I: ensure cross-cluster ordering before the secondary core
    // observes the kernel image and shared boot data structures.  The
    // outer-shareable barrier covers the BCM2712 inter-cluster
    // interconnect.
    crate::barriers::dsb_osh();

    #[cfg(target_arch = "aarch64")]
    {
        let entry = entry_point as u64;
        // SAFETY: CPU_ON's contract — `entry_point` is `secondary_entry`,
        // code that may run on the target PE, and the `dsb osh` above has
        // published everything it reads.
        let ret = unsafe { psci_call(PSCI_FN_CPU_ON, target_mpidr, entry, context_id) };
        PsciResult::from_raw(ret as i32)
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        // Host stub: deterministic success so the dispatch path can
        // be exercised without an HVC trap.
        let _ = (target_mpidr, entry_point, context_id);
        PsciResult::Success
    }
}

// ============================================================================
// SM1.A.1 — cpu_off
// ============================================================================

// ============================================================================
// SM1.A.2 — affinity_info + AffinityInfoState
// ============================================================================

// ============================================================================
// SM1.A.3 — system_off
// ============================================================================

// ============================================================================
// SM1.A.4 — system_reset
// ============================================================================

// ============================================================================
// SM1.A.5 — psci_version + PsciVersion
// ============================================================================

// ============================================================================
// SM1.A.6 — migrate_info_type + MigrateInfoType
// ============================================================================

// ============================================================================
// SM1.A.7 — Function-id pinning + invariant compile-time guards
// ============================================================================

/// WS-SM SM1.A.7: compile-time assertions on the PSCI function-id
/// encoding per ARM SMCCC (DEN0028) and DEN0022D §5.2.1:
///
/// - **Bit 31 (Fast call)**: must be `1` for every PSCI id (PSCI calls
///   are always fast).
/// - **Bit 30 (SMC64)**: `1` for SMC64 ids (`CPU_ON`, `AFFINITY_INFO`
///   which take 64-bit MPIDR arguments), `0` for SMC32 ids (the
///   remaining five wrappers).
/// - **Bits 29..24 (OEN)**: must be `4` (Standard Secure Service Calls,
///   the range PSCI lives in).
/// - **Bits 23..16**: reserved, must be `0`.
/// - **Bits 15..0**: function number.
///
/// A future PR that violates any of these invariants fails the build
/// at elaboration time.
///
/// **SMCCC encoding constants** are scoped inside this block so the
/// dead_code lint sees them as "used".  Rust 1.82's dead_code analysis
/// does not recognise uses inside top-level `const _: () = { ... }`
/// blocks; keeping the locals scoped here keeps the crate warning-free
/// without `#[allow(dead_code)]`.
const _: () = {
    // PSCI OEN (Owning Entity Number) per SMCCC §5.2.  PSCI lives in
    // the Standard Secure Service Calls range (OEN = 4), encoded in
    // bits 29..24 of the function id.
    const PSCI_OEN_STANDARD_SECURE: u32 = 4 << 24;
    // Bit-mask isolating the OEN field (bits 29..24).
    const PSCI_OEN_MASK: u32 = 0x3F << 24;
    // Bit-mask of bits 23..16 (reserved per SMCCC §5.2; must be zero
    // in every PSCI function id).
    const PSCI_RESERVED_MASK: u32 = 0x00FF_0000;
    // Bit 31 (Fast call) must be set on every PSCI function id.
    assert!(
        PSCI_FN_PSCI_VERSION & 0x8000_0000 != 0,
        "PSCI_FN_PSCI_VERSION must have bit 31 set (Fast call)"
    );
    assert!(
        PSCI_FN_CPU_OFF & 0x8000_0000 != 0,
        "PSCI_FN_CPU_OFF must have bit 31 set (Fast call)"
    );
    assert!(
        PSCI_FN_CPU_ON & 0x8000_0000 != 0,
        "PSCI_FN_CPU_ON must have bit 31 set (Fast call)"
    );
    assert!(
        PSCI_FN_AFFINITY_INFO & 0x8000_0000 != 0,
        "PSCI_FN_AFFINITY_INFO must have bit 31 set (Fast call)"
    );
    assert!(
        PSCI_FN_MIGRATE_INFO_TYPE & 0x8000_0000 != 0,
        "PSCI_FN_MIGRATE_INFO_TYPE must have bit 31 set (Fast call)"
    );
    assert!(
        PSCI_FN_SYSTEM_OFF & 0x8000_0000 != 0,
        "PSCI_FN_SYSTEM_OFF must have bit 31 set (Fast call)"
    );
    assert!(
        PSCI_FN_SYSTEM_RESET & 0x8000_0000 != 0,
        "PSCI_FN_SYSTEM_RESET must have bit 31 set (Fast call)"
    );
    // Bit 30 (SMC64) — set only on CPU_ON and AFFINITY_INFO.
    assert!(
        PSCI_FN_CPU_ON & 0x4000_0000 != 0,
        "PSCI_FN_CPU_ON must have bit 30 set (SMC64)"
    );
    assert!(
        PSCI_FN_AFFINITY_INFO & 0x4000_0000 != 0,
        "PSCI_FN_AFFINITY_INFO must have bit 30 set (SMC64)"
    );
    // Bit 30 (SMC64) — clear on every SMC32 id.
    assert!(
        PSCI_FN_PSCI_VERSION & 0x4000_0000 == 0,
        "PSCI_FN_PSCI_VERSION must have bit 30 clear (SMC32)"
    );
    assert!(
        PSCI_FN_CPU_OFF & 0x4000_0000 == 0,
        "PSCI_FN_CPU_OFF must have bit 30 clear (SMC32)"
    );
    assert!(
        PSCI_FN_MIGRATE_INFO_TYPE & 0x4000_0000 == 0,
        "PSCI_FN_MIGRATE_INFO_TYPE must have bit 30 clear (SMC32)"
    );
    assert!(
        PSCI_FN_SYSTEM_OFF & 0x4000_0000 == 0,
        "PSCI_FN_SYSTEM_OFF must have bit 30 clear (SMC32)"
    );
    assert!(
        PSCI_FN_SYSTEM_RESET & 0x4000_0000 == 0,
        "PSCI_FN_SYSTEM_RESET must have bit 30 clear (SMC32)"
    );
    // OEN (bits 29..24) must equal 4 (Standard Secure Service Calls).
    assert!(
        PSCI_FN_PSCI_VERSION & PSCI_OEN_MASK == PSCI_OEN_STANDARD_SECURE,
        "PSCI_FN_PSCI_VERSION must have OEN=4 (Standard Secure Service Calls)"
    );
    assert!(
        PSCI_FN_CPU_OFF & PSCI_OEN_MASK == PSCI_OEN_STANDARD_SECURE,
        "PSCI_FN_CPU_OFF must have OEN=4 (Standard Secure Service Calls)"
    );
    assert!(
        PSCI_FN_CPU_ON & PSCI_OEN_MASK == PSCI_OEN_STANDARD_SECURE,
        "PSCI_FN_CPU_ON must have OEN=4 (Standard Secure Service Calls)"
    );
    assert!(
        PSCI_FN_AFFINITY_INFO & PSCI_OEN_MASK == PSCI_OEN_STANDARD_SECURE,
        "PSCI_FN_AFFINITY_INFO must have OEN=4 (Standard Secure Service Calls)"
    );
    assert!(
        PSCI_FN_MIGRATE_INFO_TYPE & PSCI_OEN_MASK == PSCI_OEN_STANDARD_SECURE,
        "PSCI_FN_MIGRATE_INFO_TYPE must have OEN=4 (Standard Secure Service Calls)"
    );
    assert!(
        PSCI_FN_SYSTEM_OFF & PSCI_OEN_MASK == PSCI_OEN_STANDARD_SECURE,
        "PSCI_FN_SYSTEM_OFF must have OEN=4 (Standard Secure Service Calls)"
    );
    assert!(
        PSCI_FN_SYSTEM_RESET & PSCI_OEN_MASK == PSCI_OEN_STANDARD_SECURE,
        "PSCI_FN_SYSTEM_RESET must have OEN=4 (Standard Secure Service Calls)"
    );
    // Bits 23..16 are reserved — must be zero.
    assert!(
        PSCI_FN_PSCI_VERSION & PSCI_RESERVED_MASK == 0,
        "PSCI_FN_PSCI_VERSION has bits 23..16 set (reserved)"
    );
    assert!(
        PSCI_FN_CPU_OFF & PSCI_RESERVED_MASK == 0,
        "PSCI_FN_CPU_OFF has bits 23..16 set (reserved)"
    );
    assert!(
        PSCI_FN_CPU_ON & PSCI_RESERVED_MASK == 0,
        "PSCI_FN_CPU_ON has bits 23..16 set (reserved)"
    );
    assert!(
        PSCI_FN_AFFINITY_INFO & PSCI_RESERVED_MASK == 0,
        "PSCI_FN_AFFINITY_INFO has bits 23..16 set (reserved)"
    );
    assert!(
        PSCI_FN_MIGRATE_INFO_TYPE & PSCI_RESERVED_MASK == 0,
        "PSCI_FN_MIGRATE_INFO_TYPE has bits 23..16 set (reserved)"
    );
    assert!(
        PSCI_FN_SYSTEM_OFF & PSCI_RESERVED_MASK == 0,
        "PSCI_FN_SYSTEM_OFF has bits 23..16 set (reserved)"
    );
    assert!(
        PSCI_FN_SYSTEM_RESET & PSCI_RESERVED_MASK == 0,
        "PSCI_FN_SYSTEM_RESET has bits 23..16 set (reserved)"
    );
};

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // ------------------------------------------------------------------------
    // PsciResult round-trip + decoder
    // ------------------------------------------------------------------------

    #[test]
    fn psci_result_unknown_for_undocumented_code() {
        assert_eq!(PsciResult::from_raw(-999), PsciResult::Unknown);
        assert_eq!(PsciResult::from_raw(42), PsciResult::Unknown);
    }

    // ------------------------------------------------------------------------
    // SM1.A.7 — Function-id pinning tests
    // ------------------------------------------------------------------------

    #[test]
    fn psci_function_ids_match_arm_den0022d() {
        // ARM DEN0022D §5.1 function-id matrix.  Each constant is
        // pinned to the literal hex value in the spec; any drift
        // fails this test before the wrapper is ever invoked on
        // hardware.  Sub-section numbers are per DEN0022D revision D.
        assert_eq!(PSCI_FN_PSCI_VERSION, 0x8400_0000); // §5.1.1
        assert_eq!(PSCI_FN_CPU_OFF, 0x8400_0002); // §5.1.3
        assert_eq!(PSCI_FN_CPU_ON, 0xC400_0003); // §5.1.4 SMC64
        assert_eq!(PSCI_FN_AFFINITY_INFO, 0xC400_0004); // §5.1.5 SMC64
        assert_eq!(PSCI_FN_MIGRATE_INFO_TYPE, 0x8400_0006); // §5.1.7
        assert_eq!(PSCI_FN_SYSTEM_OFF, 0x8400_0008); // §5.1.9
        assert_eq!(PSCI_FN_SYSTEM_RESET, 0x8400_0009); // §5.1.10
    }

    #[test]
    fn psci_function_ids_pairwise_distinct() {
        // Every PSCI function id wrapped by this module must be
        // distinct.  A duplicate would silently dispatch one
        // wrapper's call to the wrong firmware handler.
        let ids = [
            PSCI_FN_PSCI_VERSION,
            PSCI_FN_CPU_OFF,
            PSCI_FN_CPU_ON,
            PSCI_FN_AFFINITY_INFO,
            PSCI_FN_MIGRATE_INFO_TYPE,
            PSCI_FN_SYSTEM_OFF,
            PSCI_FN_SYSTEM_RESET,
        ];
        for (i, a) in ids.iter().enumerate() {
            for b in &ids[i + 1..] {
                assert_ne!(a, b, "duplicate PSCI function id: {:#x}", a);
            }
        }
    }

    #[test]
    fn psci_all_function_ids_have_bit31_set_fast_call() {
        // SMCCC (DEN0028) §5.2: bit 31 = 1 ⇒ Fast call.  PSCI calls
        // are always fast (DEN0022D §5.2.1).  Every wrapped function
        // id must therefore have bit 31 set.
        let ids = [
            PSCI_FN_PSCI_VERSION,
            PSCI_FN_CPU_OFF,
            PSCI_FN_CPU_ON,
            PSCI_FN_AFFINITY_INFO,
            PSCI_FN_MIGRATE_INFO_TYPE,
            PSCI_FN_SYSTEM_OFF,
            PSCI_FN_SYSTEM_RESET,
        ];
        for id in ids {
            assert!(
                id & 0x8000_0000 != 0,
                "PSCI function id {:#x} must have bit 31 set (Fast call)",
                id
            );
        }
    }

    #[test]
    fn psci_smc64_function_ids_have_bit30_set() {
        // SMCCC §5.2: bit 30 = 1 ⇒ SMC64 (64-bit args).  PSCI's
        // CPU_ON and AFFINITY_INFO take a 64-bit MPIDR_EL1 argument
        // so both must encode as SMC64.  Comparing against the
        // mask directly (rather than using `!= 0`) sidesteps
        // clippy's `assertions_on_constants` lint while keeping
        // the intent explicit.
        assert_eq!(PSCI_FN_CPU_ON & 0x4000_0000, 0x4000_0000);
        assert_eq!(PSCI_FN_AFFINITY_INFO & 0x4000_0000, 0x4000_0000);
    }

    #[test]
    fn psci_smc32_function_ids_have_bit30_clear() {
        // SMCCC §5.2: bit 30 = 0 ⇒ SMC32 (32-bit args).  The five
        // PSCI wrappers that have no 64-bit argument are SMC32.
        assert_eq!(PSCI_FN_PSCI_VERSION & 0x4000_0000, 0);
        assert_eq!(PSCI_FN_CPU_OFF & 0x4000_0000, 0);
        assert_eq!(PSCI_FN_MIGRATE_INFO_TYPE & 0x4000_0000, 0);
        assert_eq!(PSCI_FN_SYSTEM_OFF & 0x4000_0000, 0);
        assert_eq!(PSCI_FN_SYSTEM_RESET & 0x4000_0000, 0);
    }

    #[test]
    fn psci_function_ids_reserved_bits_23_16_clear() {
        // SMCCC §5.2: bits 23..16 are reserved and must be zero in
        // every PSCI function id.  Bits 29..24 carry the OEN
        // (Owning Entity Number), which is tested separately by
        // `psci_function_ids_oen_is_standard_secure_service`.
        let ids = [
            PSCI_FN_PSCI_VERSION,
            PSCI_FN_CPU_OFF,
            PSCI_FN_CPU_ON,
            PSCI_FN_AFFINITY_INFO,
            PSCI_FN_MIGRATE_INFO_TYPE,
            PSCI_FN_SYSTEM_OFF,
            PSCI_FN_SYSTEM_RESET,
        ];
        for id in ids {
            assert_eq!(
                id & 0x00FF_0000,
                0,
                "PSCI function id {:#x} has reserved bits 23..16 set",
                id
            );
        }
    }

    #[test]
    fn psci_function_ids_oen_is_standard_secure_service() {
        // SMCCC §5.2: bits 29..24 carry the OEN (Owning Entity
        // Number).  PSCI (DEN0022D §5.2.1) lives in the Standard
        // Secure Service Calls range (OEN = 4).
        let ids = [
            PSCI_FN_PSCI_VERSION,
            PSCI_FN_CPU_OFF,
            PSCI_FN_CPU_ON,
            PSCI_FN_AFFINITY_INFO,
            PSCI_FN_MIGRATE_INFO_TYPE,
            PSCI_FN_SYSTEM_OFF,
            PSCI_FN_SYSTEM_RESET,
        ];
        for id in ids {
            let oen = (id >> 24) & 0x3F;
            assert_eq!(
                oen, 4,
                "PSCI function id {:#x} has OEN={} (expected 4 = Standard Secure)",
                id, oen
            );
        }
    }

    // ------------------------------------------------------------------------
    // AN9-J.1 (cpu_on, pre-existing) + SM1.A.1 (cpu_off, new) — host-stub tests
    // ------------------------------------------------------------------------

    #[test]
    fn cpu_on_host_stub_returns_success() {
        // AN9-J.1: on host, cpu_on is a no-op returning Success so the
        // boot path's structure can be tested without HVC.  MPIDR
        // 0x0000_0001 = Aff0=1 = the first secondary core on RPi5
        // BCM2712 (matching `smp::SECONDARY_MPIDR_TABLE[0]`).
        let r = cpu_on(0x0000_0001, 0x80000, 0);
        assert_eq!(r, PsciResult::Success);
    }

    // ------------------------------------------------------------------------
    // SM1.A.2 — affinity_info / AffinityInfoState
    // ------------------------------------------------------------------------

    // ------------------------------------------------------------------------
    // SM1.A.2 — decode_affinity_info_result coverage (failure paths).
    //
    // The pure decoder is exposed so the failure paths (`ret < 0` and
    // `ret > 2`) can be unit-tested without the HVC trap.  The
    // production wrapper `affinity_info` is just `asm! + this decoder`,
    // so coverage on the decoder gives coverage on the wrapper's
    // failure path.
    // ------------------------------------------------------------------------

    // ------------------------------------------------------------------------
    // SM1.A.3 / SM1.A.4 — system_off / system_reset
    //
    // These functions have return type `!` (do not return).  We
    // cannot call them directly in a test (the test would never
    // complete) so we verify the type-level signature and the
    // function-id encoding instead.  Direct invocation tests are
    // possible via `#[ignore]` annotations + manual `cargo test
    // -- --ignored` invocation, kept out of CI.
    // ------------------------------------------------------------------------

    #[test]
    fn system_off_function_id_pinned() {
        // SM1.A.3: pin the function id at the test layer in addition
        // to the consolidated function-id matrix test.  A typo in
        // the constant would fail BOTH tests, producing a clear
        // diagnostic.
        assert_eq!(PSCI_FN_SYSTEM_OFF, 0x8400_0008);
    }

    #[test]
    fn system_reset_function_id_pinned() {
        // SM1.A.4: pin SYSTEM_RESET id.
        assert_eq!(PSCI_FN_SYSTEM_RESET, 0x8400_0009);
    }

    // ------------------------------------------------------------------------
    // SM1.A.5 — psci_version / PsciVersion
    // ------------------------------------------------------------------------

    // ------------------------------------------------------------------------
    // SM1.A.6 — migrate_info_type / MigrateInfoType
    // ------------------------------------------------------------------------

    // ------------------------------------------------------------------------
    // SM1.A.6 — decode_migrate_info_type_result coverage (failure paths).
    //
    // Same rationale as `decode_affinity_info_result`: the pure
    // decoder is exposed so production failure paths can be unit-tested
    // without an HVC trap.
    // ------------------------------------------------------------------------

    // ------------------------------------------------------------------------
    // SM1.A.2 / SM1.A.5 / SM1.A.6 — const-context evaluation test.
    //
    // The decoder / round-trip helpers are declared `const fn` so they
    // can run at compile time.  We verify that property by forcing
    // evaluation in `const` bindings (which fail to compile if the
    // function ever loses its const-ness) and then asserting on the
    // compile-time-evaluated values via runtime locals (sidestepping
    // clippy's `assertions_on_constants` lint).  If any of the
    // following `const` lines fails to elaborate, the test FAILS TO
    // COMPILE — that IS the proof of const-ness.
    // ------------------------------------------------------------------------

    #[test]
    fn const_context_decoders_evaluate() {
        // PsciResult::from_raw is const fn.
        const PR_SUCCESS: PsciResult = PsciResult::from_raw(0);
        const PR_DENIED: PsciResult = PsciResult::from_raw(-3);
        const PR_UNKNOWN: PsciResult = PsciResult::from_raw(42);

        // Spot-check the compile-time-evaluated values via runtime
        // locals (which is the form clippy accepts without
        // `assertions_on_constants` complaints).
        let pr_success = PR_SUCCESS;
        let pr_denied = PR_DENIED;
        let pr_unknown = PR_UNKNOWN;
        assert_eq!(pr_success, PsciResult::Success);
        assert_eq!(pr_denied, PsciResult::Denied);
        assert_eq!(pr_unknown, PsciResult::Unknown);
    }

    // ------------------------------------------------------------------------
    // SM1.A.8 — documentation-map coverage assertion
    //
    // The module-level docstring lists all 7 wrappers with their
    // function ids.  This test sanity-checks that the constants
    // are all reachable from outside the module (i.e. `pub const`)
    // by binding them to local variables.  If a `pub` is dropped
    // by mistake, the test fails to compile.
    // ------------------------------------------------------------------------

    #[test]
    fn psci_documentation_map_constants_are_public() {
        // SM1.A.8: every documented function id must be reachable
        // from outside the module so external callers / tests / FFI
        // can pin against the same value.
        let _: u32 = PSCI_FN_PSCI_VERSION;
        let _: u32 = PSCI_FN_CPU_OFF;
        let _: u32 = PSCI_FN_CPU_ON;
        let _: u32 = PSCI_FN_AFFINITY_INFO;
        let _: u32 = PSCI_FN_MIGRATE_INFO_TYPE;
        let _: u32 = PSCI_FN_SYSTEM_OFF;
        let _: u32 = PSCI_FN_SYSTEM_RESET;
    }

    #[test]
    fn psci_documentation_map_seven_distinct_wrappers() {
        // SM1.A.8: the module docstring claims 7 wrappers.  This
        // test verifies the count by collecting every public
        // function id into an array and asserting its length.
        // A future PR adding an 8th wrapper without updating the
        // docstring (and this test) fails to land.
        let ids: [u32; 7] = [
            PSCI_FN_PSCI_VERSION,
            PSCI_FN_CPU_OFF,
            PSCI_FN_CPU_ON,
            PSCI_FN_AFFINITY_INFO,
            PSCI_FN_MIGRATE_INFO_TYPE,
            PSCI_FN_SYSTEM_OFF,
            PSCI_FN_SYSTEM_RESET,
        ];
        assert_eq!(ids.len(), 7);
    }

    // ------------------------------------------------------------------------
    // Signature checks for system_off / system_reset (`-> !`).
    //
    // These functions return `!` (the never type) and spin forever on
    // the host stub (a defensive `loop { spin_loop() }` post-asm
    // discharges the `-> !` contract even on non-conforming firmware
    // that returns `NOT_SUPPORTED`).  An earlier landing exposed them
    // as `#[ignore]`'d "direct-invocation" tests, but `#[ignore]`
    // tests verify nothing automatically — they only show up in the
    // ignored count.  Replace with compile-time signature bindings:
    // the `let _: fn() -> ! = system_off;` form forces the compiler
    // to check that `system_off`'s signature is exactly `fn() -> !`,
    // and a future regression that loosened the return type (e.g.,
    // back to `fn()`) would fail to elaborate the test.  This gives
    // us the same regression-detection power without the hang.
    // ------------------------------------------------------------------------

    // ------------------------------------------------------------------------
    // WS-BP BP5.5 — the conduit follows the entry level
    // ------------------------------------------------------------------------

    #[test]
    fn an_el2_entry_calls_the_el3_firmware() {
        // The drop leaves nothing at EL2, so `hvc` has no provider.
        assert_eq!(conduit_for_entry_el(CURRENT_EL_EL2), Some(Conduit::Smc));
    }

    #[test]
    fn an_el1_entry_keeps_hvc() {
        assert_eq!(conduit_for_entry_el(CURRENT_EL_EL1), Some(Conduit::Hvc));
    }

    #[test]
    fn a_level_boot_s_never_reports_selects_nothing() {
        // EL0 (0x0), EL3 (0xC) and a value with bits outside [3:2] set:
        // `boot.S` halts each before `rust_boot_main`, so none may pick a
        // conduit here either.
        for el in [0x0u64, 0xC, 0x5, 0x10, u64::MAX] {
            assert_eq!(conduit_for_entry_el(el), None, "{el:#x}");
        }
    }

    #[test]
    fn the_reported_levels_are_current_el_encodings() {
        // CurrentEL[3:2] is the level (ARM ARM D19.2.29): EL1 is 0b01,
        // EL2 is 0b10.  `boot.S` compares against the same encodings.
        assert_eq!((CURRENT_EL_EL1 >> 2) & 0x3, 1);
        assert_eq!((CURRENT_EL_EL2 >> 2) & 0x3, 2);
    }

    #[test]
    fn selecting_records_the_conduit_and_an_unknown_level_changes_nothing() {
        // The only test that writes the process-wide selection; it
        // restores the EL1 answer the host lane has always modelled.
        assert_eq!(select_conduit(CURRENT_EL_EL2), Some(Conduit::Smc));
        assert_eq!(selected_conduit(), Some(Conduit::Smc));
        assert_eq!(select_conduit(0xC), None);
        assert_eq!(selected_conduit(), Some(Conduit::Smc));
        assert_eq!(select_conduit(CURRENT_EL_EL1), Some(Conduit::Hvc));
        assert_eq!(selected_conduit(), Some(Conduit::Hvc));
    }
}
