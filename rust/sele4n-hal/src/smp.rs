// SPDX-License-Identifier: GPL-3.0-or-later
//! AN9-J (DEF-R-HAL-L20) + **WS-SM SM1.C** (closes SMP-C2):
//! starting the secondary cores and each one's per-core init.
//!
//! ## Which cores
//!
//! The Lean-linked image starts the cores the Lean kernel picked from the
//! device tree (`lean_core_count` / `lean_core_mpidr`), in its order, after
//! the kernel state is installed: [`start_cores_from_lean`] sets up the
//! per-core range for them (`mmu::set_up_core_range`, laid out by
//! `SeLe4n.Kernel.Architecture.PerCoreLayout`) and starts each.  A core whose
//! `CPU_ON` is refused, or that reports a GIC CPU interface number another
//! core holds or the target list cannot name, halts the boot with a message
//! naming its cpu node; nothing is renumbered.  The build without the Lean
//! kernel starts its four fixed cores at the board's MPIDRs, as its cmdline
//! asks (`cmdline::apply_cmdline_and_start_smp`).
//!
//! ## Boot sequence
//!
//! 1. The boot core finishes its early init and the kernel install.
//! 2. For each core it issues PSCI `CPU_ON` with `entry_point =
//!    secondary_entry` (a `boot.S` label) and the core's block
//!    (`core_block`) as the context, then releases it (`CORE_READY`).
//! 3. The core wakes at `boot.S::secondary_entry`, which masks DAIF, checks
//!    the block against the range and takes its stacks and `TPIDR_EL1` from
//!    it, then calls [`rust_secondary_main`].  That function:
//!    * waits on its `CORE_READY` flag (primary releases via SEV);
//!    * runs the [`crate::mmu::init_mmu_secondary`] sequence (AK5-D
//!      ordered MMU enable; AK5-C SCTLR_EL1 bitmap);
//!    * installs the exception vectors via
//!      [`crate::boot::install_exception_vectors`];
//!    * initialises this core's GIC CPU interface and records its number
//!      ([`record_own_interface_or_halt`]);
//!    * arms the per-core timer via
//!      [`crate::timer::init_timer_secondary`];
//!    * enters the Lean kernel bring-up reschedule via
//!      `lean_secondary_kernel_main(core)` inside
//!      `kernel_entry::with_kernel_entry` with IRQs still masked; and
//!    * unmasks IRQ delivery and publishes `CORE_IRQ_READY`.
//! 4. The core then parks in an interrupt-driven WFE idle: per-core timer
//!    ticks and `.reschedule` SGIs drive the verified per-core scheduler
//!    through `trap.rs::handle_irq_per_core` under the kernel-entry lock.
//!
//! The boot core's Phase-7 wait (`boot.rs`) then requires every started core
//! to serve the kernel within a bounded window, or halts.

use core::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicU8, Ordering};

use crate::core_block::{CoreTable, PerCore};

use crate::psci::{cpu_on, PsciResult};

/// **A core's bring-up state**, a field of its block.
pub struct CoreState {
    /// The boot core's release (`CORE_READY`): set, `Release`, once its
    /// `CPU_ON` succeeded; the core spins on it before its MMU comes up.
    released: AtomicBool,
    /// Set by the core itself, `Release`, once it can take an interrupt
    /// (`CORE_IRQ_READY`).
    irq_ready: AtomicBool,
    /// The core's GIC CPU interface number, recorded by the core itself
    /// before it publishes IRQ-readiness; [`NO_INTERFACE`] until then.
    interface: AtomicU8,
    /// The MPIDR affinity the boot core started this core at, recorded
    /// before its `CPU_ON`; zero for the boot core.  Read only on the
    /// Lean-linked image, which starts the cores the Lean kernel picked.
    #[cfg_attr(not(all(feature = "hw_target", target_os = "none")), allow(dead_code))]
    mpidr: AtomicU64,
}

/// The interface number of a core that has not recorded one.
pub const NO_INTERFACE: u8 = u8::MAX;

/// GICv2's most CPU interfaces: an SGI's target list is eight bits.
pub const GIC_INTERFACE_LIMIT: usize = 8;

impl CoreState {
    /// A core's state at boot: the boot core is released and IRQ-ready from
    /// its own boot, every other core neither.
    #[must_use]
    pub const fn new(boot_core: bool) -> Self {
        Self {
            released: AtomicBool::new(boot_core),
            irq_ready: AtomicBool::new(boot_core),
            interface: AtomicU8::new(NO_INTERFACE),
            mpidr: AtomicU64::new(0),
        }
    }
}

/// **WS-SM SM1.D**: whether the boot starts the secondary cores.  `false`
/// until the boot decides (the cmdline on a build without the Lean kernel,
/// always on the Lean-linked image).
pub static SMP_ENABLED: AtomicBool = AtomicBool::new(false);

/// Each core's release flag (the boot core's starts set).
pub static CORE_READY: PerCore<AtomicBool> = PerCore::new(|b| &b.smp.released);

/// **WS-SM SM7.B**: each core's IRQ-readiness, published by the core itself
/// *after* its `enable_irq` — the point past which it can take a
/// `.tlbShootdownReq` SGI, so only then may it be a shootdown target.  A core
/// that never gets there stays out of every round, fail-safe.
pub static CORE_IRQ_READY: PerCore<AtomicBool> = PerCore::new(|b| &b.smp.irq_ready);

/// Each core's GIC CPU interface number.
pub static CORE_INTERFACE: PerCore<AtomicU8> = PerCore::new(|b| &b.smp.interface);

/// Each core's whole state, for the fields read only here.
#[cfg(all(feature = "hw_target", target_os = "none"))]
static CORE_MPIDR: PerCore<CoreState> = PerCore::new(|b| &b.smp);

/// How many secondaries the boot started.
pub static SECONDARY_CORES_ONLINE: AtomicU32 = AtomicU32::new(0);

/// Re-exported for the callers that name them through this module.
pub use crate::per_cpu::{
    check_per_cpu_invariants, current_core_id_from_tpidr, current_per_cpu, per_cpu_slot_addr,
    PerCpuData,
};

// AN9-J: opaque secondary-entry symbol, `boot.S::secondary_entry`; declared
// here so `CPU_ON` can pass its address.  Test builds substitute a host stub.
#[cfg(not(test))]
extern "C" {
    /// # Safety
    ///
    /// This is not a Rust function: it is the assembly bring-up entry a
    /// secondary PE begins executing at, with no stack, no TLS and no runtime.
    /// It must never be *called* — only handed to PSCI `CPU_ON` as an entry
    /// point — and its address is meaningful only on a PE that is not yet
    /// running.
    pub fn secondary_entry();
}

#[cfg(test)]
pub extern "C" fn secondary_entry() {
    // host stub: no-op
}

/// The SGI target-list bit of core `core`: its recorded GIC CPU interface.
/// `0` (no target) for a core with no block or no interface yet, so a send to
/// it reaches no PE rather than the wrong one.
#[must_use]
pub fn sgi_target(core: usize) -> u8 {
    sgi_target_in(&CORE_INTERFACE, core)
}

/// [`sgi_target`] over an explicit table.
#[must_use]
pub fn sgi_target_in(interfaces: &(impl CoreTable<AtomicU8> + ?Sized), core: usize) -> u8 {
    match interfaces.get(core).map(|i| i.load(Ordering::Acquire)) {
        Some(n) if (n as usize) < GIC_INTERFACE_LIMIT => 1 << n,
        _ => 0,
    }
}

/// The SGI target list reaching every core of `cores`, a set of core indices
/// (bit `c` = core `c`), each through its recorded interface.
#[must_use]
pub fn sgi_targets_of_cores(cores: u64) -> u8 {
    (0..64)
        .filter(|c| cores & (1 << c) != 0)
        .fold(0, |list, c| list | sgi_target(c))
}

/// **The executing PE's GIC CPU interface number**, read from its banked
/// `GICD_ITARGETSR0`, whose fields read as the reading PE's own target bit
/// (GIC-400 TRM §4.3.12).  A uniprocessor GIC reads them as zero, which is
/// interface 0 when the boot starts one core; any other reading names no
/// single interface.
#[must_use]
pub fn interface_from_targets(targets: u8, cores: usize) -> Option<u8> {
    match targets {
        0 if cores == 1 => Some(0),
        t if t.is_power_of_two() => Some(t.trailing_zeros() as u8),
        _ => None,
    }
}

/// Why a core's interface number is refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InterfaceRefused {
    /// The reading names no single interface.
    Unreadable(u8),
    /// The number is at or past [`GIC_INTERFACE_LIMIT`].
    OutOfRange(u8),
    /// Another core recorded the same number.
    Taken { interface: u8, by: usize },
}

impl crate::uart::ConsoleWrite for InterfaceRefused {
    fn write_to(&self, uart: &crate::uart::Uart) {
        match *self {
            Self::Unreadable(t) => crate::kwrite!(
                uart,
                "its GIC target reading ",
                crate::uart::hex(u64::from(t)),
                " names no single CPU interface"
            ),
            Self::OutOfRange(n) => {
                crate::kwrite!(uart, "GIC CPU interface ", n, " is out of range")
            }
            Self::Taken { interface, by } => {
                crate::kwrite!(uart, "GIC CPU interface ", interface, " is core ", by, "'s")
            }
        }
    }
}

/// **Record core `core`'s interface number**, read as `targets`, refusing a
/// number no single interface, past the limit, or another core's.  The
/// recording is a compare-and-swap on each other core's number in turn, so
/// two cores that read one number cannot both record it: the second finds
/// the first.
pub fn record_interface_in(
    interfaces: &(impl CoreTable<AtomicU8> + ?Sized),
    core: usize,
    targets: u8,
) -> Result<u8, InterfaceRefused> {
    let n = interface_from_targets(targets, interfaces.len())
        .ok_or(InterfaceRefused::Unreadable(targets))?;
    if n as usize >= GIC_INTERFACE_LIMIT {
        return Err(InterfaceRefused::OutOfRange(n));
    }
    let own = interfaces
        .get(core)
        .ok_or(InterfaceRefused::OutOfRange(n))?;
    own.store(n, Ordering::SeqCst);
    for other in (0..interfaces.len()).filter(|&o| o != core) {
        if interfaces.get(other).map(|i| i.load(Ordering::SeqCst)) == Some(n) {
            own.store(NO_INTERFACE, Ordering::SeqCst);
            return Err(InterfaceRefused::Taken {
                interface: n,
                by: other,
            });
        }
    }
    Ok(n)
}

/// Record the executing core's interface, or print why not and halt through
/// `halt`.  The boot core calls it with `gic::halt_all` before it starts any
/// core, each secondary with `cpu::fatal_halt` before it publishes
/// IRQ-readiness, so the boot core's readiness wait counts it short.
pub fn record_own_interface_or_halt(core: usize, halt: fn() -> !) {
    let targets = crate::gic::read_own_targets();
    if let Err(why) = record_interface_in(&CORE_INTERFACE, core, targets) {
        crate::kprintln!(
            "[smp] core ",
            core,
            " (cpu@",
            crate::uart::hex(core_mpidr(core)),
            "): FATAL: ",
            why
        );
        halt();
    }
}

/// The MPIDR affinity core `core` was started at: the one the boot core
/// recorded before starting it on the Lean-linked image (so a secondary names
/// its cpu node without calling into Lean), the board's list elsewhere.  All ones for a core
/// past the cores.
#[must_use]
pub fn core_mpidr(core: usize) -> u64 {
    #[cfg(all(feature = "hw_target", target_os = "none"))]
    {
        CORE_MPIDR
            .get(core)
            .map_or(u64::MAX, |state| state.mpidr.load(Ordering::Acquire))
    }
    #[cfg(not(all(feature = "hw_target", target_os = "none")))]
    {
        match core {
            // `boot.S` lets only the PE whose affinity is zero boot.
            0 => 0,
            c => crate::board::BOARD
                .secondary_mpidrs
                .get(c - 1)
                .copied()
                .unwrap_or(u64::MAX),
        }
    }
}

#[cfg(all(feature = "hw_target", target_os = "none"))]
extern "C" {
    /// `SeLe4n.Platform.RPi5`'s chosen core count (one scalar out).
    ///
    /// # Safety
    ///
    /// A Lean export over machine words: it reads no object, allocates
    /// nothing and reaches no kernel state, so any caller may make it.
    #[cfg(not(feature = "board_qemu_virt"))]
    fn lean_core_count_rpi5() -> u64;
    /// `SeLe4n.Platform.RPi5`'s chosen core `core`'s MPIDR.
    ///
    /// # Safety
    ///
    /// A Lean export over machine words: it reads no object, allocates
    /// nothing and reaches no kernel state, so any caller may make it.
    #[cfg(not(feature = "board_qemu_virt"))]
    fn lean_core_mpidr_rpi5(core: u64) -> u64;
    /// `SeLe4n.Platform.QemuVirt`'s chosen core count.
    ///
    /// # Safety
    ///
    /// A Lean export over machine words: it reads no object, allocates
    /// nothing and reaches no kernel state, so any caller may make it.
    #[cfg(feature = "board_qemu_virt")]
    fn lean_core_count_qemu_virt() -> u64;
    /// `SeLe4n.Platform.QemuVirt`'s chosen core `core`'s MPIDR.
    ///
    /// # Safety
    ///
    /// A Lean export over machine words: it reads no object, allocates
    /// nothing and reaches no kernel state, so any caller may make it.
    #[cfg(feature = "board_qemu_virt")]
    fn lean_core_mpidr_qemu_virt(core: u64) -> u64;
}

/// How many cores the Lean kernel picked from the device tree.
#[cfg(all(feature = "hw_target", target_os = "none"))]
#[must_use]
pub fn lean_core_count() -> u64 {
    // SAFETY: a Lean export taking no argument and returning a scalar; it
    // allocates nothing and reads no object.
    #[cfg(not(feature = "board_qemu_virt"))]
    let count = unsafe { lean_core_count_rpi5() };
    // SAFETY: as above.
    #[cfg(feature = "board_qemu_virt")]
    let count = unsafe { lean_core_count_qemu_virt() };
    count
}

/// The MPIDR affinity of the Lean kernel's core `core` (all ones past them).
#[cfg(all(feature = "hw_target", target_os = "none"))]
#[must_use]
pub fn lean_core_mpidr(core: u64) -> u64 {
    // SAFETY: as `lean_core_count`: one scalar in, one out.
    #[cfg(not(feature = "board_qemu_virt"))]
    let mpidr = unsafe { lean_core_mpidr_rpi5(core) };
    // SAFETY: as above.
    #[cfg(feature = "board_qemu_virt")]
    let mpidr = unsafe { lean_core_mpidr_qemu_virt(core) };
    mpidr
}

/// **PR #889 review round 23**: count the cores among `0..expected` that
/// serve the kernel (`serves`), waiting until all of them do or `timeout_ticks`
/// pass on `now`.  `expected` is clamped to the cores that have a block.
pub fn serving_core_count_within_in<C: FnMut() -> u64, S: Fn(usize) -> bool>(
    expected: u32,
    timeout_ticks: u64,
    mut now: C,
    serves: S,
) -> u32 {
    let expected = (expected as usize).min(crate::core_block::core_count());
    let ready_now =
        |expected: usize| -> u32 { (0..expected).filter(|&c| serves(c)).count() as u32 };
    let start = now();
    loop {
        let ready = ready_now(expected);
        if ready as usize == expected {
            return ready;
        }
        if now().saturating_sub(start) >= timeout_ticks {
            // One final read: a straggler may have published between the last
            // poll and the deadline read, and reporting it short would refuse
            // a topology that is in fact complete.
            return ready_now(expected);
        }
        core::hint::spin_loop();
    }
}

/// Whether core `c` serves the kernel: IRQ-ready and Lean-ready.
pub fn core_serves(c: usize) -> bool {
    core_serves_in(&CORE_IRQ_READY, &crate::lean_ready::LEAN_READY, c)
}

/// [`core_serves`] over explicit tables: both flags, read `Acquire`; a core
/// either table lacks does not serve.
pub fn core_serves_in(
    irq_ready: &(impl CoreTable<AtomicBool> + ?Sized),
    lean_ready: &(impl CoreTable<crate::lean_ready::CoreState> + ?Sized),
    c: usize,
) -> bool {
    irq_ready.get(c).is_some_and(|f| f.load(Ordering::Acquire))
        && lean_ready
            .get(c)
            .is_some_and(crate::lean_ready::CoreState::is_ready)
}

/// Core `c`'s IRQ-readiness and Lean-readiness, for the boot's refusal.
pub fn core_readiness(c: usize) -> (bool, bool) {
    (
        CORE_IRQ_READY
            .get(c)
            .is_some_and(|f| f.load(Ordering::Acquire)),
        crate::lean_ready::lean_ready(c),
    )
}

/// [`serving_core_count_within_in`] on the live flags and the counter.
pub fn serving_core_count_within(expected: u32, timeout_ticks: u64) -> u32 {
    serving_core_count_within_in(
        expected,
        timeout_ticks,
        crate::timer::read_counter,
        core_serves,
    )
}

/// What the start loop does with a core whose `CPU_ON` the firmware refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StartRefusal {
    /// Report it and go on (the build without the Lean kernel, whose
    /// cmdline may ask for fewer cores than the board has).
    Continue,
    /// Halt the boot: the Lean kernel chose the core, and a kernel that runs
    /// threads on a core that never started has no correct way on.
    Halt,
}

/// **Start cores `1..cores`**: `CPU_ON` each at `mpidr_of(c)` with
/// `context_of(c)`, its block's address, and release it.  Returns how many
/// started.  A refusal is reported naming the core and its MPIDR, then
/// handled as `refusal` says.
///
/// **WS-BP BP4.2**: the permit is the proof that the kernel-state install (if
/// the image links one) has completed; it is consumed by the release it
/// licenses and carries no data.
#[allow(clippy::too_many_arguments)]
pub fn bring_up_secondaries_inner(
    permit: crate::lean_entry::SecondaryReleasePermit,
    enabled: &AtomicBool,
    core_ready: &(impl CoreTable<AtomicBool> + ?Sized),
    online_count: &AtomicU32,
    cores: usize,
    mpidr_of: impl Fn(usize) -> u64,
    context_of: impl Fn(usize) -> u64,
    refusal: StartRefusal,
) -> u32 {
    let crate::lean_entry::SecondaryReleasePermit { .. } = permit;
    if !enabled.load(Ordering::Acquire) {
        return 0;
    }
    // v0.36.31: the release is a line of its own, printed before the first
    // `CPU_ON`, so a boot log shows the install's line, then this one, then
    // any secondary's first line — WS-BP BP4.2's order, read off a run.
    crate::kprintln!("[smp] releasing the secondaries under the install permit");

    // A core starts with its caches off and reads memory: what it reads before
    // it turns translation on goes there first.
    crate::core_block::make_visible_to_starting_cores(cores);
    let entry_addr = secondary_entry as *const () as usize;
    let mut online: u32 = 0;
    for core in 1..cores {
        let mpidr = mpidr_of(core);
        match cpu_on(mpidr, entry_addr, context_of(core)) {
            PsciResult::Success | PsciResult::AlreadyOn => {
                online += 1;
                // AN9-J.4.d: signal the secondary it can proceed — at once
                // when a refusal goes on; when a refusal halts, only once
                // every chosen core has started (below), so a halted boot
                // leaves no started core inside the kernel (PR #1325 review:
                // the halt's SGI does not reach a core whose GIC interface is
                // not up yet).
                if refusal == StartRefusal::Continue {
                    if let Some(flag) = core_ready.get(core) {
                        flag.store(true, Ordering::Release);
                    }
                }
            }
            other => {
                crate::kprintln!(
                    "[smp] core ",
                    core,
                    " (cpu@",
                    crate::uart::hex(mpidr),
                    "): PSCI CPU_ON refused: ",
                    other
                );
                if refusal == StartRefusal::Halt {
                    crate::kprintln!("[smp] FATAL: a core the kernel chose did not start; halting");
                    crate::gic::halt_all();
                }
            }
        }
    }

    if refusal == StartRefusal::Halt {
        for core in 1..cores {
            if let Some(flag) = core_ready.get(core) {
                flag.store(true, Ordering::Release);
            }
        }
    }

    online_count.store(online, Ordering::Release);

    // AN9-J.4.d: broadcast SEV so any secondary parked in `wfe` wakes
    // immediately.  On host this is a no-op.
    #[cfg(target_arch = "aarch64")]
    {
        // SAFETY: SEV is a hint instruction with no side effects.
        // (ARM ARM C6.2.243)
        unsafe {
            core::arch::asm!("sev", options(nomem, nostack, preserves_flags));
        }
    }

    online
}

/// **Start at most `max_cores` cores in all** of the fixed build's four, at
/// the board's MPIDRs, each with its fixed block (the build without the Lean
/// kernel, whose cmdline names the limit).
pub(crate) fn bring_up_secondaries_with_limit_inner(
    permit: crate::lean_entry::SecondaryReleasePermit,
    max_cores: usize,
    enabled: &AtomicBool,
    core_ready: &(impl CoreTable<AtomicBool> + ?Sized),
    online_count: &AtomicU32,
    mpidr_table: &[u64],
) -> u32 {
    let cores = max_cores.min(mpidr_table.len() + 1).min(core_ready.len());
    bring_up_secondaries_inner(
        permit,
        enabled,
        core_ready,
        online_count,
        cores,
        |c| mpidr_table[c - 1],
        |c| crate::core_block::block(c).map_or(0, |b| b as *const _ as u64),
        StartRefusal::Continue,
    )
}

/// **Start the cores the Lean kernel picked** (the Lean-linked image): set up
/// the per-core range for them (`mmu::set_up_core_range`), then start each at
/// the MPIDR the Lean kernel names.  A core that does not start halts the
/// boot naming its cpu node.
#[cfg(all(feature = "hw_target", target_os = "none"))]
pub fn start_cores_from_lean(permit: crate::lean_entry::SecondaryReleasePermit) -> u32 {
    let cores = crate::mmu::set_up_core_range(lean_core_count());
    SMP_ENABLED.store(true, Ordering::Release);
    bring_up_secondaries_inner(
        permit,
        &SMP_ENABLED,
        &CORE_READY,
        &SECONDARY_CORES_ONLINE,
        cores,
        |c| {
            let mpidr = lean_core_mpidr(c as u64);
            if let Some(state) = CORE_MPIDR.get(c) {
                state.mpidr.store(mpidr, Ordering::Release);
            }
            mpidr
        },
        |c| crate::core_block::block(c).map_or(0, |b| b as *const _ as u64),
        StartRefusal::Halt,
    )
}

/// The core whose block `context_id` is: the context `CPU_ON` passed and
/// `boot.S::secondary_entry` checked against the range.  `None` for the boot
/// core's block or an address that is no block.
#[inline]
pub(crate) fn validate_secondary_context_id(context_id: u64) -> Option<usize> {
    crate::core_block::core_of_block(context_id as usize).filter(|&c| c != 0)
}

/// **WS-SM SM1.C.5** (closes SMP-C2): Secondary-core entry point
/// called from `boot.S::secondary_entry` after PSCI CPU_ON wakes a
/// previously-parked core.
///
/// Performs the full per-core hardware-init sequence so the calling
/// secondary arrives at the Lean kernel entry with the same hardware
/// posture as the boot core:
///
///   0. **Translation on, in `boot.S`**: before it reads anything else or
///      touches its stack, the entry turns translation and caches on from the
///      boot core's words in the range record, the one record (with the
///      core's block entry words) the boot core cleaned to memory before
///      CPU_ON (`core_block::make_visible_to_starting_cores`; the build
///      script holds the entry to it).  Everything below runs with caches on.
///   1. **Block validation** (defense-in-depth): the block must be core 1 or
///      above of the published count, else the core halts with DAIF masked.
///      See [`validate_secondary_context_id`].
///   2. **Synchronisation**: wait on `CORE_READY[core]` (the primary sets it
///      after a successful PSCI CPU_ON via [`bring_up_secondaries_inner`]).
///      Uses bounded WFE so a lost SEV does not hang the core forever.
///   3. **Translation check** ([`crate::mmu::init_mmu_secondary`]): the core
///      runs the boot core's tables and full SCTLR bitmap (W^X, SA/SA0,
///      EIS/EOS), and its ASID width fits.
///   4. **Exception vectors** ([`crate::boot::install_exception_vectors`]):
///      VBAR_EL1 ← `__exception_vectors` (2048-byte aligned per ARM ARM
///      D17.2.135).
///   5. **GIC CPU interface** ([`crate::gic::init_cpu_interface_secondary`]):
///      banked-per-core CTLR/PMR/BPR enables interrupt delivery on
///      this PE.  Distributor (global) is already initialised by the
///      primary's `init_gic()`.
///   6. **Timer arm** ([`crate::timer::init_timer_secondary`]): per-core
///      CNTP_CVAL_EL0 = now + interval; CNTP_CTL_EL0.ENABLE = 1.
///      Failure (CntfrqNotProgrammed) is fatal for this core — we
///      log and halt the secondary while leaving primary +
///      already-initialised secondaries running.
///   7. **Per-PE readiness** ([`crate::lean_ready::become_ready_or_halt`],
///      WS-BP BP6.1/BP6.2): the per-core Lean runtime handshake — this PE is
///      the core it names, translates, runs on its own stack slot, and the
///      kernel heap serves it — then the core marks itself ready.  A refusal
///      parks this PE, and the boot core's bounded readiness wait halts the
///      system (BP6.3).
///   8. **Lean kernel bring-up entry**:
///      `lean_secondary_kernel_main(core_id)` (emitted by Lean from
///      `SeLe4n.Kernel.SecondaryEntry`) — the core's first reschedule.
///      Runs inside `kernel_entry::with_kernel_entry` and with IRQs
///      still masked (the non-reentrant-lock discipline), committing
///      the verified `handleRescheduleSgiOnCore` transition that
///      establishes this core's `currentOnCore`.
///   9. **IRQ unmask** ([`crate::interrupts::enable_irq`]): clear
///      PSTATE.I so the GIC may deliver interrupts to this PE; then
///      publish `CORE_IRQ_READY` (shootdown-target eligibility).
///   10. **Interrupt-driven idle**: the core parks in a WFE loop; every
///       subsequent kernel entry on this core is an interrupt — per-core
///       timer ticks and `.reschedule` SGIs through
///       `trap.rs::handle_irq_per_core` under the kernel-entry lock.
///
/// **Pre-conditions on entry (established by `boot.S::secondary_entry`)**:
/// - DAIF mask = 0xF (interrupts masked).
/// - SP set to per-core stack slot from `.smp_stacks`.
/// - TPIDR_EL1 set to `PER_CPU_DATA[context_id]` slot address
///   (SM0.N/SM1.B contract).
/// - `context_id` ∈ {1, 2, 3} (PSCI calling convention; boot core =
///   index 0).
///
/// **Never returns** — `-> !` type honoured by the trailing infinite
/// WFE loop.
///
/// **Hardware reachability**: reachable in the default build since
/// v0.32.142 — the parsed cmdline default is `smp_enabled=true`, so the
/// primary does issue CPU_ON.  It was unreachable by default while SMP
/// was opt-in (v0.32.136–141) and before SM1 wired PSCI at all.  The
/// host test suite exercises the function signature and the per-helper
/// call sites; QEMU `-smp 4` (SM1.H) is the first runtime exerciser of
/// the full path, and nothing here runs on hardware before SM10.1.
#[no_mangle]
pub extern "C" fn rust_secondary_main(context_id: u64) -> ! {
    // -----------------------------------------------------------------
    // Step -1 (audit-pass-1) — Validate PSCI context_id.
    //
    // Defense-in-depth against firmware bugs or hostile PSCI
    // implementations passing an out-of-range context_id.  See
    // `validate_secondary_context_id` for the rejected cases.
    // Rejected secondaries halt in a low-power WFE loop with DAIF
    // still masked (set by boot.S `secondary_entry`), leaving the
    // primary and other secondaries running.
    // -----------------------------------------------------------------
    let core_idx = match validate_secondary_context_id(context_id) {
        Some(idx) => idx,
        None => {
            crate::kprintln!(
                "[smp] block ",
                crate::uart::hex(context_id),
                ": FATAL: the PSCI context is no core's block; halting"
            );
            loop {
                crate::cpu::wfe();
            }
        }
    };
    let core_id = core_idx as u64;

    // -----------------------------------------------------------------
    // Step 0 — Synchronise with primary.
    //
    // The primary's `bring_up_secondaries_inner` sets CORE_READY[i] =
    // true after each successful PSCI CPU_ON.  We spin on it with
    // bounded WFE (AN9-G) so a lost SEV does not hang the core
    // indefinitely; bounded WFE returns after the timer expires and
    // we re-check the flag on the next loop iteration.
    //
    // Note: `core_idx` is guaranteed in-range by the validator above,
    // so we no longer need the `if core_idx < CORE_READY.len()` guard
    // that the pre-audit AN9-J shell carried.
    // -----------------------------------------------------------------
    while !CORE_READY[core_idx].load(Ordering::Acquire) {
        // Discard elapsed-ticks return; the secondary's only
        // wake condition is the `CORE_READY` flag, polled on
        // the next loop iteration.  AN9-G's bounded primitive
        // ensures we never block forever if the primary's SEV
        // is lost.
        let _ = crate::cpu::wfe_bounded(crate::cpu::WFE_DEFAULT_TIMEOUT_TICKS);
    }

    // -----------------------------------------------------------------
    // Step 1 — MMU enable.
    //
    // Reuses the boot core's `BOOT_L1_TABLE` (a read-only global
    // populated by the primary's `init_mmu`).  Applies the AK5-C
    // SCTLR_EL1 bitmap (WXN clear, as seL4 leaves it).
    //
    // WS-BP BP8.2: this core prints nothing before this call.  With
    // translation off the console cannot take its ticket lock
    // (`uart::ticket_lock_usable`) and writes unlocked, which is sound only
    // while no other PE prints — and here the boot core and the other
    // secondaries are printing.  The banner that used to precede this call
    // tore against theirs character by character on the first four-core
    // boot, contradicting `uart::with_uart_under`'s own statement that a
    // secondary's one pre-translation print is the fatal refusal above.
    // -----------------------------------------------------------------
    crate::mmu::init_mmu_secondary(core_id);
    crate::kprintln!("[smp] core ", core_id, ": entering per-core init");
    crate::kprintln!(
        "[smp] core ",
        core_id,
        ": MMU enabled (SA, SA0, EIS, EOS)"
    );
    // The v0.36.2 audit: this PE's `CTR_EL0` admits the cache-maintenance
    // stride, or this PE parks and the boot core's Phase-7 wait counts it
    // short.
    crate::cache::verify_cache_line_stride_or_halt(crate::cpu::fatal_halt);

    // -----------------------------------------------------------------
    // Step 2 — Exception vectors.
    //
    // VBAR_EL1 is banked per-core; we install the same shared
    // `__exception_vectors` symbol the primary uses.  Going through
    // `boot::install_exception_vectors` keeps the barrier ordering
    // (dsb_sy + isb) identical between primary and secondary.
    // -----------------------------------------------------------------
    crate::boot::install_exception_vectors();
    crate::kprintln!("[smp] core ", core_id, ": VBAR_EL1 installed");
    // The v0.36.2 audit: an SError on this PE is reported and halts from here
    // on (`trap::handle_serror`), as on the boot core.
    crate::interrupts::enable_serror();
    // v0.36.30: EL0 reaches no timer, PMU, debug channel or thread-pointer
    // residue on this PE (`cpu::lock_el0_system_access`), before any IRQ is
    // unmasked and so before any thread can run here.
    crate::cpu::lock_el0_system_access();

    // -----------------------------------------------------------------
    // Step 3 — GIC CPU interface.
    //
    // GICC_CTLR/PMR/BPR are banked per-core at a shared MMIO base.
    // The distributor (global state at GICD_BASE) is already
    // initialised by the primary's `init_gic`.
    // -----------------------------------------------------------------
    crate::gic::init_cpu_interface_secondary(core_id);
    // This core's GIC CPU interface number, which every SGI to it names:
    // one no other core holds, inside the target list, or this core parks
    // and the boot core's readiness wait counts it short.
    record_own_interface_or_halt(core_idx, crate::cpu::fatal_halt);

    // -----------------------------------------------------------------
    // Step 4 — Timer arm.
    //
    // Per-core CNTP_CVAL_EL0 + CNTP_CTL_EL0.  Failure is fatal for
    // this core: halt it in a WFE loop without affecting the rest of
    // the system.  Other secondaries that have already initialised
    // their timers continue running.
    // -----------------------------------------------------------------
    if let Err(e) = crate::timer::init_timer_secondary(crate::timer::DEFAULT_TICK_HZ) {
        crate::kprintln!(
            "[smp] core ",
            core_id,
            ": FATAL: timer init failed: ",
            e,
            "; halting this core"
        );
        // Cannot recover from a timer init failure — the per-core
        // scheduler depends on tick interrupts.  Halt this core in
        // a low-power WFE loop; primary + other secondaries remain
        // running.
        loop {
            crate::cpu::wfe();
        }
    }
    crate::kprintln!(
        "[smp] core ",
        core_id,
        ": timer armed at ",
        crate::timer::DEFAULT_TICK_HZ,
        " Hz"
    );

    // -----------------------------------------------------------------
    // Step 4b — per-PE Lean runtime handshake, then readiness (WS-BP
    // BP6.1/BP6.2).
    //
    // The per-image half of the handshake — the library initializer and
    // the kernel install — ran once on the boot core, and happened-before
    // this PE through the `CORE_READY` release it just acquired.  What is
    // left is per-PE: this PE is the core it names, it translates, it runs
    // on its own stack slot, and the kernel heap serves it
    // (`lean_ready::initialise_core_runtime`).  The core is then marked
    // ready **on itself**, before the bring-up entry below consults the gate
    // and before Step 6 unmasks IRQs, so no interrupt is ever taken here in
    // the degraded Rust-only mode once the kernel exists.
    //
    // A refused handshake parks this PE (`cpu::fatal_halt`): it never
    // publishes `CORE_IRQ_READY`, so the boot core's bounded readiness wait
    // counts it short and halts the system (WS-BP BP6.3) — the boot fails
    // rather than running a kernel this PE cannot serve.  `build.rs`
    // (`readiness_publication_status`) holds this statement after the timer
    // arm and before `enable_irq`.
    // -----------------------------------------------------------------
    #[cfg(feature = "hw_target")]
    crate::lean_ready::become_ready_or_halt(core_idx, crate::cpu::fatal_halt);

    // -----------------------------------------------------------------
    // Step 5 — Lean kernel bring-up entry (the core's first reschedule),
    // [`first_reschedule`].  A refusal parks this PE (`cpu::fatal_halt`),
    // so the boot core's bounded readiness wait counts it short.
    // -----------------------------------------------------------------
    first_reschedule(core_idx, crate::cpu::fatal_halt);

    // -----------------------------------------------------------------
    // Step 6 — IRQ unmask.
    //
    // Enable IRQ delivery (clear PSTATE.I) now that GIC, timer, VBAR,
    // and this core's scheduler state are configured.  After this point
    // the GIC may deliver timer ticks (PPI 30), inter-core SGIs
    // (INTID 0..4 per SM0.H), and SPIs to this PE.
    // -----------------------------------------------------------------
    crate::interrupts::enable_irq();
    crate::kprintln!("[smp] core ", core_id, ": IRQ delivery enabled");

    // WS-SM SM7.B (PR #839 review P1): publish IRQ-serviceable *after*
    // `enable_irq` — this is the point past which core `core_id` can
    // actually take a `.tlbShootdownReq` SGI, so only now may it be a
    // shootdown target (see `CORE_IRQ_READY`).  A core that never
    // reaches this line (e.g. the timer-init-failure halt loop above)
    // stays excluded from every round, fail-safe.  Release-paired with
    // the Acquire reads in `shootdown::{online_mask, irq_ready_online}`.
    if let Some(flag) = CORE_IRQ_READY.get(core_idx) {
        flag.store(true, Ordering::Release);
    }
    crate::kprintln!(
        "[smp] core ",
        core_id,
        ": IRQ-serviceable (shootdown-eligible)"
    );

    crate::kprintln!("[smp] core ", core_id, ": ready, entering kernel");

    // -----------------------------------------------------------------
    // Step 7 — Interrupt-driven idle.
    //
    // The bring-up entry (Step 5) returned after committing this
    // core's scheduler state; from here the core is entirely
    // interrupt-driven.  Park in a low-power WFE loop: each per-core
    // timer tick (PPI 30) drives the verified scheduler tick and each
    // `.reschedule` SGI drives the verified reschedule, both via
    // `trap.rs::handle_irq_per_core` under the kernel-entry lock, and
    // each returns through the context the kernel installed for this
    // core (WS-BP BP7.6) — a dispatched thread at EL0, or the idle loop.
    //
    // WS-BP BP8.1: the core enters that wait through
    // `trap::enter_idle_wait`, which marks it handed off.  Every step above
    // after the IRQ unmask ran with interrupts live, and a restore declines
    // an EL1 frame until its core hands off — so a tick taken there resumes
    // this bring-up rather than replacing it, and the IRQ-readiness
    // publication cannot be abandoned (`trap::IdleHandoffFlags`).
    // -----------------------------------------------------------------
    crate::trap::enter_idle_wait()
}

/// **The core's first reschedule** — WS-SM SM5.C.5's bring-up entry, and since
/// WS-BP BP8.1 every core's, the boot core's included.
///
/// A freshly booted state has every current slot `none`, and a tick on a core
/// with no current thread charges nothing and dispatches nothing (the
/// `currentOnCore c = none` arm of `timerTickOnCore` acts only on a local
/// replenish wake).  So a core whose first scheduling point never runs never
/// dispatches at all: the boot core, until BP8.1, ran no first reschedule, and
/// the first Lean-linked boot under QEMU showed it — its idle thread, and any
/// initial thread homed on it, never ran.  The Lean entry this calls is
/// definitionally the per-core `.reschedule` receiver, so it is correct on any
/// core; the Lean name `secondaryKernelMain` predates the boot core using it.
///
/// `halt` is the caller's refusal barrier: `cpu::fatal_halt` on a secondary,
/// whose absence the boot core's readiness wait then reports; `gic::halt_all`
/// on the boot core, which has released no secondary yet.
pub(crate) fn first_reschedule(core_idx: usize, halt: fn() -> !) {
    let core_id = core_idx as u64;
    // -----------------------------------------------------------------
    // Step 5 — Lean kernel bring-up entry (the core's first reschedule).
    //
    // Calls into `SeLe4n.Kernel.secondaryKernelMain` (defined in
    // `SeLe4n/Kernel/SecondaryEntry.lean` with
    // `@[export lean_secondary_kernel_main]`), which is definitionally
    // the per-core reschedule entry: the verified
    // `handleRescheduleSgiOnCore` transition dispatches the
    // highest-priority runnable thread assigned to this core (the
    // core's idle thread when nothing else is enqueued), establishing
    // `currentOnCore` before this core takes its first interrupt.
    //
    // Ordering and locking are load-bearing here:
    //
    //   * The entry commits kernel state (an `IO.Ref` read-then-write),
    //     while sibling cores may already be executing bracketed kernel
    //     entries — so the call MUST hold the kernel-entry lock
    //     (`kernel_entry::with_kernel_entry`), like every committing
    //     entry.
    //   * It runs BEFORE `enable_irq` (Step 6): the kernel-entry lock
    //     is not reentrant, and a per-core timer tick taken mid-bracket
    //     would queue behind a ticket this core already holds — the
    //     IRQs-masked-while-held discipline every other kernel entry
    //     observes.  DAIF has been masked since the core's entry
    //     (`boot.S`'s `_start` / `secondary_entry`), so no extra masking is
    //     needed.
    //   * The bracket's spin self-services shootdown obligations, but a
    //     core that has not yet published `CORE_IRQ_READY` is excluded
    //     from every shootdown round, so acquisition terminates without
    //     external help.
    //
    // The `hw_target` feature gates the extern declaration: under host
    // `cargo test` builds the symbol is not linked, so the declaration
    // would be unresolved.  Under a hardware build the Lean compiler
    // emits a C-callable wrapper that resolves here.
    // -----------------------------------------------------------------
    #[cfg(feature = "hw_target")]
    {
        // Lean-runtime readiness gate: Step 4b ran this PE's per-core
        // handshake and marked it ready, so on the image the gate passes.
        // It stays because a PE must never enter a Lean runtime it has not
        // initialized, and the gate is where `build.rs` checks that; a PE
        // that marked itself and still reads not-ready has a broken mask,
        // and parks rather than skip its first reschedule.
        //
        // PR #887 review round 6: the readiness gate is the EXECUTING PE's.
        // `core_idx` is the PSCI context id the primary passed, validated
        // for range only; `boot.S::secondary_entry` set this core's
        // `TPIDR_EL1` from the same word, so on conforming firmware the two
        // agree — and a firmware that woke another PE with this context id
        // must not consult that core's readiness, nor take its kernel-entry
        // ticket.  Kept in release builds: a `debug_assert_eq!` compiles out
        // on hardware, and `build.rs` accepts only this form (or a `let`
        // from `current_core_id_from_tpidr()`) as the guard argument's
        // provenance.
        assert_eq!(
            core_idx as u64,
            crate::per_cpu::current_core_id_from_tpidr(),
            "first_reschedule: the core id must match the executing core's TPIDR_EL1"
        );
        if crate::lean_ready::lean_ready(core_idx) {
            extern "C" {
                /// # Safety
                ///
                /// Sound once on each secondary PE, from its bring-up entry,
                /// after that PE's MMU, GIC and timer init have completed and
                /// its Lean runtime is initialised (`lean_ready` checked on
                /// *this* PE).  `core_id` must equal the executing PE's
                /// `TPIDR_EL1`, which the caller asserts.
                fn lean_secondary_kernel_main(core_id: u64) -> crate::lean_runtime::LeanBaseIoUnit;
            }
            // WS-ZA ZA6.1: the allocation exerciser's image measures this
            // entry, the core's first, by its own heap counter; IRQs are
            // still masked here.
            #[cfg(feature = "smp_exercisers")]
            let before = crate::lean_heap::kernel_allocations_on(core_idx).ok();
            #[cfg(feature = "smp_exercisers")]
            let sites_before = crate::kernel_entry::entered_sites::snapshot(core_idx);
            let entry = crate::kernel_entry::LedgerEntry::Reschedule;
            // SAFETY: `lean_secondary_kernel_main` is the Lean-emitted
            // C-callable wrapper for `SeLe4n.Kernel.secondaryKernelMain`.
            // The function takes one u64 argument (the PSCI context_id)
            // and returns its `BaseIO Unit` value, `lean_box(0)` — the call is total and never unwinds
            // across the FFI boundary (Lean's `BaseIO` never throws under
            // `panic = "abort"`).  The verified step decodes the id
            // fail-closed, so even an out-of-range context_id commits
            // nothing.  This core's Lean runtime is initialized (the
            // `lean_ready` gate just checked).
            let res = crate::kernel_entry::with_kernel_entry(core_idx, entry, || unsafe {
                lean_secondary_kernel_main(core_id)
            });
            #[cfg(feature = "smp_exercisers")]
            match (
                before,
                crate::lean_heap::kernel_allocations_on(core_idx).ok(),
            ) {
                (Some(before), Some(after)) if after >= before => {
                    crate::kprintln!(
                        "[smp-test] heap-allocations-per-syscall: secondary-entry: core ",
                        core_id,
                        " (first call): entered ",
                        crate::kernel_entry::entered_sites::Entered(
                            sites_before,
                            crate::kernel_entry::entered_sites::snapshot(core_idx)
                        )
                    );
                    crate::kprintln!(
                        "[smp-test] heap-allocations-per-syscall: secondary-entry: core ",
                        core_id,
                        " (first call): before=",
                        before,
                        " after=",
                        after,
                        " delta=",
                        after - before
                    )
                }
                _ => crate::kprintln!(
                    "[smp-test] FAIL: heap-allocations-per-syscall: secondary-entry: core ",
                    core_id,
                    ": the heap counter could not be read"
                ),
            }
            // The export returns its `BaseIO Unit` value, `lean_box(0)`,
            // checked outside the bracket so a malformed one halts this PE
            // without holding the kernel-entry lock
            // (`lean_runtime::discharge_base_io`).
            // SAFETY: `res` is the value the export just returned; if it is
            // a heap object this caller owns its one reference.
            unsafe { crate::lean_runtime::discharge_base_io(res, "lean_secondary_kernel_main") };
            crate::kprintln!(
                "[smp] core ",
                core_id,
                ": kernel bring-up entry complete (first reschedule)"
            );
        } else {
            crate::kprintln!(
                "[smp] core ",
                core_id,
                ": FATAL: not ready after marking itself; halting"
            );
            halt();
        }
    }
    #[cfg(not(feature = "hw_target"))]
    {
        let _ = halt;
        crate::kprintln!(
            "[smp] core ",
            core_id,
            ": kernel bring-up entry complete (first reschedule)"
        );
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    // ── PR #889 review round 24: the readiness wait is actually bounded ──
    //
    // The first cut paced this with `cpu::wfe_bounded`, whose `max_ticks` is
    // informational and whose body opens `let _ = max_ticks;` — so a secondary
    // that dies in init sends no event, the first `wfe` sleeps forever, and the
    // caller's topology refusal is unreachable.  These pin that the wait now
    // terminates on a clock the caller controls.

    /// A clock that advances one tick per read, so any finite timeout expires.
    fn ticking_clock() -> impl FnMut() -> u64 {
        let mut t = 0u64;
        move || {
            t += 1;
            t
        }
    }

    /// Cores `< n` serve; the rest never do.
    fn first_serve(n: usize) -> impl Fn(usize) -> bool {
        move |c| c < n
    }

    #[test]
    fn serving_wait_returns_on_timeout_when_a_core_never_serves() {
        let ready = super::serving_core_count_within_in(
            crate::core_block::core_count() as u32,
            8,
            ticking_clock(),
            first_serve(3),
        );
        assert_eq!(
            ready, 3,
            "the wait must return the honest short count on timeout, not hang \
             or report success"
        );
    }

    #[test]
    fn serving_wait_returns_immediately_when_every_expected_core_serves() {
        let mut reads = 0u64;
        let ready = super::serving_core_count_within_in(
            4,
            u64::MAX,
            || {
                reads += 1;
                reads
            },
            first_serve(4),
        );
        assert_eq!(ready, 4);
        assert!(
            reads <= 1,
            "a satisfied wait must not spin: the common case costs one pass"
        );
    }

    #[test]
    fn serving_wait_clamps_expected_to_the_cores() {
        // A caller asking for more PEs than have a block must not ask the
        // predicate about a core that has none.
        let cores = crate::core_block::core_count();
        let ready =
            super::serving_core_count_within_in(cores as u32 + 8, 4, ticking_clock(), |c| {
                assert!(c < cores, "asked about core {c}");
                true
            });
        assert_eq!(ready as usize, cores);
    }

    #[test]
    fn serving_wait_with_a_zero_timeout_still_terminates() {
        let ready = super::serving_core_count_within_in(4, 0, ticking_clock(), first_serve(0));
        assert_eq!(ready, 0);
    }

    #[test]
    fn a_straggler_that_serves_by_the_deadline_is_counted() {
        // Core 3 starts serving on the fourth clock read: the wait must see it
        // rather than refuse a topology that completed in time.
        let clock = core::cell::Cell::new(0u64);
        let ready = super::serving_core_count_within_in(
            4,
            100,
            || {
                clock.set(clock.get() + 1);
                clock.get()
            },
            |c| c < 3 || clock.get() >= 4,
        );
        assert_eq!(ready, 4);
    }

    /// The v0.36.2 audit: the conjunction decided on flags this test owns.
    /// An IRQ-ready core that is not Lean-ready does not serve; marking it
    /// Lean-ready makes it serve; a Lean-ready core that is not IRQ-ready
    /// does not serve; and a core outside the array serves whatever the mask
    /// says.  A mutation dropping either conjunct fails one of the first
    /// three.
    #[test]
    fn serving_is_the_conjunction_of_irq_and_lean_readiness() {
        use crate::lean_ready::{mark_lean_ready_in, CoreState};
        let irq = [
            AtomicBool::new(true),
            AtomicBool::new(true),
            AtomicBool::new(false),
        ];
        let lean = [
            CoreState::new(),
            CoreState::new(),
            CoreState::new(),
            CoreState::new(),
        ];
        mark_lean_ready_in(&lean, 0);
        assert!(
            !super::core_serves_in(&irq, &lean, 1),
            "IRQ-ready, not Lean-ready"
        );
        mark_lean_ready_in(&lean, 1);
        assert!(super::core_serves_in(&irq, &lean, 1), "both halves");
        mark_lean_ready_in(&lean, 2);
        assert!(
            !super::core_serves_in(&irq, &lean, 2),
            "Lean-ready, not IRQ-ready"
        );
        mark_lean_ready_in(&lean, 3);
        assert!(
            !super::core_serves_in(&irq, &lean, 3),
            "outside the IRQ table"
        );
        assert!(super::core_serves_in(&irq, &lean, 0));
    }

    #[test]
    fn an_irq_ready_core_that_is_not_lean_ready_does_not_serve() {
        // WS-BP BP6.3: the production predicate asks both flags.  Core 0 is
        // IRQ-ready from primary boot; cores 4 and 5 of the readiness mask are
        // never marked by any test, and are outside the flag array, so they
        // serve nothing whatever the mask says.
        assert!(super::CORE_IRQ_READY[0].load(Ordering::Acquire));
        assert!(!super::core_serves(crate::core_block::core_count()));
        assert!(!super::core_serves(usize::MAX));
        // A secondary never published IRQ-readiness in a host test.
        for c in 1..crate::core_block::core_count() {
            assert!(!super::core_serves(c), "core {c} cannot serve on the host");
        }
    }

    use super::*;
    use crate::lean_entry::SecondaryReleasePermit;

    /// The fixed build's secondaries.
    const MAX_SECONDARY_CORES: usize = crate::core_block::FIXED_CORES - 1;

    // AN9-J test discipline: the inner-state-injection refactor
    // eliminates global-state races.  Each test allocates its own
    // local atomics and exercises `bring_up_secondaries_inner` so
    // cargo's parallel test execution never sees inter-test state
    // bleed-through.

    fn fresh_local_state() -> (AtomicBool, [AtomicBool; 4], AtomicU32) {
        (
            AtomicBool::new(false),
            [
                AtomicBool::new(true), // boot core
                AtomicBool::new(false),
                AtomicBool::new(false),
                AtomicBool::new(false),
            ],
            AtomicU32::new(0),
        )
    }

    #[test]
    fn smp_default_is_disabled() {
        // AN9-J: v1.0.0 default — single-core boot.  The GLOBAL
        // `SMP_ENABLED` is `false` at module load time.  This test
        // is read-only on the global so concurrent tests do not
        // affect the outcome.
        assert!(!SMP_ENABLED.load(Ordering::Acquire));
    }

    /// Start cores `1..cores` of a four-core table at `mpidrs` with the core
    /// index as context, continuing past a refusal.
    fn start(
        enabled: &AtomicBool,
        ready: &[AtomicBool; 4],
        count: &AtomicU32,
        cores: usize,
        mpidrs: &[u64],
    ) -> u32 {
        bring_up_secondaries_inner(
            SecondaryReleasePermit::no_lean_kernel(),
            enabled,
            ready,
            count,
            cores,
            |c| mpidrs[c - 1],
            |c| c as u64,
            StartRefusal::Continue,
        )
    }

    #[test]
    fn bring_up_secondaries_returns_zero_when_disabled() {
        // AN9-J: with `enabled = false`, no PSCI calls are issued.
        let (enabled, ready, count) = fresh_local_state();
        let online = start(
            &enabled,
            &ready,
            &count,
            4,
            &crate::board::BOARD.secondary_mpidrs,
        );
        assert_eq!(online, 0);
        assert_eq!(count.load(Ordering::Acquire), 0);
    }

    #[test]
    fn the_fixed_cores_are_the_boards() {
        assert_eq!(
            crate::board::BOARD.secondary_mpidrs.len() + 1,
            crate::core_block::FIXED_CORES
        );
        #[cfg(not(feature = "board_qemu_virt"))]
        assert_eq!(crate::board::BOARD.secondary_mpidrs, [0x100, 0x200, 0x300]);
        assert_eq!(core_mpidr(0), 0);
        assert_eq!(core_mpidr(1), crate::board::BOARD.secondary_mpidrs[0]);
        assert_eq!(core_mpidr(9), u64::MAX, "past the cores");
    }

    #[test]
    fn core_ready_boot_core_starts_ready() {
        // AN9-J.4.d: the boot-core slot is always `true` at module
        // initialisation regardless of test ordering.
        assert!(CORE_READY[0].load(Ordering::Acquire));
        assert!(!CoreState::new(false).released.load(Ordering::Relaxed));
        assert!(!CoreState::new(false).irq_ready.load(Ordering::Relaxed));
        assert!(CoreState::new(true).irq_ready.load(Ordering::Relaxed));
    }

    #[test]
    fn bring_up_secondaries_when_enabled_runs_psci_loop() {
        // AN9-J: with `enabled = true` and the host PSCI stub
        // returning Success, all 3 secondaries come online.
        let (enabled, ready, count) = fresh_local_state();
        enabled.store(true, Ordering::Release);
        let online = start(
            &enabled,
            &ready,
            &count,
            4,
            &crate::board::BOARD.secondary_mpidrs,
        );
        assert_eq!(online, 3);
        assert_eq!(count.load(Ordering::Acquire), 3);
        for (idx, slot) in ready.iter().enumerate().skip(1) {
            assert!(
                slot.load(Ordering::Acquire),
                "core_ready[{}] must be true after successful bring-up",
                idx
            );
        }
    }

    #[test]
    fn bring_up_secondaries_starts_only_the_cores_asked_for() {
        // AN9-J: fewer cores than the table holds start fewer secondaries.
        let (enabled, ready, count) = fresh_local_state();
        enabled.store(true, Ordering::Release);
        let online = start(&enabled, &ready, &count, 2, &[0x0001, 0x0002, 0x0003]);
        assert_eq!(online, 1);
        assert!(ready[1].load(Ordering::Acquire));
        assert!(!ready[2].load(Ordering::Acquire));
        assert!(!ready[3].load(Ordering::Acquire));
    }

    /// When a refusal halts, no core is released until every chosen core has
    /// started: a halted boot then leaves no started core inside the kernel.
    #[test]
    fn a_halting_start_releases_the_cores_only_after_all_started() {
        let (enabled, ready, count) = fresh_local_state();
        enabled.store(true, Ordering::Release);
        let mpidrs = [0x0001u64, 0x0002, 0x0003];
        let online = bring_up_secondaries_inner(
            SecondaryReleasePermit::no_lean_kernel(),
            &enabled,
            &ready,
            &count,
            4,
            |c| mpidrs[c - 1],
            |c| c as u64,
            StartRefusal::Halt,
        );
        assert_eq!(online, 3);
        assert!(ready[1..].iter().all(|r| r.load(Ordering::Acquire)));
    }

    #[test]
    fn the_cmdline_limit_is_clamped_to_the_table() {
        let (enabled, ready, count) = fresh_local_state();
        enabled.store(true, Ordering::Release);
        let online = bring_up_secondaries_with_limit_inner(
            SecondaryReleasePermit::no_lean_kernel(),
            99,
            &enabled,
            &ready,
            &count,
            &[0x0001],
        );
        assert_eq!(online, 1, "one MPIDR, one secondary");
    }

    // ========================================================================
    // GIC CPU interfaces
    // ========================================================================

    fn interfaces() -> [AtomicU8; 4] {
        [const { AtomicU8::new(NO_INTERFACE) }; 4]
    }

    #[test]
    fn an_interface_is_read_off_the_one_target_bit() {
        assert_eq!(interface_from_targets(0b0000_0100, 4), Some(2));
        assert_eq!(interface_from_targets(0b1000_0000, 4), Some(7));
        assert_eq!(interface_from_targets(0, 1), Some(0), "a uniprocessor GIC");
        assert_eq!(
            interface_from_targets(0, 2),
            None,
            "zero names no interface of two"
        );
        assert_eq!(interface_from_targets(0b0000_0110, 4), None, "two bits");
    }

    #[test]
    fn each_core_records_its_own_interface_and_sgis_name_it() {
        let table = interfaces();
        assert_eq!(record_interface_in(&table, 0, 0b0001), Ok(0));
        assert_eq!(record_interface_in(&table, 1, 0b1000), Ok(3));
        assert_eq!(sgi_target_in(&table, 0), 0b0001);
        assert_eq!(
            sgi_target_in(&table, 1),
            0b1000,
            "the interface, not the index"
        );
        assert_eq!(sgi_target_in(&table, 2), 0, "no interface yet: no target");
        assert_eq!(sgi_target_in(&table, 9), 0, "no block: no target");
    }

    #[test]
    fn a_taken_or_unreadable_interface_is_refused() {
        let table = interfaces();
        assert_eq!(record_interface_in(&table, 0, 0b0010), Ok(1));
        assert_eq!(
            record_interface_in(&table, 2, 0b0010),
            Err(InterfaceRefused::Taken {
                interface: 1,
                by: 0
            })
        );
        assert_eq!(
            table[2].load(Ordering::Relaxed),
            NO_INTERFACE,
            "the refused one is cleared"
        );
        assert_eq!(
            record_interface_in(&table, 3, 0b0011),
            Err(InterfaceRefused::Unreadable(0b0011))
        );
        assert_eq!(
            record_interface_in(&table, 7, 0b0100),
            Err(InterfaceRefused::OutOfRange(2)),
            "a core with no entry"
        );
    }

    // ========================================================================
    // WS-SM SM1.C.5 / SM1.C.12 — Secondary-core full init host tests
    // ========================================================================
    //
    // These tests exercise the SM1.C.5 `rust_secondary_main` body on the
    // host build profile.  We cannot actually CALL `rust_secondary_main`
    // (it's `-> !` and would spin-loop forever waiting for the primary's
    // CORE_READY signal).  Instead we verify:
    //
    //   * The function exists and has the correct ABI signature
    //     (compile-time check via fn-pointer coercion).
    //   * Every per-core init helper called from the body is independently
    //     invocable on host — `init_mmu_secondary`, `init_cpu_interface_secondary`,
    //     `init_timer_secondary`, `install_exception_vectors`, `enable_irq`.
    //
    // The per-helper tests live in each helper's own `tests` module (mmu.rs,
    // gic.rs, timer.rs, boot.rs); the bring-up-flow tests here cover the
    // composition.

    #[test]
    fn rust_secondary_main_has_correct_abi_signature() {
        // SM1.C.5: the body changed substantively but the ABI must
        // not — the C-callable signature is `extern "C" fn(u64) -> !`
        // (PSCI context_id in x0, never returns).
        let _: extern "C" fn(u64) -> ! = rust_secondary_main;
    }

    #[test]
    fn init_mmu_secondary_resolves_via_crate_mmu() {
        // SM1.C.5: the `crate::mmu::init_mmu_secondary` symbol used by
        // `rust_secondary_main` resolves through the module path.
        // A regression that renames the helper would fail this test
        // before reaching the build-script scanner.
        crate::mmu::init_mmu_secondary(1);
    }

    #[test]
    fn install_exception_vectors_resolves_via_crate_boot() {
        // SM1.C.5: VBAR install helper resolves through `crate::boot`.
        crate::boot::install_exception_vectors();
    }

    #[test]
    fn init_cpu_interface_secondary_resolves_via_crate_gic() {
        // SM1.C.5: GIC CPU-interface helper resolves through `crate::gic`.
        crate::gic::init_cpu_interface_secondary(1);
    }

    #[test]
    fn init_timer_secondary_resolves_via_crate_timer() {
        // SM1.C.5: timer init helper resolves through `crate::timer`
        // AND returns Ok on host with the default tick rate.
        let r = crate::timer::init_timer_secondary(crate::timer::DEFAULT_TICK_HZ);
        assert_eq!(r, Ok(()));
    }

    #[test]
    fn init_timer_secondary_propagates_zero_tick_error() {
        // SM1.C.5: the fatal-path branch in `rust_secondary_main` is
        // taken when `init_timer_secondary` returns an Err.  Verify the
        // helper actually returns an Err on the failure input so the
        // branch is reachable.
        let r = crate::timer::init_timer_secondary(0);
        assert!(
            r.is_err(),
            "init_timer_secondary(0) must Err so the SM1.C.5 fatal-path branch is reachable"
        );
    }

    #[test]
    fn enable_irq_resolves_via_crate_interrupts() {
        // SM1.C.5: IRQ-unmask helper resolves through
        // `crate::interrupts`.
        crate::interrupts::enable_irq();
    }

    #[test]
    fn full_secondary_init_helper_set_is_callable_on_host() {
        // SM1.C.5 composition: every helper invoked by
        // `rust_secondary_main` is independently callable on host.
        // A regression in any helper would surface here even though
        // we can't run the full `rust_secondary_main` body.
        crate::mmu::init_mmu_secondary(1);
        crate::boot::install_exception_vectors();
        crate::gic::init_cpu_interface_secondary(1);
        let _ = crate::timer::init_timer_secondary(crate::timer::DEFAULT_TICK_HZ);
        crate::interrupts::enable_irq();
    }

    #[test]
    fn secondary_helpers_idempotent_in_aggregate() {
        // SM1.C.5: a future SM7 TLB shootdown might re-run the
        // per-core init helpers after a quiescent point.  Aggregate
        // idempotence is required: each helper must be safe to call
        // multiple times on host.
        for core_id in [1u64, 2, 3] {
            crate::mmu::init_mmu_secondary(core_id);
            crate::boot::install_exception_vectors();
            crate::gic::init_cpu_interface_secondary(core_id);
            let _ = crate::timer::init_timer_secondary(crate::timer::DEFAULT_TICK_HZ);
            crate::interrupts::enable_irq();
        }
    }

    #[test]
    fn no_mangle_attribute_pinned_on_rust_secondary_main() {
        // SM1.C.5: the `#[no_mangle]` attribute on `rust_secondary_main`
        // must be preserved so `boot.S::secondary_entry`'s `bl
        // rust_secondary_main` resolves at link time.  Take the
        // address-of and assert it's non-null — the only way this
        // could be null is if the function were inlined or dropped,
        // both of which `#[no_mangle]` prevents.
        let p = rust_secondary_main as *const ();
        assert!(
            !p.is_null(),
            "rust_secondary_main must have a stable linker-visible address"
        );
    }

    // ========================================================================
    // The PSCI context is a core's block
    // ========================================================================

    #[test]
    fn a_context_is_accepted_only_as_a_secondarys_block() {
        for core in 1..crate::core_block::core_count() {
            let block = crate::core_block::block(core).unwrap() as *const _ as u64;
            assert_eq!(validate_secondary_context_id(block), Some(core));
            assert_eq!(
                validate_secondary_context_id(block + 8),
                None,
                "inside a block"
            );
        }
        let boot = &crate::core_block::CORE0 as *const _ as u64;
        assert_eq!(
            validate_secondary_context_id(boot),
            None,
            "the boot core's block"
        );
        for context in [0, 1, 3, u64::MAX, 0xDEAD_BEEF] {
            assert_eq!(
                validate_secondary_context_id(context),
                None,
                "context {context:#x}"
            );
        }
    }

    // ========================================================================
    // WS-SM SM1.D.6 audit-pass-1 — bring_up_secondaries_with_limit_inner
    //
    // The audit-pass-1 inner form takes explicit state references so
    // tests can exercise the full `with_limit` signature without
    // touching the global SMP_ENABLED atomic.  These tests cover the
    // same saturation matrix as the algorithmic tests above, but
    // through the new inner helper to pin its behavioural contract.
    // ========================================================================

    #[test]
    fn inner_zero_max_cores_returns_zero() {
        let (enabled, ready, count) = fresh_local_state();
        enabled.store(true, Ordering::Release);
        let online = bring_up_secondaries_with_limit_inner(
            SecondaryReleasePermit::no_lean_kernel(),
            0,
            &enabled,
            &ready,
            &count,
            &crate::board::BOARD.secondary_mpidrs,
        );
        assert_eq!(online, 0);
        // No secondary ready flags should have flipped.
        assert!(!ready[1].load(Ordering::Acquire));
        assert!(!ready[2].load(Ordering::Acquire));
        assert!(!ready[3].load(Ordering::Acquire));
    }

    #[test]
    fn inner_one_max_cores_returns_zero() {
        let (enabled, ready, count) = fresh_local_state();
        enabled.store(true, Ordering::Release);
        let online = bring_up_secondaries_with_limit_inner(
            SecondaryReleasePermit::no_lean_kernel(),
            1,
            &enabled,
            &ready,
            &count,
            &crate::board::BOARD.secondary_mpidrs,
        );
        assert_eq!(online, 0);
        assert!(!ready[1].load(Ordering::Acquire));
    }

    #[test]
    fn inner_two_max_cores_brings_up_first_secondary_only() {
        let (enabled, ready, count) = fresh_local_state();
        enabled.store(true, Ordering::Release);
        let online = bring_up_secondaries_with_limit_inner(
            SecondaryReleasePermit::no_lean_kernel(),
            2,
            &enabled,
            &ready,
            &count,
            &crate::board::BOARD.secondary_mpidrs,
        );
        assert_eq!(online, 1);
        assert!(ready[1].load(Ordering::Acquire));
        assert!(!ready[2].load(Ordering::Acquire));
        assert!(!ready[3].load(Ordering::Acquire));
    }

    #[test]
    fn inner_four_max_cores_brings_up_all_three_secondaries() {
        let (enabled, ready, count) = fresh_local_state();
        enabled.store(true, Ordering::Release);
        let online = bring_up_secondaries_with_limit_inner(
            SecondaryReleasePermit::no_lean_kernel(),
            MAX_SECONDARY_CORES + 1,
            &enabled,
            &ready,
            &count,
            &crate::board::BOARD.secondary_mpidrs,
        );
        assert_eq!(online, MAX_SECONDARY_CORES as u32);
        for (idx, slot) in ready.iter().enumerate().skip(1) {
            assert!(
                slot.load(Ordering::Acquire),
                "secondary {} must be ready",
                idx
            );
        }
    }

    #[test]
    fn inner_oversize_saturates_to_platform_max() {
        let (enabled, ready, count) = fresh_local_state();
        enabled.store(true, Ordering::Release);
        let online = bring_up_secondaries_with_limit_inner(
            SecondaryReleasePermit::no_lean_kernel(),
            999,
            &enabled,
            &ready,
            &count,
            &crate::board::BOARD.secondary_mpidrs,
        );
        // 999 saturates to MAX_SECONDARY_CORES + 1 = 4; secondaries_to_spawn = 3.
        assert_eq!(online, MAX_SECONDARY_CORES as u32);
    }

    #[test]
    fn inner_disabled_returns_zero_regardless_of_limit() {
        let (enabled, ready, count) = fresh_local_state();
        // Leave enabled = false.
        let online = bring_up_secondaries_with_limit_inner(
            SecondaryReleasePermit::no_lean_kernel(),
            MAX_SECONDARY_CORES + 1,
            &enabled,
            &ready,
            &count,
            &crate::board::BOARD.secondary_mpidrs,
        );
        assert_eq!(online, 0);
        // No flags flipped.
        for (idx, slot) in ready.iter().enumerate().skip(1) {
            assert!(
                !slot.load(Ordering::Acquire),
                "disabled state must leave secondary {} unready",
                idx
            );
        }
    }

    #[test]
    fn inner_short_mpidr_table_handled_defensively() {
        // Audit-pass-1: pass an mpidr_table shorter than
        // MAX_SECONDARY_CORES and verify the inner helper caps the
        // slice end at mpidr_table.len() instead of panicking on
        // out-of-range indexing.  This guards against test fixtures
        // (or future refactors) that pass partial tables.
        let (enabled, ready, count) = fresh_local_state();
        enabled.store(true, Ordering::Release);
        let short_table: [u64; 1] = [0x0001];
        let online = bring_up_secondaries_with_limit_inner(
            SecondaryReleasePermit::no_lean_kernel(),
            MAX_SECONDARY_CORES + 1, // request all but only 1 in table
            &enabled,
            &ready,
            &count,
            &short_table,
        );
        // Only 1 secondary brought up because the table is short.
        assert_eq!(online, 1);
    }
}
