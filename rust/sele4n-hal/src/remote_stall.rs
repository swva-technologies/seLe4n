// SPDX-License-Identifier: GPL-3.0-or-later
//! The remote-core stall: a commit that changes what another core runs does
//! not return until that core has left the thread it was running **and saved
//! it**.
//!
//! seL4 stalls a remote core synchronously when an operation takes a thread
//! off it (`remoteTCBStall`: an IPI, then a wait until the remote core has
//! rescheduled), so the thread's registers are in its TCB, and it executes no
//! user instruction, once the operation has returned.  Here a commit may take
//! a thread off another core's current slot (a final delete's finalisation, a
//! suspend, an affinity change) while that core's hardware still runs it at
//! EL0.  Every committing entry therefore checks, after its commit, each other
//! core against the committed state (`Concurrency.stallChangedCores` on the
//! Lean side, [`stall_if_changed_in`] here), waits for any core it changed to
//! leave user mode, and records that it waits on that core's save; the core
//! then returns to EL0 only once each such core has completed a locked entry
//! after its own ([`await_remote_saves_in`], run by the user-exit gate).  That entry
//! saves the thread's live registers into its TCB
//! (`Architecture.saveVacatedFrameOnCore`), so the change returns only after
//! the remote save.
//!
//! ## The flags and the sequence numbers
//!
//! Per core, one `AtomicBool` each:
//!
//! - [`AT_USER`]: the core is at EL0, or between its user-exit gate and the
//!   `eret`.  Cleared first thing on every exception entry
//!   ([`note_kernel_entry`]), before anything that can block, and set by the
//!   exit gate ([`enter_user_in`]) on every return to EL0.
//! - [`STALL_REQUESTED`]: a commit on another core changed what this core
//!   runs since the decision its next return to EL0 carries.  Set by the
//!   initiator under the kernel-entry lock, cleared by this core's own next
//!   kernel entry under the same lock ([`clear_stall_request`]), whose
//!   decision then reads the committed state.
//!
//! Every locked entry takes the next number of one global sequence,
//! [`LOCKED_ENTRIES`], inside the kernel-entry lock, after its commit and
//! before the release ([`note_locked_entry_in`]); the lock orders the numbers
//! as it orders the entries.  Per core, three `AtomicU64`, so the record costs
//! three words a core and one in all, whatever the core count:
//!
//! - [`SERVED_AT`]: the number of the core's last locked entry, stored with
//!   `Release` after the commit, whose first stage is the save of the frame
//!   the core trapped with.
//! - [`REQUESTED_AT`]: the highest number of a locked entry that recorded a
//!   wait on the core's save.  Raised under the lock; never lowered.
//! - [`OWED_AT`]: the number of the core's own entry that recorded a wait on
//!   some other core's save, or `0` for none.  Written and read only by the
//!   core.
//!
//! An initiator whose entry `s` recorded a wait waits, outside the lock, for
//! every other core `t` with `REQUESTED_AT[t] ≥ s` to reach
//! `SERVED_AT[t] > s`: a locked entry of `t` after its own.  It does not
//! record which targets were its own, so it also waits on a core an entry
//! after `s` requested — which that request's initiator waits on too, and
//! which `t` serves — and never on one only an entry before `s` requested.
//! Two initiators that request one target are ordered by the lock and both end
//! on its first entry after the later of the two; a target that is itself
//! waiting serves its own request first ([`await_remote_saves_in`]); 64 bits
//! of entries do not wrap in the life of a machine.
//!
//! ## Why the leave is sound
//!
//! The initiator holds the kernel-entry lock, so the committed state it
//! compares against is the one every later decision on the target reads.  It
//! stores the request and then loads the target's user flag; the target's
//! exit gate stores its user flag and then loads the request.  All four are
//! `SeqCst`, so at least one side sees the other's store (the store-buffering
//! litmus test):
//!
//! - the initiator sees the target at user: it pokes the target with the
//!   `.reschedule` SGI and waits until the flag clears, which the target's
//!   next exception entry does before anything else;
//! - the target's gate sees the request: it does not return to EL0 but takes
//!   the reschedule first, under the lock, so its next return carries a
//!   decision made on the committed state.
//!
//! Either way the target runs none of the thread the commit took off it
//! once the initiator's entry has returned.
//!
//! ## Why the save is sound
//!
//! The target's served number moves only inside its locked entries, and every
//! entry of the target after the initiator's takes a higher number than the
//! initiator's, so the first served number past the initiator's is the
//! target's first locked entry after the commit.  That entry
//! decides on the committed state, in which the thread is no longer current
//! there and is recorded as the target's resident thread
//! (`MachineState.residentOnCore`).  Every way the target reaches that entry
//! hands it the thread's frame: an exception from EL0 (the poke, or its own
//! trap), or the exit gate's refusal, which runs the reschedule with the frame
//! it was about to resume — the thread's restore target, its saved context.
//! The entry's first stage saves that frame into the resident thread's TCB.
//! So once the served number has passed the initiator's, the thread's
//! registers are in its TCB: the target's `Release` store follows the save,
//! and the waiter's `Acquire` load sees it.  The wait runs **outside** the lock, after the initiator's entry
//! has returned in full, so each entry stays one atomic transition: no other
//! core's commit interleaves with the initiator's post-commit steps (the
//! shootdown, the FP/SIMD release, the restore, the HAL record), which read
//! values the commit produced.
//!
//! ## Why it cannot deadlock
//!
//! The target clears its user flag before it takes any lock, so a target
//! spinning on the kernel-entry lock the initiator holds is not at user and
//! is not waited on under the lock.  The save wait holds no lock, so the
//! target's entry can take it.  Two cores that each took the other's thread
//! wait on each other's saves, and each serves its own request while it
//! waits: a set [`STALL_REQUESTED`] makes the waiter run its own reschedule
//! entry, which raises its served number and ends the other's wait — seL4's lock
//! spin, which serves the stall IPI, in this kernel's terms.  The waiter also
//! discharges its shootdown obligation each poll, as a lock spinner does.
//! Every wait is bounded; exhausting [`STALL_WAIT_FUEL`] means the target is
//! wedged and the system halts fail-closed, as a wedged shootdown or
//! kernel-entry lock does.
//!
//! ## The rule this binds
//!
//! An invocation that reads or writes another thread's registers stalls the
//! core holding it **before** its step, under the same hold of the lock
//! ([`stall_and_capture_in`], WS-SX SX74.1), and the step's first stage runs
//! that core's save on the captured frame
//! (`Architecture.StalledFrameSave`): the thread leaves the core and its
//! registers are in its TCB before the operation reads them, as seL4's
//! `remoteTCBStall` heads `decodeTCBInvocation`.  The core's save is
//! still waited on after the commit, as for any core a commit vacated.  An
//! invocation that touches no registers needs no stall: every remote
//! deschedule already goes through the vacate, the residency record and this
//! stall.

use crate::core_block::CoreTable;
#[cfg(not(loom))]
use crate::core_block::PerCore;
#[cfg(not(loom))]
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};
#[cfg(loom)]
use loom::sync::atomic::{AtomicBool, AtomicU64, Ordering};

/// A fixed table of flags, one per core, the shape the tests and the loom
/// models hand the testable forms in place of the block fields.
pub type CoreFlags = [AtomicBool; crate::core_block::FIXED_CORES];

/// A fixed table of words, one per core, likewise.
pub type CoreWords = [AtomicU64; crate::core_block::FIXED_CORES];

/// **A core's stall state**, a field of its block.
#[cfg(not(loom))]
pub struct CoreState {
    at_user: AtomicBool,
    stall_requested: AtomicBool,
    frame_kind: AtomicU64,
    served_at: AtomicU64,
    requested_at: AtomicU64,
    owed_at: AtomicU64,
}

#[cfg(not(loom))]
impl CoreState {
    /// At no user mode, nothing requested, published, served or owed.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            at_user: AtomicBool::new(false),
            stall_requested: AtomicBool::new(false),
            frame_kind: AtomicU64::new(FRAME_KIND_NONE),
            served_at: AtomicU64::new(0),
            requested_at: AtomicU64::new(0),
            owed_at: AtomicU64::new(0),
        }
    }
}

#[cfg(not(loom))]
impl Default for CoreState {
    fn default() -> Self {
        Self::new()
    }
}

/// Per core: the core is at EL0, or past its user-exit gate on the way there.
#[cfg(not(loom))]
pub static AT_USER: PerCore<AtomicBool> = PerCore::new(|b| &b.stall.at_user);

/// Per core: a commit on another core changed what the core runs since the
/// decision its next return to EL0 carries.
#[cfg(not(loom))]
pub static STALL_REQUESTED: PerCore<AtomicBool> = PerCore::new(|b| &b.stall.stall_requested);

/// The number of the last locked entry, every core's.
#[cfg(not(loom))]
pub static LOCKED_ENTRIES: AtomicU64 = AtomicU64::new(0);

/// Per core: the number of its last locked entry.
#[cfg(not(loom))]
pub static SERVED_AT: PerCore<AtomicU64> = PerCore::new(|b| &b.stall.served_at);

/// Per core: the highest number of an entry that recorded a wait on its save.
#[cfg(not(loom))]
pub static REQUESTED_AT: PerCore<AtomicU64> = PerCore::new(|b| &b.stall.requested_at);

/// Per core: the number of its own entry that recorded a wait, or `0`.
#[cfg(not(loom))]
pub static OWED_AT: PerCore<AtomicU64> = PerCore::new(|b| &b.stall.owed_at);

/// **The words the save record reads and writes**: the global entry number
/// and the three per-core tables.
pub struct SaveWords<'a, T: CoreTable<AtomicU64> + ?Sized> {
    /// The number of the last locked entry.
    pub locked: &'a AtomicU64,
    /// Per core, the number of its last locked entry.
    pub served_at: &'a T,
    /// Per core, the highest number of an entry that recorded a wait on it.
    pub requested_at: &'a T,
    /// Per core, the number of its own entry that recorded a wait, or `0`.
    pub owed_at: &'a T,
}

impl<T: CoreTable<AtomicU64> + ?Sized> Clone for SaveWords<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T: CoreTable<AtomicU64> + ?Sized> Copy for SaveWords<'_, T> {}

/// The kernel's save record.
#[cfg(not(loom))]
#[must_use]
pub fn save_words() -> SaveWords<'static, PerCore<AtomicU64>> {
    SaveWords {
        locked: &LOCKED_ENTRIES,
        served_at: &SERVED_AT,
        requested_at: &REQUESTED_AT,
        owed_at: &OWED_AT,
    }
}

/// Per core: what the frame it has published holds (WS-SX SX74.1): one of
/// the `FRAME_KIND_*` constants.  Written only by the core itself, before it
/// publishes the frame and before it leaves user mode, and read by an
/// initiator that has seen it leave ([`stall_and_capture_in`]).  A fixed
/// table, the shape the tests hand the testable forms.
pub type FrameKinds = CoreWords;

/// No frame published, or none captured.
pub const FRAME_KIND_NONE: u64 = 0;
/// A frame taken by an exception other than a syscall.
pub const FRAME_KIND_EXCEPTION: u64 = 1;
/// A frame taken by a syscall: the thread re-issues it if the frame is saved
/// by another core's stall (`Architecture.StalledFrameSave.stalledContext`).
pub const FRAME_KIND_SYSCALL: u64 = 2;
/// The frame the core's last restore installed and it has not yet resumed:
/// the thread's saved context, word for word.
pub const FRAME_KIND_RESTORED: u64 = 3;

/// Per core: what its published frame holds.
#[cfg(not(loom))]
pub static FRAME_KIND: PerCore<AtomicU64> = PerCore::new(|b| &b.stall.frame_kind);

// The loom build's globals: loom's atomics are not `const`-constructible, so
// the statics above do not compile under `--cfg loom`.  The loom models use their own arrays; these only keep the
// crate's other users of the globals compiling.
/// The kernel's save record (loom build).
#[cfg(loom)]
#[must_use]
pub fn save_words() -> SaveWords<'static, CoreWords> {
    SaveWords {
        locked: &LOCKED_ENTRIES,
        served_at: &SERVED_AT,
        requested_at: &REQUESTED_AT,
        owed_at: &OWED_AT,
    }
}

#[cfg(loom)]
loom::lazy_static! {
    pub static ref AT_USER: CoreFlags = core::array::from_fn(|_| AtomicBool::new(false));
    pub static ref STALL_REQUESTED: CoreFlags = core::array::from_fn(|_| AtomicBool::new(false));
    pub static ref LOCKED_ENTRIES: AtomicU64 = AtomicU64::new(0);
    pub static ref SERVED_AT: CoreWords = core::array::from_fn(|_| AtomicU64::new(0));
    pub static ref REQUESTED_AT: CoreWords = core::array::from_fn(|_| AtomicU64::new(0));
    pub static ref OWED_AT: CoreWords = core::array::from_fn(|_| AtomicU64::new(0));
    pub static ref FRAME_KIND: FrameKinds = core::array::from_fn(|_| AtomicU64::new(0));
}

// Each loom global reads as the per-core table it dereferences to, so the
// callers that hand a global to a `CoreTable` function compile unchanged.
#[cfg(loom)]
macro_rules! loom_core_table {
    ($($global:ident: $item:ty),* $(,)?) => {$(
        impl CoreTable<$item> for $global {
            #[inline]
            fn get(&self, core: usize) -> Option<&$item> {
                <[$item]>::get(&**self, core)
            }
            #[inline]
            fn len(&self) -> usize {
                <[$item]>::len(&**self)
            }
        }
    )*};
}
#[cfg(loom)]
loom_core_table!(
    AT_USER: AtomicBool,
    STALL_REQUESTED: AtomicBool,
    SERVED_AT: AtomicU64,
    REQUESTED_AT: AtomicU64,
    OWED_AT: AtomicU64,
    FRAME_KIND: AtomicU64,
);

/// One poll of a wait: a spin hint, or a yield to loom's scheduler.
#[inline]
fn relax() {
    #[cfg(not(loom))]
    core::hint::spin_loop();
    #[cfg(loom)]
    loom::thread::yield_now();
}

/// Poll budget for the initiator's wait.  A target at EL0 takes the
/// `.reschedule` SGI within interrupt latency; a target that has not entered
/// the kernel after this many polls is wedged.
pub const STALL_WAIT_FUEL: u64 = 100_000_000;

/// What [`stall_if_changed_in`] found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StallOutcome {
    /// The committed state runs on the target what the target last decided
    /// to run, so nothing it runs was taken off it.
    Unchanged,
    /// The target was not at user: its next return to EL0 takes the
    /// reschedule first, or its in-progress kernel entry decides on the
    /// committed state.
    NotAtUser,
    /// The target was at user, was poked, and has since entered the kernel.
    Left,
    /// The target did not enter the kernel within the poll budget.
    TimedOut,
}

/// The core's exception entry (testable form): it is no longer at user.
#[inline]
pub fn note_kernel_entry_in(at_user: &(impl CoreTable<AtomicBool> + ?Sized), core: usize) {
    if let Some(flag) = at_user.get(core) {
        flag.store(false, Ordering::SeqCst);
    }
}

/// The executing core's exception entry: called first thing by every
/// handler an exception from EL0 reaches, before anything that can block.
#[inline]
pub fn note_kernel_entry() {
    note_kernel_entry_in(
        &AT_USER,
        crate::per_cpu::current_core_id_from_tpidr() as usize,
    );
}

/// The core's kernel entry under the kernel-entry lock (testable form): its
/// decision now reads the committed state, so a pending request is met.
#[inline]
pub fn clear_stall_request_in(requested: &(impl CoreTable<AtomicBool> + ?Sized), core: usize) {
    if let Some(flag) = requested.get(core) {
        flag.store(false, Ordering::SeqCst);
    }
}

/// [`clear_stall_request_in`] on the global flags, called by
/// [`crate::kernel_entry::with_kernel_entry`] once it holds the lock.
#[inline]
pub fn clear_stall_request(core: usize) {
    clear_stall_request_in(&STALL_REQUESTED, core);
}

/// The core's user-exit gate (testable form): mark the core at user, then
/// report whether it may return to EL0.  `false` means a commit on another
/// core changed what it runs: the flag is cleared again and the caller must
/// take the reschedule before it returns.
#[must_use]
pub fn enter_user_in(
    at_user: &(impl CoreTable<AtomicBool> + ?Sized),
    requested: &(impl CoreTable<AtomicBool> + ?Sized),
    core: usize,
) -> bool {
    let (Some(user), Some(request)) = (at_user.get(core), requested.get(core)) else {
        return true;
    };
    user.store(true, Ordering::SeqCst);
    if request.load(Ordering::SeqCst) {
        user.store(false, Ordering::SeqCst);
        false
    } else {
        true
    }
}

/// [`enter_user_in`] on the global flags.
#[must_use]
pub fn enter_user(core: usize) -> bool {
    enter_user_in(&AT_USER, &STALL_REQUESTED, core)
}

/// The initiator's check of one target (testable form).  `changed` is
/// whether the committed state runs on `target` something other than what
/// `target` last decided to run; `poke` sends `target` the `.reschedule` SGI.
pub fn stall_if_changed_in(
    at_user: &(impl CoreTable<AtomicBool> + ?Sized),
    requested: &(impl CoreTable<AtomicBool> + ?Sized),
    target: usize,
    changed: bool,
    fuel: u64,
    mut poke: impl FnMut(usize),
) -> StallOutcome {
    if !changed {
        return StallOutcome::Unchanged;
    }
    let (Some(user), Some(request)) = (at_user.get(target), requested.get(target)) else {
        return StallOutcome::Unchanged;
    };
    request.store(true, Ordering::SeqCst);
    if !user.load(Ordering::SeqCst) {
        return StallOutcome::NotAtUser;
    }
    poke(target);
    crate::kernel_entry::cross_core_wait(|| {
        let mut remaining = fuel;
        while user.load(Ordering::SeqCst) {
            if remaining == 0 {
                return StallOutcome::TimedOut;
            }
            remaining -= 1;
            relax();
        }
        StallOutcome::Left
    })
}

/// A recorded current-thread id (`ffi::NO_CURRENT_THREAD` for none) as the
/// Lean thread link word: `0` for none, the thread's id otherwise.  No thread
/// has the reserved id `0`, so the two never alias.
#[must_use]
pub const fn recorded_code(recorded: u64) -> u64 {
    if recorded == crate::ffi::NO_CURRENT_THREAD {
        0
    } else {
        recorded
    }
}

/// The core's locked entry has committed (testable form): take the next
/// entry number and publish it as the core's served number.  Called inside
/// the kernel-entry lock, after the entry's commit — whose first stage saved
/// the frame the core trapped with — and before the release, so the lock
/// orders the numbers as it orders the entries.
#[inline]
pub fn note_locked_entry_in<T: CoreTable<AtomicU64> + ?Sized>(
    words: SaveWords<'_, T>,
    core: usize,
) {
    let Some(served) = words.served_at.get(core) else {
        return;
    };
    let number = words.locked.load(Ordering::Relaxed).wrapping_add(1);
    words.locked.store(number, Ordering::Relaxed);
    served.store(number, Ordering::Release);
}

/// [`note_locked_entry_in`] on the kernel's record, called by
/// [`crate::kernel_entry::with_kernel_entry`] before it releases the lock.
#[inline]
pub fn note_locked_entry(core: usize) {
    note_locked_entry_in(save_words(), core);
}

/// The initiator owes a wait on `target`'s save (testable form).  Called
/// under the kernel-entry lock, after a stall found the target changed: the
/// initiator's entry will take the next number, `s`, at its release; the
/// target is marked requested at `s` at least, and the initiator owes the
/// wait for entry `s`.
pub fn record_pending_save_in<T: CoreTable<AtomicU64> + ?Sized>(
    words: SaveWords<'_, T>,
    initiator: usize,
    target: usize,
) {
    let (Some(owed), Some(requested)) =
        (words.owed_at.get(initiator), words.requested_at.get(target))
    else {
        return;
    };
    let number = words.locked.load(Ordering::Relaxed).wrapping_add(1);
    if requested.load(Ordering::Relaxed) < number {
        requested.store(number, Ordering::Relaxed);
    }
    owed.store(number, Ordering::Relaxed);
}

/// [`record_pending_save_in`] on the kernel's record.
pub fn record_pending_save(initiator: usize, target: usize) {
    record_pending_save_in(save_words(), initiator, target);
}

/// What [`await_remote_saves_in`] found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SaveWait {
    /// The core owed no save wait.
    NoneOwed,
    /// Every core requested at or after the core's entry has completed a
    /// locked entry since, and so has saved the thread a commit took off it.
    Saved,
    /// A target completed no locked entry within the poll budget.
    TimedOut,
}

/// Whether every core other than `core` that an entry numbered `owed` or
/// later requested has served an entry after `owed`.
fn saves_met<T: CoreTable<AtomicU64> + ?Sized>(
    words: SaveWords<'_, T>,
    core: usize,
    owed: u64,
) -> bool {
    (0..words.requested_at.len()).all(|target| {
        target == core
            || match (words.requested_at.get(target), words.served_at.get(target)) {
                (Some(requested), Some(served)) => {
                    requested.load(Ordering::Relaxed) < owed
                        || served.load(Ordering::Acquire) > owed
                }
                _ => true,
            }
    })
}

/// The initiator's wait for the saves it owes (testable form), run outside
/// the kernel-entry lock before the core returns to EL0 or its idle loop.
/// While it waits it serves its own stall request (`serve_request`: run this
/// core's reschedule entry, which raises its served number) and its shootdown
/// obligation (`serve_round`), so two cores waiting on each other, or a holder
/// waiting on this core's acknowledgment, cannot deadlock.
pub fn await_remote_saves_in<T: CoreTable<AtomicU64> + ?Sized>(
    words: SaveWords<'_, T>,
    requested: &(impl CoreTable<AtomicBool> + ?Sized),
    core: usize,
    fuel: u64,
    mut serve_request: impl FnMut(usize),
    mut serve_round: impl FnMut(usize) -> bool,
) -> SaveWait {
    let Some(owed_word) = words.owed_at.get(core) else {
        return SaveWait::NoneOwed;
    };
    if owed_word.load(Ordering::Relaxed) == 0 {
        return SaveWait::NoneOwed;
    }
    crate::kernel_entry::cross_core_wait(|| {
        let mut remaining = fuel;
        loop {
            // The core's own request first: another core may be waiting on this
            // core's save, and this core's own request is the entry it waits
            // for, so it is served before the wait can end.
            if requested
                .get(core)
                .is_some_and(|r| r.load(Ordering::SeqCst))
            {
                serve_request(core);
            }
            // Read what the core owes after serving: the entry `serve_request`
            // ran may itself have recorded a newer wait (PR #1325 review), and a
            // wait checked against the older number would let a target that
            // served between the two end it, and the clear below discard it.
            let owed = owed_word.load(Ordering::Relaxed);
            if saves_met(words, core, owed)
                && owed_word
                    .compare_exchange(owed, 0, Ordering::Relaxed, Ordering::Relaxed)
                    .is_ok()
            {
                return SaveWait::Saved;
            }
            if remaining == 0 {
                return SaveWait::TimedOut;
            }
            remaining -= 1;
            let _served = serve_round(core);
            relax();
        }
    })
}

/// Record what core `core`'s frame holds (testable form).  The core calls it
/// before it publishes the frame, so an initiator that sees the frame
/// published reads the kind that goes with it.
#[inline]
pub fn note_frame_kind_in(kinds: &(impl CoreTable<AtomicU64> + ?Sized), core: usize, kind: u64) {
    if let Some(k) = kinds.get(core) {
        k.store(kind, Ordering::Relaxed);
    }
}

/// **What an exit gate's frame holds** (PR #1318 review): the kind the entry
/// recorded, unless a restore replaced the frame (which recorded
/// [`FRAME_KIND_RESTORED`] itself) — save a syscall's, which has completed by
/// the gate, so a stall that captures it saves the registers it resumes with
/// rather than re-issuing the call.  An exception's frame stays one: an
/// interrupt a handler answered without entering the Lean kernel (a spurious
/// line, a shootdown that evicts nothing) left the thread's saved context
/// untouched, so the frame is the only copy of its registers and a capture
/// must save it.  Marking every gate's frame restored skipped that save.
pub fn settle_frame_kind_for_exit_in(kinds: &(impl CoreTable<AtomicU64> + ?Sized), core: usize) {
    if let Some(k) = kinds.get(core) {
        if k.load(Ordering::Relaxed) == FRAME_KIND_SYSCALL {
            k.store(FRAME_KIND_EXCEPTION, Ordering::Relaxed);
        }
    }
}

/// [`settle_frame_kind_for_exit_in`] for the executing core.
#[inline]
pub fn settle_frame_kind_for_exit() {
    settle_frame_kind_for_exit_in(
        &FRAME_KIND,
        crate::per_cpu::current_core_id_from_tpidr() as usize,
    );
}

/// [`note_frame_kind_in`] for the executing core.
#[inline]
pub fn note_frame_kind(kind: u64) {
    note_frame_kind_in(
        &FRAME_KIND,
        crate::per_cpu::current_core_id_from_tpidr() as usize,
        kind,
    );
}

/// What [`stall_and_capture_in`] found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Capture {
    /// The target's frame is published and stays put while the initiator
    /// holds the kernel-entry lock; the word is its `FRAME_KIND_*`.
    Frame(u64),
    /// No frame was published within the poll budget, or the target is out
    /// of range: nothing is captured and the operation refuses fail-closed.
    Nothing,
    /// The target did not leave user mode within the poll budget.
    TimedOut,
}

/// **WS-SX SX74.1: stall `target` and capture its frame** (seL4's
/// `remoteTCBStall` at the head of `decodeTCBInvocation`), under the
/// kernel-entry lock and before the syscall step, the testable form.
///
/// The leave is [`stall_if_changed_in`]'s: the request is stored and a target
/// at user is poked and waited on.  Every exception entry records its frame's
/// kind and publishes the frame before it leaves user mode
/// ([`note_kernel_entry_in`] comes last), and the exit gate publishes the frame
/// it is about to resume, its kind settled ([`settle_frame_kind_for_exit_in`]),
/// before it marks the core at user; so once the target is out of user mode its frame is published
/// (`published(target)`), or about to be by a gate the request turns back,
/// which this polls for.  The target then waits on the lock this core holds,
/// so its frame stays put until the release.
///
/// A target spinning on the lock is not at user and is not waited on; no IPI
/// needs answering, so the two cores cannot deadlock.
pub fn stall_and_capture_in(
    at_user: &(impl CoreTable<AtomicBool> + ?Sized),
    requested: &(impl CoreTable<AtomicBool> + ?Sized),
    kinds: &(impl CoreTable<AtomicU64> + ?Sized),
    target: usize,
    fuel: u64,
    poke: impl FnMut(usize),
    published: impl Fn(usize) -> bool,
) -> Capture {
    let Some(kind) = kinds.get(target) else {
        return Capture::Nothing;
    };
    match stall_if_changed_in(at_user, requested, target, true, fuel, poke) {
        StallOutcome::TimedOut => return Capture::TimedOut,
        StallOutcome::Unchanged => return Capture::Nothing,
        StallOutcome::NotAtUser | StallOutcome::Left => {}
    }
    let mut remaining = fuel;
    while !published(target) {
        if remaining == 0 {
            return Capture::Nothing;
        }
        remaining -= 1;
        relax();
    }
    Capture::Frame(kind.load(Ordering::Relaxed))
}

#[cfg(all(test, not(loom)))]
mod tests {
    extern crate std;

    use super::*;

    const STALL_CORES: usize = crate::core_block::FIXED_CORES;

    fn flags() -> CoreFlags {
        [const { AtomicBool::new(false) }; STALL_CORES]
    }

    fn kinds() -> FrameKinds {
        [const { AtomicU64::new(FRAME_KIND_NONE) }; STALL_CORES]
    }

    #[test]
    fn capture_reads_the_kind_of_a_target_spinning_on_the_lock() {
        // The target took a syscall, published its frame and left user mode,
        // and waits on the lock: no poke, the kind is read.
        let (user, req, k) = (flags(), flags(), kinds());
        note_frame_kind_in(&k, 1, FRAME_KIND_SYSCALL);
        let mut poked = 0;
        let c = stall_and_capture_in(&user, &req, &k, 1, 10, |_| poked += 1, |_| true);
        assert_eq!(c, Capture::Frame(FRAME_KIND_SYSCALL));
        assert_eq!(poked, 0);
        assert!(req[1].load(Ordering::SeqCst), "the request is stored");
    }

    #[test]
    fn exit_settles_a_completed_syscall_and_keeps_every_other_kind() {
        // A syscall's frame at its exit gate is the completed call's: saved
        // as it is, never re-issued.  An exception's stays one (an interrupt
        // answered without the Lean kernel leaves the frame the only copy of
        // the registers), and a restore's stays restored.
        let k = kinds();
        for (entry, exit) in [
            (FRAME_KIND_SYSCALL, FRAME_KIND_EXCEPTION),
            (FRAME_KIND_EXCEPTION, FRAME_KIND_EXCEPTION),
            (FRAME_KIND_RESTORED, FRAME_KIND_RESTORED),
            (FRAME_KIND_NONE, FRAME_KIND_NONE),
        ] {
            note_frame_kind_in(&k, 2, entry);
            settle_frame_kind_for_exit_in(&k, 2);
            assert_eq!(k[2].load(Ordering::SeqCst), exit);
        }
        settle_frame_kind_for_exit_in(&k, STALL_CORES);
    }

    #[test]
    fn capture_waits_for_a_gate_to_publish() {
        // Out of user mode with nothing published yet (between a handler's
        // return and its exit gate): polled until the budget runs out.
        let (user, req, k) = (flags(), flags(), kinds());
        let c = stall_and_capture_in(&user, &req, &k, 1, 3, |_| {}, |_| false);
        assert_eq!(c, Capture::Nothing);
    }

    #[test]
    fn capture_times_out_on_a_wedged_target() {
        let (user, req, k) = (flags(), flags(), kinds());
        user[2].store(true, Ordering::SeqCst);
        let c = stall_and_capture_in(&user, &req, &k, 2, 3, |_| {}, |_| true);
        assert_eq!(c, Capture::TimedOut);
    }

    #[test]
    fn capture_refuses_a_core_past_the_last() {
        let (user, req, k) = (flags(), flags(), kinds());
        let c = stall_and_capture_in(&user, &req, &k, STALL_CORES, 3, |_| {}, |_| true);
        assert_eq!(c, Capture::Nothing);
    }

    #[test]
    fn an_unchanged_target_is_not_requested_or_poked() {
        let (user, req) = (flags(), flags());
        user[1].store(true, Ordering::SeqCst);
        let out = stall_if_changed_in(&user, &req, 1, false, 10, |_| panic!("poked"));
        assert_eq!(out, StallOutcome::Unchanged);
        assert!(!req[1].load(Ordering::SeqCst));
    }

    #[test]
    fn a_target_in_the_kernel_is_requested_not_waited_on() {
        let (user, req) = (flags(), flags());
        let out = stall_if_changed_in(&user, &req, 2, true, 10, |_| panic!("poked"));
        assert_eq!(out, StallOutcome::NotAtUser);
        // Its next return to EL0 takes the reschedule first.
        assert!(!enter_user_in(&user, &req, 2));
        assert!(!user[2].load(Ordering::SeqCst));
        // Its kernel entry under the lock meets the request.
        clear_stall_request_in(&req, 2);
        assert!(enter_user_in(&user, &req, 2));
    }

    #[test]
    fn a_target_at_user_is_poked_and_waited_until_it_enters() {
        let (user, req) = (flags(), flags());
        user[3].store(true, Ordering::SeqCst);
        let mut poked = 0;
        let out = stall_if_changed_in(&user, &req, 3, true, 10, |c| {
            poked += 1;
            // The SGI's exception entry.
            note_kernel_entry_in(&user, c);
        });
        assert_eq!((out, poked), (StallOutcome::Left, 1));
    }

    #[test]
    fn a_target_that_never_enters_times_out() {
        let (user, req) = (flags(), flags());
        user[1].store(true, Ordering::SeqCst);
        let out = stall_if_changed_in(&user, &req, 1, true, 5, |_| {});
        assert_eq!(out, StallOutcome::TimedOut);
    }

    /// The store-buffering race between the initiator and the target's exit
    /// gate: on every interleaving either the initiator waits for the target
    /// or the target's gate refuses the return.
    #[test]
    fn the_initiator_or_the_gate_always_sees_the_other() {
        for _ in 0..2_000 {
            let user = std::sync::Arc::new(flags());
            let req = std::sync::Arc::new(flags());
            let (u2, r2) = (user.clone(), req.clone());
            let gate = std::thread::spawn(move || enter_user_in(&*u2, &*r2, 1));
            let out = stall_if_changed_in(&*user, &*req, 1, true, u64::MAX, |c| {
                note_kernel_entry_in(&*user, c);
            });
            let returned_to_user = gate.join().unwrap();
            assert!(
                !(returned_to_user && out == StallOutcome::NotAtUser),
                "the target returned to user and the initiator did not wait"
            );
        }
    }

    /// A fresh save record: the entry number and the three tables.
    struct Record {
        locked: AtomicU64,
        served: CoreWords,
        requested: CoreWords,
        owed: CoreWords,
    }

    fn record() -> Record {
        Record {
            locked: AtomicU64::new(0),
            served: [const { AtomicU64::new(0) }; STALL_CORES],
            requested: [const { AtomicU64::new(0) }; STALL_CORES],
            owed: [const { AtomicU64::new(0) }; STALL_CORES],
        }
    }

    impl Record {
        fn words(&self) -> SaveWords<'_, CoreWords> {
            SaveWords {
                locked: &self.locked,
                served_at: &self.served,
                requested_at: &self.requested,
                owed_at: &self.owed,
            }
        }
    }

    #[test]
    fn a_locked_entry_takes_the_next_number_and_serves_only_itself() {
        let r = record();
        note_locked_entry_in(r.words(), 2);
        note_locked_entry_in(r.words(), 1);
        note_locked_entry_in(r.words(), 2);
        assert_eq!(r.locked.load(Ordering::SeqCst), 3);
        assert_eq!(r.served[2].load(Ordering::SeqCst), 3);
        assert_eq!(r.served[1].load(Ordering::SeqCst), 2);
        assert_eq!(r.served[0].load(Ordering::SeqCst), 0);
        // An out-of-range core takes no number.
        note_locked_entry_in(r.words(), STALL_CORES);
        assert_eq!(r.locked.load(Ordering::SeqCst), 3);
    }

    #[test]
    fn a_core_that_owes_nothing_does_not_wait() {
        let (r, req) = (record(), flags());
        let out = await_remote_saves_in(r.words(), &req, 0, 0, |_| panic!("served"), |_| false);
        assert_eq!(out, SaveWait::NoneOwed);
    }

    #[test]
    fn entries_before_the_commit_do_not_end_the_wait() {
        let (r, req) = (record(), flags());
        // The target completed entries before the commit: they saved nothing
        // the commit took off it, and do not end the wait.
        note_locked_entry_in(r.words(), 1);
        note_locked_entry_in(r.words(), 1);
        // Core 0's entry, number 3, records the wait.
        record_pending_save_in(r.words(), 0, 1);
        assert_eq!(r.owed[0].load(Ordering::SeqCst), 3);
        assert_eq!(r.requested[1].load(Ordering::SeqCst), 3);
        note_locked_entry_in(r.words(), 0);
        let out = await_remote_saves_in(r.words(), &req, 0, 4, |_| {}, |_| false);
        assert_eq!(out, SaveWait::TimedOut);
        // The target's next locked entry is the save.
        note_locked_entry_in(r.words(), 1);
        let out = await_remote_saves_in(r.words(), &req, 0, 0, |_| {}, |_| false);
        assert_eq!(out, SaveWait::Saved);
        // The wait is discharged once.
        assert_eq!(r.owed[0].load(Ordering::SeqCst), 0);
        let out = await_remote_saves_in(r.words(), &req, 0, 0, |_| {}, |_| false);
        assert_eq!(out, SaveWait::NoneOwed);
    }

    #[test]
    fn the_wait_ends_only_when_every_target_has_saved() {
        let (r, req) = (record(), flags());
        record_pending_save_in(r.words(), 0, 1);
        record_pending_save_in(r.words(), 0, 3);
        note_locked_entry_in(r.words(), 0);
        note_locked_entry_in(r.words(), 1);
        let out = await_remote_saves_in(r.words(), &req, 0, 3, |_| {}, |_| false);
        assert_eq!(out, SaveWait::TimedOut);
        note_locked_entry_in(r.words(), 3);
        let out = await_remote_saves_in(r.words(), &req, 0, 0, |_| {}, |_| false);
        assert_eq!(out, SaveWait::Saved);
    }

    /// A wait recorded by the entry the core runs while it waits replaces the
    /// one it began with, and only a save after the newer entry ends it
    /// (PR #1325 review): checking the first number, then clearing the word,
    /// dropped the newer wait.
    #[test]
    fn a_wait_recorded_while_serving_is_kept() {
        let (r, req) = (record(), flags());
        record_pending_save_in(r.words(), 0, 1);
        note_locked_entry_in(r.words(), 0); // entry 1: core 0 owes a save at 1
        req[0].store(true, Ordering::SeqCst);
        let mut served = false;
        let out = await_remote_saves_in(
            r.words(),
            &req,
            0,
            3,
            |core| {
                if !served {
                    served = true;
                    // The target saves (entry 2), then core 0's own reschedule
                    // entry (3) takes another thread off it and owes a save at 3.
                    note_locked_entry_in(r.words(), 1);
                    record_pending_save_in(r.words(), core, 1);
                    note_locked_entry_in(r.words(), core);
                }
            },
            |_| false,
        );
        assert_eq!(out, SaveWait::TimedOut);
        assert_eq!(r.owed[0].load(Ordering::SeqCst), 3);
        note_locked_entry_in(r.words(), 1); // entry 4: the newer save
        let out = await_remote_saves_in(r.words(), &req, 0, 0, |_| {}, |_| false);
        assert_eq!(out, SaveWait::Saved);
        assert_eq!(r.owed[0].load(Ordering::SeqCst), 0);
    }

    /// Two initiators that request one target: the lock orders them, and the
    /// target's first entry after the later one ends both waits.  The earlier
    /// initiator also waits on a target only a later entry requested, which
    /// is served all the same; it never waits on one only an earlier entry
    /// requested.
    #[test]
    fn two_requesters_of_one_target_end_on_its_next_entry() {
        let (r, req) = (record(), flags());
        record_pending_save_in(r.words(), 0, 2);
        note_locked_entry_in(r.words(), 0); // entry 1
        record_pending_save_in(r.words(), 1, 2);
        note_locked_entry_in(r.words(), 1); // entry 2
        assert_eq!(r.requested[2].load(Ordering::SeqCst), 2);
        for core in [0, 1] {
            let out = await_remote_saves_in(r.words(), &req, core, 2, |_| {}, |_| false);
            assert_eq!(out, SaveWait::TimedOut);
        }
        note_locked_entry_in(r.words(), 2); // entry 3: the target's save
        for core in [0, 1] {
            let out = await_remote_saves_in(r.words(), &req, core, 0, |_| {}, |_| false);
            assert_eq!(out, SaveWait::Saved);
        }
        // A core requested only before an initiator's entry is not waited on.
        record_pending_save_in(r.words(), 3, 1);
        note_locked_entry_in(r.words(), 3); // entry 4: requests core 1 at 4
        note_locked_entry_in(r.words(), 1); // entry 5 serves it
        record_pending_save_in(r.words(), 0, 3);
        note_locked_entry_in(r.words(), 0); // entry 6 owes; core 1 was requested at 4
        note_locked_entry_in(r.words(), 3); // entry 7: core 3 saves
        let out = await_remote_saves_in(r.words(), &req, 0, 0, |_| {}, |_| false);
        assert_eq!(out, SaveWait::Saved);
    }

    /// A requested number past 2^63 still orders: the comparison is on the
    /// numbers, which grow by one an entry and never wrap in practice; the
    /// arithmetic itself wraps rather than trapping.
    #[test]
    fn numbers_near_the_top_still_order() {
        let (r, req) = (record(), flags());
        r.locked.store(u64::MAX - 3, Ordering::SeqCst);
        record_pending_save_in(r.words(), 0, 1);
        note_locked_entry_in(r.words(), 0);
        let out = await_remote_saves_in(r.words(), &req, 0, 1, |_| {}, |_| false);
        assert_eq!(out, SaveWait::TimedOut);
        note_locked_entry_in(r.words(), 1);
        let out = await_remote_saves_in(r.words(), &req, 0, 0, |_| {}, |_| false);
        assert_eq!(out, SaveWait::Saved);
    }

    #[test]
    fn the_waiter_serves_its_own_request_and_shootdown_obligation() {
        let (r, req) = (record(), flags());
        record_pending_save_in(r.words(), 0, 1);
        note_locked_entry_in(r.words(), 0);
        req[0].store(true, Ordering::SeqCst);
        let (mut served, mut rounds) = (0, 0);
        let out = await_remote_saves_in(
            r.words(),
            &req,
            0,
            8,
            |c| {
                served += 1;
                // This core's reschedule entry: it meets its request under
                // the lock and raises its own served number.
                clear_stall_request_in(&req, c);
                note_locked_entry_in(r.words(), c);
            },
            |_| {
                rounds += 1;
                // The target's entry runs while this core polls.
                note_locked_entry_in(r.words(), 1);
                false
            },
        );
        assert_eq!(out, SaveWait::Saved);
        assert_eq!((served, rounds), (1, 1));
        assert_eq!(r.served[0].load(Ordering::SeqCst), 2);
    }

    /// Two cores that each took the other's thread wait on each other's
    /// saves, outside the lock; each serves its own request, which is the
    /// entry the other waits on, so both finish.
    #[test]
    fn two_initiators_waiting_on_each_other_both_finish() {
        for _ in 0..500 {
            let r = std::sync::Arc::new(record());
            let req = std::sync::Arc::new(flags());
            // Each commit, under the lock, requested the other and recorded it.
            req[1].store(true, Ordering::SeqCst);
            record_pending_save_in(r.words(), 0, 1);
            note_locked_entry_in(r.words(), 0);
            req[0].store(true, Ordering::SeqCst);
            record_pending_save_in(r.words(), 1, 0);
            note_locked_entry_in(r.words(), 1);
            let lock = std::sync::Arc::new(std::sync::Mutex::new(()));
            let run = |core: usize| {
                let (r, req, lock) = (r.clone(), req.clone(), lock.clone());
                std::thread::spawn(move || {
                    await_remote_saves_in(
                        r.words(),
                        &*req,
                        core,
                        50_000_000,
                        |c| {
                            let _g = lock.lock().unwrap();
                            clear_stall_request_in(&*req, c);
                            note_locked_entry_in(r.words(), c);
                        },
                        |_| false,
                    )
                })
            };
            let (a, b) = (run(0), run(1));
            assert_eq!(a.join().unwrap(), SaveWait::Saved);
            assert_eq!(b.join().unwrap(), SaveWait::Saved);
        }
    }

    #[test]
    fn an_out_of_range_record_or_wait_is_inert() {
        let (r, req) = (record(), flags());
        record_pending_save_in(r.words(), STALL_CORES, 0);
        record_pending_save_in(r.words(), 0, STALL_CORES);
        assert!(r
            .owed
            .iter()
            .chain(&r.requested)
            .all(|s| s.load(Ordering::SeqCst) == 0));
        let out = await_remote_saves_in(r.words(), &req, STALL_CORES, 0, |_| {}, |_| false);
        assert_eq!(out, SaveWait::NoneOwed);
    }

    #[test]
    fn recorded_codes_match_the_lean_thread_codes() {
        assert_eq!(recorded_code(crate::ffi::NO_CURRENT_THREAD), 0);
        assert_eq!(recorded_code(1), 1);
        assert_eq!(recorded_code(41), 41);
    }
}

/// **The stall's loom model**: every interleaving of an initiator's commit,
/// its stall under the kernel-entry lock and its save wait outside it, against
/// the target's exception entry, its locked entry and its exit gate.  The
/// protocol functions are the deployed ones (`stall_if_changed_in`,
/// `record_pending_save_in`, `note_locked_entry_in`,
/// `await_remote_saves_in`, `enter_user_in`, `note_kernel_entry_in`) on loom's
/// atomics; the kernel-entry lock is a loom `Mutex` over a small kernel state
/// (current, resident and decided thread per core, and each thread's saved
/// register word).  Each model checks that no schedule deadlocks or times out
/// and that an initiator's wait ends only once the thread its commit took off
/// the target holds, in its TCB, the register word the thread trapped with.
#[cfg(loom)]
mod loom_model {
    extern crate std;

    use super::*;
    use loom::sync::{Arc, Condvar, Mutex};

    const STALL_CORES: usize = crate::core_block::FIXED_CORES;

    const NONE: usize = 0;
    const THREADS: usize = 4;
    /// Poll budget inside the model: loom yields at every poll, so a wait
    /// that needs more than this is a schedule that cannot progress.
    const FUEL: u64 = 64;

    struct Kernel {
        current: [usize; STALL_CORES],
        resident: [usize; STALL_CORES],
        decided: [usize; STALL_CORES],
        tcb: [u64; THREADS],
    }

    struct UserCores {
        poked: [bool; STALL_CORES],
        settled: u64,
    }

    struct Sim {
        at_user: CoreFlags,
        requested: CoreFlags,
        locked: AtomicU64,
        served: CoreWords,
        requested_at: CoreWords,
        owed: CoreWords,
        /// A core at EL0 runs user code until an exception: in the model it
        /// blocks until poked (the SGI) or until every core has settled, so
        /// the only spinning waits are the protocol's own.
        user: Mutex<UserCores>,
        wake: Condvar,
        live_at_trap: [AtomicU64; THREADS],
        kernel: Mutex<Kernel>,
    }

    impl Sim {
        /// The model's save record.
        fn saves(&self) -> SaveWords<'_, CoreWords> {
            SaveWords {
                locked: &self.locked,
                served_at: &self.served,
                requested_at: &self.requested_at,
                owed_at: &self.owed,
            }
        }

        /// Core `c` runs thread `c + 1` at EL0, decided and resident there.
        fn new(cores: usize) -> Self {
            let mut current = [NONE; STALL_CORES];
            for (c, slot) in current.iter_mut().enumerate().take(cores) {
                *slot = c + 1;
            }
            let sim = Sim {
                at_user: core::array::from_fn(|_| AtomicBool::new(false)),
                requested: core::array::from_fn(|_| AtomicBool::new(false)),
                locked: AtomicU64::new(0),
                served: core::array::from_fn(|_| AtomicU64::new(0)),
                requested_at: core::array::from_fn(|_| AtomicU64::new(0)),
                owed: core::array::from_fn(|_| AtomicU64::new(0)),
                user: Mutex::new(UserCores {
                    poked: [false; STALL_CORES],
                    settled: 0,
                }),
                wake: Condvar::new(),
                live_at_trap: core::array::from_fn(|_| AtomicU64::new(0)),
                kernel: Mutex::new(Kernel {
                    current,
                    resident: current,
                    decided: current,
                    tcb: [0; THREADS],
                }),
            };
            for flag in sim.at_user.iter().take(cores) {
                flag.store(true, Ordering::SeqCst);
            }
            sim
        }

        /// One locked entry of core `c`, handed the frame of thread
        /// `trapped.0` holding register word `trapped.1`.  A core that still
        /// runs a thread commits `victim` (takes the thread off that core);
        /// then the settle, the HAL record, the stall and the entry's number.  Answers
        /// what the core resumes.
        /// Answers the thread the core resumes and the core its commit
        /// stalled: the model's own record of the change, which the gate
        /// checks the save against without reading the HAL's record.
        fn locked_entry(
            &self,
            c: usize,
            trapped: (usize, u64),
            victim: Option<usize>,
        ) -> (usize, Option<usize>) {
            let mut k = self.kernel.lock().unwrap();
            clear_stall_request_in(&self.requested, c);
            // The save: the current thread's frame, or a vacated core's
            // resident's (`saveCapturedTrapFrame`).
            let (t, word) = trapped;
            if t != NONE && (k.current[c] == t || (k.current[c] == NONE && k.resident[c] == t)) {
                k.tcb[t] = word;
            }
            let mut stalled = None;
            if k.current[c] != NONE {
                if let Some(d) = victim {
                    k.current[d] = NONE;
                    stalled = Some(d);
                }
            }
            // The settle and the HAL record: this core resumes its current
            // thread, or its idle loop.
            k.resident[c] = k.current[c];
            k.decided[c] = k.current[c];
            if let Some(d) = stalled {
                let changed = k.decided[d] != k.current[d];
                let out =
                    stall_if_changed_in(&self.at_user, &self.requested, d, changed, FUEL, |x| {
                        self.user.lock().unwrap().poked[x] = true;
                        self.wake.notify_all();
                    });
                assert_ne!(
                    out,
                    StallOutcome::TimedOut,
                    "the target never left user mode"
                );
                if matches!(out, StallOutcome::NotAtUser | StallOutcome::Left) {
                    record_pending_save_in(self.saves(), c, d);
                }
            }
            note_locked_entry_in(self.saves(), c);
            (k.current[c], stalled)
        }

        /// Core `c`'s exit gate: the save wait, then the user flag.  Answers
        /// whether the core returned to EL0 (it resumes `resumes`, whose word
        /// is `word`).
        fn gate(&self, c: usize, mut resumes: usize, word: u64, stalled: Option<usize>) -> bool {
            let waited = await_remote_saves_in(
                self.saves(),
                &self.requested,
                c,
                FUEL,
                |c| {
                    resumes = self.locked_entry(c, (resumes, word), None).0;
                },
                |_| false,
            );
            assert_ne!(waited, SaveWait::TimedOut, "a save wait never ended");
            if let Some(d) = stalled {
                // The initiator proceeds only after the target saved: the
                // thread its commit took off `d` holds, in its TCB, the word
                // it trapped with.
                let t = d + 1;
                let k = self.kernel.lock().unwrap();
                assert_eq!(
                    k.tcb[t],
                    self.live_at_trap[t].load(Ordering::SeqCst),
                    "the initiator's wait ended before the target saved"
                );
            }
            loop {
                if resumes == NONE {
                    return false;
                }
                if enter_user_in(&self.at_user, &self.requested, c) {
                    return true;
                }
                resumes = self.locked_entry(c, (resumes, word), None).0;
            }
        }

        /// Core `c`, running thread `c + 1` at EL0: it issues one syscall that
        /// commits `victim`, then answers pokes until every core has settled.
        fn run(&self, c: usize, victim: Option<usize>, cores: u64) {
            let me = c + 1;
            let mut word = (me as u64) * 100;
            let mut first = true;
            loop {
                if !first {
                    // At EL0: run until poked, or until every core settles.
                    let mut u = self.user.lock().unwrap();
                    loop {
                        if u.poked[c] {
                            u.poked[c] = false;
                            break;
                        }
                        if u.settled == cores {
                            return;
                        }
                        u = self.wake.wait(u).unwrap();
                    }
                    drop(u);
                }
                // The thread ran on and traps: its live word is new.
                word += 1;
                self.live_at_trap[me].store(word, Ordering::SeqCst);
                note_kernel_entry_in(&self.at_user, c);
                let (resumes, stalled) =
                    self.locked_entry(c, (me, word), if first { victim } else { None });
                let back = self.gate(c, resumes, word, stalled);
                if first {
                    self.user.lock().unwrap().settled += 1;
                    self.wake.notify_all();
                    first = false;
                }
                if !back {
                    // Vacated: the core idles, holding nothing.
                    let k = self.kernel.lock().unwrap();
                    assert_eq!(k.resident[c], NONE);
                    return;
                }
            }
        }
    }

    fn spawn_cores(victims: &'static [Option<usize>], bound: Option<usize>) {
        let mut builder = loom::model::Builder::new();
        if bound.is_some() {
            builder.preemption_bound = bound;
        }
        builder.check(move || {
            let cores = victims.len();
            let sim = Arc::new(Sim::new(cores));
            let handles: std::vec::Vec<_> = (1..cores)
                .map(|c| {
                    let sim = sim.clone();
                    loom::thread::spawn(move || sim.run(c, victims[c], cores as u64))
                })
                .collect();
            sim.run(0, victims[0], cores as u64);
            for h in handles {
                h.join().unwrap();
            }
        });
    }

    /// One initiator takes the target's thread while the target runs it,
    /// traps on its own, or sits between its entry and its gate.
    #[test]
    fn the_initiator_returns_only_after_the_target_saved() {
        spawn_cores(&[Some(1), None], None);
    }

    /// Two initiators, each taking the other's thread: whichever commits
    /// second is vacated and commits nothing, and neither wait deadlocks.
    #[test]
    fn two_initiators_against_each_other_both_finish() {
        spawn_cores(&[Some(1), Some(0)], None);
    }

    /// Three cores, each the initiator against the next: a core can wait on
    /// a save while another waits on its own, and serves its own request to
    /// end that wait.  Bounded at three preemptions.
    #[test]
    fn three_cores_in_a_ring_of_stalls_all_finish() {
        spawn_cores(&[Some(1), Some(2), Some(0)], Some(3));
    }
}
