-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.KernelKept.Part3

/-! # Kernel steps that record no physical write, part 4

Continues `KernelKept/Part3.lean`; see `KernelKept/Part1.lean`. -/

namespace SeLe4n.Kernel.LedgerKept
open SeLe4n.Model SeLe4n.Kernel SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency (CoreId)

set_option maxHeartbeats 600000 in
@[simp] theorem completeYieldFrom_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.completeYieldFrom st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.completeYieldFrom; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem completeYieldFrom_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.completeYieldFrom st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.completeYieldFrom; ledger_pure

set_option maxHeartbeats 600000 in
theorem cspaceLookupSlot_physicalWrites {st st' : SystemState} {a0 r0}
    (h : SeLe4n.Kernel.cspaceLookupSlot a0 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.cspaceLookupSlot at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cspaceLookupSlot_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem cspaceLookupSlot_physicalWritesDrained {st st' : SystemState} {a0 r0}
    (h : SeLe4n.Kernel.cspaceLookupSlot a0 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.cspaceLookupSlot at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cspaceLookupSlot_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem cspaceCopy_physicalWrites {st st' : SystemState} {a0 a1 a2 r0}
    (h : SeLe4n.Kernel.cspaceCopy a0 a1 a2 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.cspaceCopy at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cspaceCopy_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem cspaceCopy_physicalWritesDrained {st st' : SystemState} {a0 a1 a2 r0}
    (h : SeLe4n.Kernel.cspaceCopy a0 a1 a2 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.cspaceCopy at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cspaceCopy_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem cspaceMint_physicalWrites {st st' : SystemState} {a0 a1 a2 a3 r0}
    (h : SeLe4n.Kernel.cspaceMint a0 a1 a2 a3 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.cspaceMint at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cspaceMint_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem cspaceMint_physicalWritesDrained {st st' : SystemState} {a0 a1 a2 a3 r0}
    (h : SeLe4n.Kernel.cspaceMint a0 a1 a2 a3 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.cspaceMint at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cspaceMint_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem cspaceMintWithCdt_physicalWrites {st st' : SystemState} {a0 a1 a2 a3 r0}
    (h : SeLe4n.Kernel.cspaceMintWithCdt a0 a1 a2 a3 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.cspaceMintWithCdt at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cspaceMintWithCdt_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem cspaceMintWithCdt_physicalWritesDrained {st st' : SystemState} {a0 a1 a2 a3 r0}
    (h : SeLe4n.Kernel.cspaceMintWithCdt a0 a1 a2 a3 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.cspaceMintWithCdt at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cspaceMintWithCdt_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem cspaceDeleteSlotCore_physicalWrites {st st' : SystemState} {a0 r0}
    (h : SeLe4n.Kernel.cspaceDeleteSlotCore a0 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.cspaceDeleteSlotCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cspaceDeleteSlotCore_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem cspaceDeleteSlotCore_physicalWritesDrained {st st' : SystemState} {a0 r0}
    (h : SeLe4n.Kernel.cspaceDeleteSlotCore a0 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.cspaceDeleteSlotCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cspaceDeleteSlotCore_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem authorizeDeclassificationOnCore_physicalWrites {st st' : SystemState} {a0 a1 a2 a3 a4 a5 a6 r0}
    (h : SeLe4n.Kernel.authorizeDeclassificationOnCore a0 a1 a2 a3 a4 a5 a6 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.authorizeDeclassificationOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (authorizeDeclassificationOnCore_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem authorizeDeclassificationOnCore_physicalWritesDrained {st st' : SystemState} {a0 a1 a2 a3 a4 a5 a6 r0}
    (h : SeLe4n.Kernel.authorizeDeclassificationOnCore a0 a1 a2 a3 a4 a5 a6 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.authorizeDeclassificationOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (authorizeDeclassificationOnCore_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem declassifyObjectFromCore_physicalWrites {st st' : SystemState} {a0 a1 a2 a3 r0}
    (h : SeLe4n.Kernel.declassifyObjectFromCore a0 a1 a2 a3 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.declassifyObjectFromCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (declassifyObjectFromCore_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem declassifyObjectFromCore_physicalWritesDrained {st st' : SystemState} {a0 a1 a2 a3 r0}
    (h : SeLe4n.Kernel.declassifyObjectFromCore a0 a1 a2 a3 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.declassifyObjectFromCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (declassifyObjectFromCore_physicalWritesDrained (by assumption)) ?_)

-- SKIP SeLe4n.Kernel.dispatchCapabilityOnly ['decoded cap tid executingCore', '999', 'other:Option (SeLe4n.Model.Kernel Unit)']

end SeLe4n.Kernel.LedgerKept
