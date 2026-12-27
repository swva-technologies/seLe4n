-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.PerCoreCacheModel
import SeLe4n.Testing.StateBuilder
import SeLe4n.Testing.SpecCopies

/-!
# A board with TLBs and instruction caches, for the test suites

The kernel holds no copy of what a core's TLB or instruction cache holds: its
per-core views are proof-only (`SeLe4n.GhostVector`), so no suite can read one
off a kernel state.  The hardware does hold them, and what the kernel owes it is
on the state: the shootdown descriptors it queues for each core, the operands a
commit retires on its own, and the instruction-cache ledger.  A `Board` is a
live kernel state beside what each core has cached, moved only as the hardware
moves it:

* a page-table walk caches what the live tables' leaf entry says
  (`Board.fill`);
* a core retires an operand when the kernel's drain of its queue hands it over
  (`Board.drainedBy`) or when the core's own commit posted it
  (`Board.committedBy`);
* an instruction line goes when an operand the kernel owes covers it: one on
  the instruction-cache ledger, or the maintenance a physical write carries
  (`Board.maintainedBy`).

So `Board.sound` asks the question the kernel's proofs answer
(`tlbInvalidationConsistent_perCore`) of the compiled kernel's own output: every
translation a core still caches is one the live tables give, or one a queued
descriptor will retire.  `Board.coherent` asks the same of the instruction
caches (`icacheCoherent_perCore`).
-/

namespace SeLe4n.Testing

open SeLe4n.Model
open SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency

/-- A live kernel state, and what each core has cached. -/
structure Board where
  /-- The kernel's state. -/
  st : SystemState
  /-- What each core's TLB has cached. -/
  cached : Vector (List TlbEntry) numCores := .replicate numCores []
  /-- The instruction lines each core has fetched. -/
  fetched : Vector (List ICacheLine) numCores := .replicate numCores []

/-- The operands an instruction-cache ledger owes, computed for the suites: the
ledger's own reading `IcacheOwed.ops` is proof-only (`owedOps_eq`). -/
def owedOps (o : IcacheOwed) : List ICacheInvalidation :=
  if o.code == 0 then [] else if o.code == 1 then [.ivauPage o.page] else [.iallu]

theorem owedOps_eq (o : IcacheOwed) : owedOps o = o.ops := by
  unfold owedOps IcacheOwed.ops; simp only [beq_iff_eq]

namespace Board

/-- A state running on cores that have cached nothing. -/
def cold (st : SystemState) : Board := { st }

/-- The translations core `c` has cached. -/
def on (b : Board) (c : CoreId) : List TlbEntry := b.cached.get c

/-- The kernel's shootdown state. -/
def tlbShootdown (b : Board) : TlbShootdownState := b.st.tlbShootdown

/-- Core `c`'s cached translations replaced by `es`. -/
def setOn (b : Board) (c : CoreId) (es : List TlbEntry) : Board :=
  { b with cached := b.cached.set c.val es c.isLt }

/-- Core `c` caches `e`, once. -/
def insert (b : Board) (c : CoreId) (e : TlbEntry) : Board :=
  if (b.on c).contains e then b else b.setOn c (e :: b.on c)

/-- `es` after a `TLBI` of `op`. -/
def retire (op : TlbInvalidation) (es : List TlbEntry) : List TlbEntry :=
  es.filter fun e => !tlbEntryMatches op e

/-- Core `c` executes a `TLBI` of each of `ops`. -/
def invalidate (b : Board) (c : CoreId) (ops : List TlbInvalidation) : Board :=
  b.setOn c (ops.foldl (fun es op => retire op es) (b.on c))

/-- The leaf entry the live tables give `vaddr` under `asid`, as the walker
caches it. -/
def walk (st : SystemState) (asid : ASID) (vaddr : VAddr) : Option TlbEntry :=
  (resolveAsidRoot st asid).bind fun root =>
    (leafTranslationAt? st root.1 vaddr).map fun leaf =>
      { asid, vaddr, paddr := leaf.1, perms := leaf.2 }

/-- Core `c` accesses `vaddr` under `asid`: its walker caches the translation
when there is one. -/
def fill (b : Board) (c : CoreId) (asid : ASID) (vaddr : VAddr) : Board :=
  match walk b.st asid vaddr with
  | some e => b.insert c e
  | none => b

/-- The kernel moved to `post` by draining queues: each core retires the
operands the drain took off its queue. -/
def drainedBy (b : Board) (post : SystemState) : Board :=
  allCores.foldl
    (fun b' c => b'.invalidate c
      (((b.st.tlbShootdown.pendingOnCore c).filter fun d =>
        !(post.tlbShootdown.pendingOnCore c).contains d).map (·.op)))
    { b with st := post }

/-- Core `c` committed `post`: it retires on itself the operands its commit
posted for the others. -/
def committedBy (b : Board) (c : CoreId) (post : SystemState) : Board :=
  { b with st := post }.invalidate c (shootdownPostedOps b.st post)

/-- The live handler of core `c` runs. -/
def handle (b : Board) (c : CoreId) : Board :=
  b.drainedBy (handleTlbShootdownReqOnCorePerCore b.st c)

/-- The live catch-up of `initiator`'s commit, draining every target's queue. -/
def catchUp (b : Board) (initiator : CoreId) (ops : List TlbInvalidation) : Board :=
  (b.drainedBy (shootdownCatchUpPerCore b.st initiator ops)).invalidate initiator ops

/-- The live catch-up of `initiator`'s commit, over its own rounds alone. -/
def catchUpInWindow (b : Board) (initiator : CoreId) (ops : List TlbInvalidation)
    (lo hi : Nat) : Board :=
  (b.drainedBy (shootdownCatchUpPerCoreInWindow b.st initiator ops lo hi)).invalidate
    initiator ops

/-- Core `c` maps a page with the live map and accesses it. -/
def mapPage (b : Board) (c : CoreId) (asid : ASID) (vaddr : VAddr) (paddr : PAddr)
    (perms : PagePermissions) : Except KernelError Board :=
  match vspaceMapPageCheckedWithShootdownFromStatePerCore c asid vaddr paddr perms b.st with
  | .error e => .error e
  | .ok ((), post) => .ok ((b.committedBy c post).fill c asid vaddr)

/-- Core `c` unmaps a page with the live unmap. -/
def unmapPage (b : Board) (c : CoreId) (asid : ASID) (vaddr : VAddr) :
    Except KernelError Board :=
  match vspaceUnmapPageWithShootdownPerCore c asid vaddr b.st with
  | .error e => .error e
  | .ok ((), post) => .ok (b.committedBy c post)

/-- Core `c` may keep `e`: the live tables give it, or a descriptor queued for
`c` will retire it. -/
def entrySound (b : Board) (c : CoreId) (e : TlbEntry) : Bool :=
  walk b.st e.asid e.vaddr == some e ||
    (b.tlbShootdown.pendingOnCore c).any fun d => tlbEntryMatches d.op e

/-- No core caches a stale translation the kernel does not already owe it an
invalidation for. -/
def sound (b : Board) : Bool :=
  allCores.all fun c => (b.on c).all (b.entrySound c)

/-- The instruction lines core `c` has fetched. -/
def linesOn (b : Board) (c : CoreId) : List ICacheLine := b.fetched.get c

/-- Core `c` fetches `l`. -/
def fetch (b : Board) (c : CoreId) (l : ICacheLine) : Board :=
  { b with fetched := b.fetched.set c.val (l :: b.linesOn c) c.isLt }

/-- Every core fetches `l`. -/
def fetchAll (b : Board) (l : ICacheLine) : Board :=
  allCores.foldl (fun b' c => b'.fetch c l) b

/-- `op` reaches the instruction cache of each core of `reach`. -/
def icInvalidate (b : Board) (reach : List CoreId) (op : ICacheInvalidation) : Board :=
  { b with fetched := reach.foldl (fun views c =>
      views.set c.val ((views.get c).filter fun l => !icacheLineMatches op l) c.isLt) b.fetched }

/-- The kernel committed `post`: the HAL performs, across the domain, every
operand the commit owes, the ledger's (`owedOps`) and the maintenance of each
physical write the commit added. -/
def maintainedBy (b : Board) (post : SystemState) : Board :=
  let owed := (owedOps post.pendingIcacheMaintenance).filter (fun op =>
    !(owedOps b.st.pendingIcacheMaintenance).contains op)
  let written := ((pendingWrites post).filter (fun w =>
    !(pendingWrites b.st).contains w)).filterMap
      SeLe4n.Kernel.Architecture.PhysicalWrite.icacheMaintenance
  (owed ++ written).foldl
    (fun b' op => b'.icInvalidate icBroadcastReach op) { b with st := post }

/-- `l` may be cached: the live tables give its translation, and execute. -/
def lineCoherent (b : Board) (l : ICacheLine) : Bool :=
  walk b.st l.asid l.vaddr == some l.toTranslation && l.perms.execute

/-- No core holds a line the live tables do not authorise. -/
def coherent (b : Board) : Bool :=
  allCores.all fun c => (b.linesOn c).all b.lineCoherent

end Board

end SeLe4n.Testing
