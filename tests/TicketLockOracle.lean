-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Concurrency.Locks.TicketLock
import SeLe4n.Testing.SpecCopies

/-!
# Lean half of the ticket-lock oracle

Folds the specification `TicketLockState` over a trace read on stdin and
prints one identity line per state, the initial one included.
`rust/sele4n-hal/src/bin/ticket_lock_oracle.rs` drives the deployed Rust
`TicketLock` over the same trace and prints the same lines;
`scripts/test_ticket_lock_oracle.sh` compares the two whole outputs.  The
trace format is described in the Rust oracle's module comment.

An `acquire` is `applyOp (.tryAcquire c)`; a `release` and a
`force-release` are both `releaseAndPromote c`, the release the Rust
`release()` refines: the specification has no way to break the caller
contract, which is what a planted `force-release` relies on.  The model's
counters are unbounded, so each is printed modulo 2^64, the width of the
Rust words.
-/

namespace SeLe4n.Testing.TicketLockOracle

open SeLe4n.Kernel.Concurrency

/-- One trace operation, on a core. -/
inductive TraceOp where
  | acquire (c : CoreId)
  | release (c : CoreId)
  | forceRelease (c : CoreId)

/-- Parse a core index, refusing one the kernel does not have. -/
def parseCore (s : String) : Option CoreId :=
  s.toNat?.bind fun n => if h : n < numCores then some ⟨n, h⟩ else none

/-- Parse a trace: an optional `start <n>` first, then one op per line. -/
def parseTrace (input : String) : Option (Nat × List TraceOp) := do
  let lines := (input.splitOn "\n").map (fun s => s.trimAscii.toString) |>.filter (· ≠ "")
  let (start, rest) ← match lines with
    | l :: ls =>
        match l.splitOn " " with
        | ["start", n] => n.toNat?.map (·, ls)
        | _ => some (0, lines)
    | [] => some (0, [])
  let ops ← rest.mapM fun l =>
    match l.splitOn " " with
    | ["acquire", c] => (parseCore c).map .acquire
    | ["release", c] => (parseCore c).map .release
    | ["force-release", c] => (parseCore c).map .forceRelease
    | _ => none
  pure (start, ops)

/-- The width of the Rust words the counters are compared against. -/
def wordModulus : Nat := 2 ^ 64

/-- `N=<next>;S=<serving>;H=<core|->;Q=<core:ticket,...>`, the queue in
    ticket order. -/
def render (s : TicketLockState) : String :=
  let h := match s.held with
    | some (c, _) => toString c.val
    | none => "-"
  let queue := s.pending.mergeSort (fun a b => a.2 ≤ b.2)
  let q := ",".intercalate (queue.map fun (c, t) => s!"{c.val}:{t % wordModulus}")
  s!"N={s.nextTicket % wordModulus};S={s.serving % wordModulus};H={h};Q={q}"

/-- One trace step on the specification. -/
def step (s : TicketLockState) : TraceOp → TicketLockState
  | .acquire c => s.applyOp (.tryAcquire c)
  | .release c => s.releaseAndPromote c
  | .forceRelease c => s.releaseAndPromote c

def run : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  match parseTrace input with
  | none =>
      IO.eprintln "ticket_lock_oracle: parse error"
      IO.Process.exit 2
  | some (start, ops) =>
      let s0 : TicketLockState :=
        { nextTicket := start, serving := start, pending := [], held := none }
      IO.println (render s0)
      let _ ← ops.foldlM (init := s0) fun s op => do
        let s' := step s op
        IO.println (render s')
        pure s'

end SeLe4n.Testing.TicketLockOracle

/-- Lake-callable entry point. -/
def main : IO Unit := SeLe4n.Testing.TicketLockOracle.run
