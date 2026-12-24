/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import Lean
import SeLe4n.Testing.NoAllocationAnalysis

/-!
# The loops of the compiled kernel

Lean's IR jumps only forward inside a declaration, so a compiled loop is a
declaration that calls itself or a cycle of declarations.  `loopsFrom` finds
them all: the strongly connected components of the call graph
`NoAllocationAnalysis.walk` follows, over `fap` and `pap` alike, so a loop
closed through a closure is found where the closure is built.

What the graph does not hold is a loop inside a runtime primitive (a copy of a
byte array, a big number's arithmetic).  The no-allocation census classifies
each such callee, and refuses one it does not know.
-/

namespace SeLe4n.Testing.LoopAnalysis

open Lean Lean.IR
open SeLe4n.Testing.NoAllocationAnalysis

/-- The state of the component search. -/
structure Search where
  /-- Each visited declaration's order of discovery. -/
  index : Std.HashMap Name Nat := {}
  /-- The least index each visited declaration is known to reach on the stack. -/
  low : Std.HashMap Name Nat := {}
  /-- The declarations whose component is still open. -/
  stack : List Name := []
  /-- The same declarations, as a set. -/
  onStack : Std.HashSet Name := {}
  /-- The components that are loops, each sorted. -/
  loops : Array (Array Name) := #[]

/-- The declarations with a body and parameters that `c` calls. -/
def callees (all : Std.HashMap Name Decl) (c : Name) : Array Name :=
  match all.get? c with
  | some (.fdecl _ ps _ body _) => if ps.isEmpty then #[] else (scanDecl all c body).calls
  | _ => #[]

/-- The members of the component closed by `c`, taken off the stack. -/
def closeComponent (c : Name) : List Name → Array Name → Array Name × List Name
  | [], acc => (acc, [])
  | d :: rest, acc => if d == c then (acc.push d, rest) else closeComponent c rest (acc.push d)

/-- Tarjan's search from `c`. -/
partial def visit (all : Std.HashMap Name Decl) (c : Name) (s : Search) : Search := Id.run do
  let n := s.index.size
  let mut s := { s with index := s.index.insert c n, low := s.low.insert c n,
                        stack := c :: s.stack, onStack := s.onStack.insert c }
  let calls := callees all c
  for d in calls do
    if !s.index.contains d then
      s := visit all d s
      s := { s with low := s.low.insert c (min (s.low.getD c n) (s.low.getD d n)) }
    else if s.onStack.contains d then
      s := { s with low := s.low.insert c (min (s.low.getD c n) (s.index.getD d n)) }
  if s.low.getD c n != n then return s
  let (members, rest) := closeComponent c s.stack #[]
  s := { s with stack := rest, onStack := members.foldl (·.erase ·) s.onStack }
  if members.size > 1 || calls.contains c then
    s := { s with loops := s.loops.push (members.qsort (·.toString < ·.toString)) }
  return s

/-- Every loop reached from `roots`, named by its members joined with ` <-> `
in order, sorted. -/
def loopsFrom (all : Std.HashMap Name Decl) (roots : Array Name) : Array String := Id.run do
  let mut s : Search := {}
  for r in roots do
    unless s.index.contains r do s := visit all r s
  return (s.loops.map fun ms => " <-> ".intercalate (ms.toList.map toString)).qsort (· < ·)

end SeLe4n.Testing.LoopAnalysis
