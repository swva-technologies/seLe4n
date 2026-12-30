/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Testing.StateHoldAnalysis

/-!
# The pinned state holds

Every hold the state-hold gate (`tests/StateHoldGate.lean`) finds in the
compiled closure of the committing exports, counted per (kind, caller, callee)
by IR declaration name.  A **pin**, in the shape of
`KernelTransitionReachabilityCensus`'s: the set is derived by the gate, and this
list makes a change to it visible.  It may only shrink.  A hold not listed, or
more of them than an entry counts, fails the gate; an entry with fewer holds
behind it than it counts fails too, so a removed hold is unpinned in the same
change.  No hold remains, so the list is empty and stays empty.
Kinds: `state` (a value that may hold the state passed at a destructive
position while it stays live), `field` (passed while another live value
reaches the same storage by part-of steps alone: a parent, a field),
`alias` (passed while another live value may share its storage through a
call's result, a join point, a constant or a store), `capture` (a closure
built over it).
-/

namespace SeLe4n.Testing.StateHoldPins
open SeLe4n.Testing.StateHoldAnalysis

/-- No holds remain. -/
def pinnedHolds : Array PinnedHold := #[]

end SeLe4n.Testing.StateHoldPins
