/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

/-!
# Witnesses of the loop-bound census

One declaration for each way a compiled loop can close, and one that has none.
-/

namespace SeLe4n.Testing.LoopWitnesses

/-- No loop. -/
@[noinline] def straight (a b : UInt64) : UInt64 := a + b

/-- A declaration that calls itself. -/
def countDown : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n + 1, acc => countDown n (acc * 3 + 1)

mutual
/-- Half of a cycle of two declarations. -/
@[noinline] def ping : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n + 1, acc => pong n (acc + 1)
/-- The other half. -/
@[noinline] def pong : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n + 1, acc => ping n (acc * 5)
end

mutual
/-- A loop closed through a closure: it hands `handed` to `Option.map`. -/
@[noinline] partial def viaClosure (o : Option Nat) : Option Nat := o.map handed
/-- The closure's body, which starts the loop again. -/
@[noinline] partial def handed (n : Nat) : Nat := (viaClosure (some (n + 1))).getD n
end

end SeLe4n.Testing.LoopWitnesses
