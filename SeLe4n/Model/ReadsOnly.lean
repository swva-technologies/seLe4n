-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Model.State

/-!
# Invariants that read only what a step keeps

WS-SX SX59 (decision D74).  A step's frame is a relation `R pre post`
between the state before and the state after: the store agrees off the taint
words, off the run-queue links, on every object the IPC bundle reads, and so on.
An invariant **reads only** what `R` keeps when it holds on every `post` that
`R` relates to a `pre` where it held (`ReadsOnly R inv`).

Each invariant carries one such fact, against the weakest frame it survives, and
every step whose frame implies that one transports it through `ReadsOnly.mono`,
so a new frame or a new invariant costs one proof, not one per pair.  A fact is
stated with `pre` and `post` implicit and strict, so `h hR hPre` reads as the
transport it is.
-/

namespace SeLe4n.Model

/-- **`inv` reads only what `R` keeps**: it holds after every step `R` relates
to a state where it held. -/
def ReadsOnly (R : SystemState → SystemState → Prop) (inv : SystemState → Prop) : Prop :=
  ∀ ⦃pre post : SystemState⦄, R pre post → inv pre → inv post

namespace ReadsOnly

variable {R S : SystemState → SystemState → Prop} {inv p q : SystemState → Prop}

/-- A frame that implies a kept one keeps what it keeps. -/
theorem mono (hRS : ∀ ⦃pre post : SystemState⦄, R pre post → S pre post)
    (h : ReadsOnly S inv) : ReadsOnly R inv :=
  fun _ _ hR hi => h (hRS hR) hi

/-- Two invariants a frame keeps are kept together. -/
theorem and (hp : ReadsOnly R p) (hq : ReadsOnly R q) : ReadsOnly R (fun s => p s ∧ q s) :=
  fun _ _ hR hi => ⟨hp hR hi.1, hq hR hi.2⟩

/-- A frame that fixes the whole state keeps every invariant. -/
theorem of_eq (hR : ∀ ⦃pre post : SystemState⦄, R pre post → post = pre) : ReadsOnly R inv :=
  fun _ _ hr hi => (hR hr) ▸ hi

end ReadsOnly

end SeLe4n.Model
