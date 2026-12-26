-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Prelude

/-!
# Thread link words

A link is the thread's id itself, `0` for none (`ThreadId.linkCode`), as seL4
stores a pointer: no member of a queue is the reserved id, so a link is read
and written with no arithmetic.  The ready queues are rings over these words
(`SeLe4n.Kernel.Scheduler.ReadyRing`).
-/

namespace SeLe4n.Kernel.LinkedQueue

open SeLe4n

/-- The link word of a thread: its id, `ThreadId.linkCode (some t)`. -/
@[inline] def code (t : ThreadId) : UInt64 := t.word

theorem code_ne_zero {t : ThreadId} (h : t.val ≠ 0) : code t ≠ 0 := by simpa [code] using h

theorem code_inj {a b : ThreadId} (h : code a = code b) : a = b := by
  cases a; cases b; simp only [code] at h; congr

/-- The thread a nonzero link word names. -/
@[inline] def decode (c : UInt64) : ThreadId := ⟨c⟩

@[simp] theorem decode_code (t : ThreadId) : decode (code t) = t := rfl

/-- The one thread whose link word is `0` is the reserved id. -/
theorem eq_reserved {t : ThreadId} (h : t.val = 0) : t = ⟨0⟩ := by
  cases t; simp_all

end SeLe4n.Kernel.LinkedQueue
