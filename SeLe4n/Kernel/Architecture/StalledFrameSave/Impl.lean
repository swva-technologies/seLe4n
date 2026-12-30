-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.StalledFrameSave.Spec

/-!
# The stalled core's save, as compiled (WS-SX SX74.1)

`saveStalledFrames` on words: the cores' slots are read as thread codes, the
captured words are written into the file the thread's TCB already owns
(`InFlightContext.snapshotInto`), and nothing is built but what the state
already holds, so on an exclusively owned state the stage allocates nothing.
`StalledFrameSave.Refinement` proves it equal to the specification.
-/

namespace SeLe4n.Kernel.Architecture.StalledFrameSave

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

/-- Does a core of `cores` other than `d` run `t`?  Read off each core's
thread code (`runsOnCoreCode`), so the test builds no `some` and no closure. -/
def currentElsewhereOver (st : SystemState) (d : CoreId) (t : SeLe4n.ThreadId) :
    List CoreId → Bool
  | [] => false
  | c :: cs => (c != d && runsOnCoreCode st c t) || currentElsewhereOver st d t cs

/-- The TCB with the captured words written into its own file, restarted at
the faulting instruction for a syscall frame. -/
@[inline] def stalledIntoTcb (ic : @& InFlightContext) (kind : UInt64) (t : TCB) : TCB :=
  let rf := ic.snapshotInto t.registerContext
  { t with registerContext := if kind = 2 then { rf with pc := rf.faultIp } else rf }

/-- `vacateStalledCore` as compiled: the core's scheduler written through
`vacatedScheduler`, in its cells. -/
@[inline] def vacateStalledCoreImpl (st : SystemState) (d : CoreId) (t : SeLe4n.ThreadId) :
    SystemState :=
  requeueVacatedOnNewHome { st with scheduler := vacatedScheduler st.scheduler d } t d true

/-- The state with core `d`'s bank holding no thread, out of line, so the
caller hands over the state it owns and the save's tests are no join point in
front of the update (where the compiler rebuilds both records rather than
reuse them). -/
@[noinline] def clearResidentOn (st : SystemState) (d : CoreId) : SystemState :=
  { st with machine := st.machine.setResidentOnCore d none }

/-- The save of the thread `t` core `d` holds (`isCur`: as its current thread),
as compiled. -/
@[inline] def saveHeldImpl (st : SystemState) (d : CoreId) (ic : @& InFlightContext)
    (kind : UInt64) (t : SeLe4n.ThreadId) (isCur : Bool) : SystemState :=
  if t = idleThreadId d then st
  else if currentElsewhereOver st d t Concurrency.allCores then st
  else
    match st.getTcb? t with
    | none => st
    | some _ =>
      let st1 := if isCur then vacateStalledCoreImpl st d t else st
      let st2 := if kind = 3 then st1 else st1.updateTcb t (stalledIntoTcb ic kind)
      clearResidentOn st2 d

/-- `saveStalledFrame` as compiled. -/
def saveStalledFrameImpl (st : SystemState) (e d : CoreId) (ic : InFlightContext)
    (kind : UInt64) : SystemState :=
  if d = e ∨ kind = 0 ∨ 3 < kind then st
  else if !ic.fromEl0 then st
  else
    match st.scheduler.currentOnCore d with
    | some t => saveHeldImpl st d ic kind t true
    | none =>
      match st.machine.residentOnCore d with
      | some t => saveHeldImpl st d ic kind t false
      | none => st

/-- The core a nonzero code below the cores names, its number read through the
word's low half (`wordToNatSmall`), so no number is built from the word. -/
@[inline] def coreOfCodeWord (code : UInt64)
    (h : code ≠ 0 ∧ wordLtNat (code - 1) Concurrency.numCores = true) : CoreId :=
  ⟨wordToNatSmall (code - 1), by
    have := (wordLtNat_iff _ _).mp h.2
    have := Concurrency.numCores_lt_word32
    rw [wordToNatSmall_eq (by omega)]; assumption⟩

/-- `saveStalledFrameOfCode` as compiled: the code checked as a word. -/
@[inline] def saveStalledFrameOfCodeImpl (st : SystemState) (e : CoreId) (code : UInt64)
    (frame : Option InFlightContext) (kind : UInt64) : SystemState :=
  match frame with
  | some ic =>
    if h : code ≠ 0 ∧ wordLtNat (code - 1) Concurrency.numCores = true then
      saveStalledFrameImpl st e (coreOfCodeWord code h) ic kind
    else st
  | none => st

/-- `saveStalledFrames` as compiled. -/
def saveStalledFramesImpl (st : SystemState) (e : CoreId)
    (code₀ : UInt64) (f₀ : Option InFlightContext) (k₀ : UInt64)
    (code₁ : UInt64) (f₁ : Option InFlightContext) (k₁ : UInt64) : SystemState :=
  saveStalledFrameOfCodeImpl (saveStalledFrameOfCodeImpl st e code₀ f₀ k₀) e code₁ f₁ k₁

end SeLe4n.Kernel.Architecture.StalledFrameSave
