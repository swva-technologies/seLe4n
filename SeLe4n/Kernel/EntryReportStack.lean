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
# The entry's report slot: its push and its pop

The routed syscall entry (`syscallEntryCheckedK`) runs each syscall's arm out
of line, one function per route (`RoutedArms`), so the kernel is compiled once
per arm and never once per entry.  An arm's boundary carries machine words and
the state passed owned, and its result is the state alone: a returned record,
`Except` or pair would be a heap cell on every syscall.  What the arm decided
-- which continuation of the continued entry its result is for, and whether it
committed or refused, with which error -- is a byte tag and a discriminant the
arm writes into the state's report slot (`MachineState.entryReportTag`,
`MachineState.entryReportDiscriminant`) and the entry reads back and clears.
A refusal's payload rides beside them as its five payload words
(`MachineState.entryReportWord0`–`4`), so the entry hands a refusal on as its
discriminant and words (`entryReportOutcomeW`) and builds no error (D2b).  The
discriminant is stored as the refusal has it and handed on untouched, never
packed into the tag, so neither the push, the pop nor the entry's read of the
slot does any `Nat` arithmetic.

**One slot, as seL4 returns a result in registers.**  The slot has one
producer and one consumer: an arm pushes its result and the entry reads it
back (`entryReportOutcomeW`) before anything else pushes.  The consumer reads
exactly what its producer wrote (`entryReportTag_pushEntryReport`,
`entryReportDiscriminant_pushEntryReport`, `entryReportWords_pushEntryReport`), and the compiled arms and entry are proven
equal to specifications that return those results as values, so a push over a
result nobody read could not be proven equal to them.  The pop clears the slot
(`popEntryReport_pushEntryReport`): the entry commits the arm's state with an
empty slot (`Platform.FFI.syscallDispatchFromAbi`), and clearing it changes no
other field (`popEntryReport_eq`).

The delete loop reports nothing.  It is a recursion, so whatever it returned
would be built before its caller could take it apart, and an exit returned as
an `Except` would be two heap cells on every delete.  It returns the state
alone, and its exit is read off that state by the loop's own first two tests
(`deleteExitK`, `deleteLoopK_eq_exit`): the goal reached, the goal's slot
emptied, or else the run preempted.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **Push** the tag `tag`, the discriminant `d` and the payload words
`w0`–`w4` into the state's report slot.  Out of line, so each arm's many result
sites call it with the state they hold, which it updates in place. -/
@[noinline] def _root_.SeLe4n.Model.SystemState.pushEntryReport (tag : UInt8) (d : Nat)
    (w0 w1 w2 w3 w4 : UInt64) (st : SystemState) : SystemState :=
  { st with machine := { st.machine with
      entryReportTag := tag
      entryReportDiscriminant := d
      entryReportWord0 := w0
      entryReportWord1 := w1
      entryReportWord2 := w2
      entryReportWord3 := w3
      entryReportWord4 := w4 } }

/-- The tag in the state's report slot. -/
@[inline] def _root_.SeLe4n.Model.SystemState.entryReportTag (st : SystemState) : UInt8 :=
  st.machine.entryReportTag

/-- The discriminant in the state's report slot. -/
@[inline] def _root_.SeLe4n.Model.SystemState.entryReportDiscriminant (st : SystemState) : Nat :=
  st.machine.entryReportDiscriminant

/-- **Pop** the state's report: the slot cleared, every other field kept. -/
@[noinline] def _root_.SeLe4n.Model.SystemState.popEntryReport (st : SystemState) : SystemState :=
  { st with machine := { st.machine with
      entryReportTag := 0
      entryReportDiscriminant := 0
      entryReportWord0 := 0
      entryReportWord1 := 0
      entryReportWord2 := 0
      entryReportWord3 := 0
      entryReportWord4 := 0 } }

/-- The tag the push wrote is the tag the slot holds. -/
theorem _root_.SeLe4n.Model.SystemState.entryReportTag_pushEntryReport {tag : UInt8} {d : Nat}
    {w0 w1 w2 w3 w4 : UInt64} (st : SystemState) :
    (st.pushEntryReport tag d w0 w1 w2 w3 w4).entryReportTag = tag := rfl

/-- The discriminant the push wrote is the discriminant the slot holds. -/
theorem _root_.SeLe4n.Model.SystemState.entryReportDiscriminant_pushEntryReport {tag : UInt8}
    {d : Nat} {w0 w1 w2 w3 w4 : UInt64} (st : SystemState) :
    (st.pushEntryReport tag d w0 w1 w2 w3 w4).entryReportDiscriminant = d := rfl

/-- The payload words in the slot, as the push wrote them. -/
theorem _root_.SeLe4n.Model.SystemState.entryReportWords_pushEntryReport {tag : UInt8} {d : Nat}
    {w0 w1 w2 w3 w4 : UInt64} (st : SystemState) :
    let s := st.pushEntryReport tag d w0 w1 w2 w3 w4
    s.machine.entryReportWord0 = w0 ∧ s.machine.entryReportWord1 = w1 ∧
      s.machine.entryReportWord2 = w2 ∧ s.machine.entryReportWord3 = w3 ∧
      s.machine.entryReportWord4 = w4 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **A push followed by its pop clears the slot**, on every state: what the
push wrote is gone, and every other field is the state's. -/
theorem _root_.SeLe4n.Model.SystemState.popEntryReport_pushEntryReport {tag : UInt8} {d : Nat}
    {w0 w1 w2 w3 w4 : UInt64} (st : SystemState) :
    (st.pushEntryReport tag d w0 w1 w2 w3 w4).popEntryReport = st.popEntryReport := rfl

/-- **Clearing the slot changes nothing else**: the cleared state is the state
with its machine's seven report fields zero. -/
theorem _root_.SeLe4n.Model.SystemState.popEntryReport_eq (st : SystemState) :
    st.popEntryReport = { st with machine := { st.machine with
      entryReportTag := 0, entryReportDiscriminant := 0, entryReportWord0 := 0, entryReportWord1 := 0,
      entryReportWord2 := 0, entryReportWord3 := 0, entryReportWord4 := 0 } } := rfl

/-- The clear writes no object, no queue and no derivation: each a projection
of `popEntryReport_eq`. -/
@[simp] theorem _root_.SeLe4n.Model.SystemState.popEntryReport_objects (st : SystemState) :
    st.popEntryReport.objects = st.objects := by
  rw [SystemState.popEntryReport_eq]

@[simp] theorem _root_.SeLe4n.Model.SystemState.popEntryReport_scheduler (st : SystemState) :
    st.popEntryReport.scheduler = st.scheduler := by
  rw [SystemState.popEntryReport_eq]

@[simp] theorem _root_.SeLe4n.Model.SystemState.popEntryReport_cdt (st : SystemState) :
    st.popEntryReport.cdt = st.cdt := by
  rw [SystemState.popEntryReport_eq]

@[simp] theorem _root_.SeLe4n.Model.SystemState.popEntryReport_getObject? (st : SystemState)
    (o : SeLe4n.ObjId) : st.popEntryReport.getObject? o = st.getObject? o := rfl

/-- Clearing a cleared slot changes nothing. -/
@[simp] theorem _root_.SeLe4n.Model.SystemState.popEntryReport_popEntryReport (st : SystemState) :
    st.popEntryReport.popEntryReport = st.popEntryReport := rfl

/-- A result with its state's report slot cleared, as the entry hands it on
once it has read the report back (`SystemState.popEntryReport`): every
syscall result the continued entry hands on (`syscallEntryCheckedK`).  A
specification's: the compiled entry pops the slot itself. -/
noncomputable def reportCleared (r : Except (KernelError × SystemState) (Unit × SystemState)) :
    Except (KernelError × SystemState) (Unit × SystemState) :=
  match r with
  | .ok ((), s) => .ok ((), s.popEntryReport)
  | .error (e, s) => .error (e, s.popEntryReport)

end SeLe4n.Kernel
