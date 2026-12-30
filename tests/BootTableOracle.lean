-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import Std.Data.HashSet
import SeLe4n.Kernel.Architecture.BootTranslation
import SeLe4n.Kernel.Architecture.ExceptionLevel

/-!
# Lean half of the boot-table oracle

Reads the Rust boot-table oracle's output on stdin
(`rust/sele4n-hal/src/bin/boot_table_oracle.rs`, which documents the format)
and holds every entry of every table, for every layout, to
`BootTranslation.bootTableWord` at the board the output names: each word the
Rust builder wrote must be the specification's, and every entry it left zero
must be zero in the specification too.  It also holds the HAL's copy of the
timer's interrupt line, at every level field, to
`timerInterruptLineOfField` (WS-VZ VZ1.6).  Prints one line per layout and a
verdict, and exits nonzero on any difference or on any line it cannot read.
-/

namespace SeLe4n.Testing.BootTableOracle

open SeLe4n.Kernel.Architecture.BootTranslation

/-- A hexadecimal word, `0x` first. -/
def parseHex (s : String) : Option UInt64 := do
  let digits ← (s.dropPrefix? "0x").map (·.toString)
  if digits.isEmpty || digits.length > 16 then none
  digits.foldl (fun acc c => do
    let a ← acc
    let d ← if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
    pure (a * 16 + d.toUInt64)) (some 0)

/-- The words of a line after its keyword, if it has that keyword and every
other field is a word. -/
def fields (keyword : String) (line : String) : Option (List UInt64) :=
  match line.splitOn " " with
  | k :: rest => if k = keyword then rest.mapM parseHex else none
  | [] => none

/-- Check one layout's block of lines against the specification: the number of
differences, with the first few described. -/
def checkLayout (board layout : List UInt64) (words : List (Nat × Nat × UInt64)) (count : Nat) :
    Nat × List String :=
  match board, layout with
  | [ramBase, reservedEnd, imageOrigin, deviceBase, deviceTop, stride, secondaryCount, tables,
      _console],
    [textStart, textEnd, rodataEnd, bootGuard, secondaryBottom, tablesBase, hole] => Id.run do
    let spec (t e : Nat) : UInt64 :=
      bootTableWord ramBase reservedEnd imageOrigin deviceBase deviceTop textStart textEnd
        rodataEnd bootGuard secondaryBottom stride secondaryCount hole tablesBase t.toUInt64
        e.toUInt64
    let mut bad := 0
    let mut notes : List String := []
    let note (s : String) (ns : List String) := if ns.length < 8 then ns ++ [s] else ns
    if words.length ≠ count then
      bad := bad + 1
      notes := note s!"the block says {count} words and carries {words.length}" notes
    let mut listed : Std.HashSet (Nat × Nat) := {}
    for (t, e, w) in words do
      listed := listed.insert (t, e)
      let s := spec t e
      if s ≠ w then
        bad := bad + 1
        notes := note s!"table {t} entry {e}: Rust {w}, Lean {s}" notes
    for t in [0:tables.toNat] do
      for e in [0:512] do
        if !listed.contains (t, e) && spec t e ≠ 0 then
          bad := bad + 1
          notes := note s!"table {t} entry {e}: Rust 0, Lean {spec t e}" notes
    -- the specification has nothing past the tables the board holds
    for e in [0:512] do
      if spec tables.toNat e ≠ 0 then
        bad := bad + 1
        notes := note s!"table {tables} entry {e}: past the board's tables, Lean {spec tables.toNat e}" notes
    return (bad, notes)
  | _, _ => (1, ["a board line carries nine words and a layout line seven"])

/-- Read the whole output and check every layout. -/
def run (input : String) : IO UInt32 := do
  let lines := (input.splitOn "\n").map (fun s => s.trimAscii.toString) |>.filter (· ≠ "")
  let some (board, rest) := (match lines with
    | l :: ls => (fields "board" l).map (·, ls)
    | [] => none) | do IO.println "boot-table oracle: FAIL, no board line"; return 1
  -- WS-VZ VZ1.6: the HAL's timer line at every level field, held to the export.
  let timers := rest.filterMap fun l => match l.splitOn " " with
    | ["timer", f, n] => (f.toNat?).bind fun f => (n.toNat?).map (f, ·)
    | _ => none
  let rest := rest.filter fun l => !l.startsWith "timer "
  if (timers.map (·.1)) ≠ [0, 1, 2, 3] then
    IO.println "boot-table oracle: FAIL, the timer lines do not cover the level fields 0 to 3"
    return 1
  for (f, n) in timers do
    let lean := (SeLe4n.Kernel.Architecture.timerInterruptLineOfField f.toUInt64).toNat
    if lean ≠ n then
      IO.println s!"boot-table oracle: FAIL, timer line at level field {f}: Rust {n}, Lean {lean}"
      return 1
  IO.println "agree  timer lines at level fields 0 to 3"
  let mut layouts := 0
  let mut failed := 0
  let mut current : Option (String × List UInt64) := none
  let mut words : Array (Nat × Nat × UInt64) := #[]
  for line in rest do
    if let some v := fields "layout" line then
      if let some (open_, _) := current then
        IO.println s!"boot-table oracle: FAIL, `{open_}` has no `end` before the next layout"
        return 1
      current := some (line, v)
      words := #[]
    else if let ["end", c] := line.splitOn " " then
      let some c := c.toNat? | IO.println s!"boot-table oracle: FAIL, unreadable `{line}`"; return 1
      let some (name, layout) := current
        | IO.println s!"boot-table oracle: FAIL, `{line}` ends no layout"; return 1
      let (bad, notes) := checkLayout board layout words.toList c
      layouts := layouts + 1
      if bad = 0 then IO.println s!"agree  {name}"
      else
        failed := failed + 1
        IO.println s!"DIFFER {name}: {bad} entries"
        for n in notes do IO.println s!"    {n}"
      current := none
    else
      match line.splitOn " " with
      | ["word", t, e, w] =>
        match t.toNat?, e.toNat?, parseHex w with
        | some t, some e, some w => words := words.push (t, e, w)
        | _, _, _ => IO.println s!"boot-table oracle: FAIL, unreadable `{line}`"; return 1
      | _ => IO.println s!"boot-table oracle: FAIL, unreadable `{line}`"; return 1
  if current.isSome then
    IO.println "boot-table oracle: FAIL, the last layout has no `end`"; return 1
  if layouts = 0 then
    IO.println "boot-table oracle: FAIL, no layout read"; return 1
  if failed = 0 then
    IO.println s!"boot-table oracle: PASS, {layouts} layouts agree word for word"; return 0
  IO.println s!"boot-table oracle: FAIL, {failed} of {layouts} layouts differ"; return 1

end SeLe4n.Testing.BootTableOracle

/-- Read the Rust oracle's output on stdin and check it. -/
def main : IO UInt32 := do
  SeLe4n.Testing.BootTableOracle.run (← (← IO.getStdin).readToEnd)
