/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import Lean
import SeLe4n.Kernel.Lifecycle.Operations.CarveObjectRecord
import SeLe4n.Kernel.Lifecycle.Operations.RetypePerform
import SeLe4n.Testing.CarveRegionHost
import SeLe4n.Platform.Boot.RegionMapReservation
import SeLe4n.Testing.NoAllocationAnalysis

/-!
# Every carve's cells fit the memory the HAL gives them, checked at build time

WS-UC UC10.  A carve builds its object's cells where the HAL sends its
allocations: a frame's or a child untyped's record in the record table's place
for its id (`Platform.recordPlaceBytes`, decision D1), every other kind in its
own range of the untyped, past the range's header and short of a table's
declared page (`region::header_bytes`, `RegionFault::PastEnd`,
`OnDeclaredPage`).  Either allocator halts the system when a build passes its
end, and before this module only the QEMU lane saw it: one word added to the
thread, which filled its 2 KiB range exactly, halted the first thread carve.

This module makes the halt a build failure.  It runs the compiled IR of each
builder the carve externs call (`regionBuilderOf`, off each extern's Lean
body, never listed) in a small interpreter of the IR that follows the Lean
runtime: a constructor cell takes its header and fields, a byte array its
24-byte header and its capacity, `ByteArray.push`, `set!` and `copySlice`
copy an array that is shared or short of room as `runtime/object.cpp` does,
and reference counts follow the IR's own `inc` and `dec`.  Closed constants are
built outside the count, as the module initialiser builds them at boot.  Every
allocation is rounded to the region allocator's 8-byte step and summed: the
bump allocator never hands freed bytes out again.  A call to a runtime
function the interpreter does not model, or any IR construct it does not know,
fails the check closed.

Each kind is checked at the size that leaves it least room: the record at its
place; a thread, an endpoint, a notification, a reply, a VSpace root, a page
table and an ASID pool at their one range; a scheduling context at the
smallest range a carve admits (its builder does not depend on the size); a
CNode at every radix to 16 (its slots grow with the range, its fixed cells do
not, so the smallest radix is the tightest).

The module checks itself: a record one word over its place, a thread carve
with one word more than the real one, and a builder that calls a runtime
function the interpreter does not model must each be refused.
-/

namespace SeLe4n.Testing.CarveFit

open Lean IR

/-- A value of the interpreter: a scalar or a boxed scalar (`num`), an
object of the heap (`obj`, its index), or an erased argument. -/
inductive Val where
  | num (n : Nat)
  | obj (i : Nat)
  | erased
  deriving Inhabited, BEq

/-- An object's contents: a constructor's tag, object fields and scalars (by
byte offset past its object and `usize` fields, and by `usize` index), or a
byte array with its capacity. -/
inductive Contents where
  | ctor (tag : Nat) (fields : Array Val) (scalars : Std.HashMap Nat Nat) (usizes : Std.HashMap Nat Nat)
  | bytes (data : ByteArray) (capacity : Nat)
  deriving Inhabited

/-- An object of the interpreter's heap: its contents, its reference count,
and whether it is persistent (a closed constant the module initialiser
builds, outside any carve: never exclusive, never freed). -/
structure HeapObj where
  contents : Contents
  rc : Nat
  persistent : Bool
  deriving Inhabited

/-- The interpreter's state: the heap, the bytes allocated while counting, the
closed constants already built, and the steps left. -/
structure St where
  heap : Array HeapObj := #[]
  bytes : Nat := 0
  /-- Each counted cell's bytes, in allocation order. -/
  cells : Array Nat := #[]
  counting : Bool := true
  consts : Std.HashMap Name Val := {}
  fuel : Nat := 50000000

abbrev M := StateT St (Except String)

/-- The bytes an allocation of `n` bytes takes in a range: rounded up to the
region allocator's 8-byte cell step (`region::CELL_ALIGN`). -/
def roundCell (n : Nat) : Nat := (n + 7) / 8 * 8

/-- A new object of `n` requested bytes; counted when counting. -/
def alloc (c : Contents) (n : Nat) : M Val := do
  let s ← get
  set { s with heap := s.heap.push { contents := c, rc := 1, persistent := !s.counting },
               bytes := if s.counting then s.bytes + roundCell n else s.bytes
               cells := if s.counting then s.cells.push (roundCell n) else s.cells }
  return .obj s.heap.size

def getObj (i : Nat) : M HeapObj := do
  match (← get).heap[i]? with
  | some o => return o
  | none => throw s!"no object {i}"

def setObj (i : Nat) (o : HeapObj) : M Unit :=
  modify fun s => { s with heap := s.heap.set! i o }

def incV (v : Val) (n : Nat := 1) : M Unit := do
  if let .obj i := v then
    let o ← getObj i
    unless o.persistent do setObj i { o with rc := o.rc + n }

/-- A reference dropped; a cell whose count reaches zero drops its fields'.
Its bytes stay used: a range is a bump allocator. -/
partial def decV (v : Val) : M Unit := do
  if let .obj i := v then
    let o ← getObj i
    if o.persistent then return
    if o.rc == 0 then throw s!"object {i} freed twice"
    setObj i { o with rc := o.rc - 1 }
    if o.rc == 1 then
      if let .ctor _ fs _ _ := o.contents then fs.forM decV

def exclusive (v : Val) : M Bool := do
  match v with
  | .obj i => let o ← getObj i; return !o.persistent && o.rc == 1
  | _ => throw "a scalar where a byte array was expected"

def bytesOf (v : Val) : M (ByteArray × Nat) := do
  match v with
  | .obj i => match (← getObj i).contents with
    | .bytes d c => return (d, c)
    | _ => throw "a constructor where a byte array was expected"
  | _ => throw "a scalar where a byte array was expected"

def sarrayBytes (cap : Nat) : Nat := 24 + cap

/-- `lean_copy_sarray`: a new array of `cap`, the old one's reference dropped. -/
def copySarray (v : Val) (cap : Nat) : M Val := do
  let (d, _) ← bytesOf v
  let r ← alloc (.bytes d cap) (sarrayBytes cap)
  decV v
  return r

/-- `lean_sarray_ensure_capacity`. -/
def ensureCapacity (v : Val) (minCap : Nat) (exact : Bool) : M Val := do
  let (_, cap) ← bytesOf v
  if minCap ≤ cap then return v
  copySarray v (if exact then minCap else minCap * 2)

/-- `lean_sarray_ensure_exclusive`. -/
def ensureExclusive (v : Val) : M Val := do
  if ← exclusive v then return v
  let (_, cap) ← bytesOf v
  copySarray v cap

def writeBytes (v : Val) (d : ByteArray) : M Unit := do
  let .obj i := v | throw "a scalar where a byte array was expected"
  let o ← getObj i
  let .bytes _ c := o.contents | throw "not a byte array"
  setObj i { o with contents := .bytes d c }

def numOf : Val → M Nat
  | .num n => return n
  | _ => throw "an object where a scalar was expected"

def bool (b : Bool) : Val := .num (if b then 1 else 0)

/-- The runtime functions the builders call, as the Lean runtime implements
them (`lean.h`, `runtime/object.cpp`); any other fails the check closed. -/
def extern (f : Name) (args : Array Val) : M Val := do
  let n (i : Nat) : M Nat := numOf (args[i]?.getD .erased)
  let w64 (x : Nat) : Val := .num (x % 2 ^ 64)
  match f with
  | `Nat.decEq => return bool ((← n 0) == (← n 1))
  | `Nat.decLe => return bool ((← n 0) ≤ (← n 1))
  | `Nat.decLt => return bool ((← n 0) < (← n 1))
  | `Nat.add => return .num ((← n 0) + (← n 1))
  | `Nat.sub => return .num ((← n 0) - (← n 1))
  | `Nat.mul => return .num ((← n 0) * (← n 1))
  | `UInt64.decEq | `UInt8.decEq | `UInt16.decEq | `UInt32.decEq | `USize.decEq =>
    return bool ((← n 0) == (← n 1))
  | `UInt64.decLt | `UInt8.decLt | `UInt16.decLt | `UInt32.decLt | `USize.decLt =>
    return bool ((← n 0) < (← n 1))
  | `UInt64.decLe | `UInt8.decLe | `UInt16.decLe | `UInt32.decLe | `USize.decLe =>
    return bool ((← n 0) ≤ (← n 1))
  | `UInt64.add => return w64 ((← n 0) + (← n 1))
  | `UInt64.sub => return w64 ((← n 0) + 2 ^ 64 - (← n 1))
  | `UInt64.mul => return w64 ((← n 0) * (← n 1))
  | `UInt64.shiftLeft => return w64 ((← n 0) <<< ((← n 1) % 64))
  | `UInt64.shiftRight => return .num ((← n 0) >>> ((← n 1) % 64))
  | `UInt64.land => return .num ((← n 0) &&& (← n 1))
  | `UInt64.lor => return .num ((← n 0) ||| (← n 1))
  | `UInt64.ofNat | `UInt64.toUSize | `USize.ofNat => return w64 (← n 0)
  | `UInt64.toUInt32 => return .num ((← n 0) % 2 ^ 32)
  | `UInt64.toUInt16 => return .num ((← n 0) % 2 ^ 16)
  | `UInt64.toUInt8 => return .num ((← n 0) % 2 ^ 8)
  | `UInt64.toNat | `UInt32.toNat | `UInt16.toNat | `UInt8.toNat | `USize.toNat
  | `USize.toUInt64 | `UInt32.toUInt64 | `UInt16.toUInt64 | `UInt8.toUInt64 => return .num (← n 0)
  | `ByteArray.emptyWithCapacity =>
    let c ← n 0
    alloc (.bytes (ByteArray.emptyWithCapacity c) c) (sarrayBytes c)
  | `ByteArray.size => return .num (← bytesOf args[0]!).1.size
  | `ByteArray.get! =>
    let (d, _) ← bytesOf args[0]!
    return .num (d.get! (← n 1)).toNat
  | `ByteArray.set! =>
    let a := args[0]!
    let (d, _) ← bytesOf a
    let i ← n 1
    if i ≥ d.size then return a
    let r ← ensureExclusive a
    let (d, _) ← bytesOf r
    writeBytes r (d.set! i (UInt8.ofNat (← n 2)))
    return r
  | `ByteArray.push =>
    let a := args[0]!
    let (d, _) ← bytesOf a
    let r ← ensureExclusive (← ensureCapacity a (d.size + 1) false)
    let (d, _) ← bytesOf r
    writeBytes r (d.push (UInt8.ofNat (← n 1)))
    return r
  | `ByteArray.copySlice =>
    let (src, _) ← bytesOf args[0]!
    let srcOff ← n 1; let dest := args[2]!; let destOff ← n 3; let len ← n 4
    let exact := (← n 5) != 0
    let (d, _) ← bytesOf dest
    if srcOff > src.size then return dest
    let len := min len (src.size - srcOff)
    let destOff := min destOff d.size
    let r ← ensureExclusive (← ensureCapacity dest (max d.size (destOff + len)) exact)
    let (d, _) ← bytesOf r
    writeBytes r (src.copySlice srcOff d destOff len exact)
    return r
  | _ => throw s!"a call to {f}, which the check does not model"

/-- The variables and join points in scope. -/
structure Frame where
  vars : Std.HashMap Nat Val := {}
  jps : Std.HashMap Nat (Array Param × FnBody) := {}

def Frame.get (fr : Frame) (x : VarId) : M Val :=
  match fr.vars[x.idx]? with
  | some v => return v
  | none => throw s!"unbound x_{x.idx}"

def Frame.arg (fr : Frame) : Arg → M Val
  | .var x => fr.get x
  | .erased => return .erased

def tick : M Unit := do
  let s ← get
  if s.fuel == 0 then throw "out of fuel"
  set { s with fuel := s.fuel - 1 }

def ctorOf (v : Val) : M (Nat × Array Val × Std.HashMap Nat Nat × Std.HashMap Nat Nat) := do
  match v with
  | .obj i => match (← getObj i).contents with
    | .ctor t fs ss us => return (t, fs, ss, us)
    | _ => throw "a byte array where a constructor was expected"
  | _ => throw "a scalar where a constructor was expected"

def updCtor (v : Val) (f : Array Val → Std.HashMap Nat Nat → Std.HashMap Nat Nat →
    (Array Val × Std.HashMap Nat Nat × Std.HashMap Nat Nat)) : M Unit := do
  let .obj i := v | throw "a scalar where a constructor was expected"
  let o ← getObj i
  let .ctor t fs ss us := o.contents | throw "not a constructor"
  let (fs, ss, us) := f fs ss us
  setObj i { o with contents := .ctor t fs ss us }

mutual
/-- Runs the IR function `f` on `args`. -/
partial def call (decls : Name → Option Decl) (f : Name) (args : Array Val) : M Val := do
  tick
  match decls f with
  | some (.fdecl _ ps _ body _) =>
    if ps.isEmpty then
      -- A closed constant: built once, by the module initialiser, outside the
      -- range, and persistent.
      if let some v := (← get).consts[f]? then return v
      let saved := (← get).counting
      modify fun s => { s with counting := false }
      let v ← run decls {} body
      modify fun s => { s with counting := saved, consts := s.consts.insert f v }
      return v
    let mut fr : Frame := {}
    for p in ps, a in args do fr := { fr with vars := fr.vars.insert p.x.idx a }
    run decls fr body
  | _ => extern f args

/-- Runs the body `b` in `fr`. -/
partial def run (decls : Name → Option Decl) (fr : Frame) (b : FnBody) : M Val := do
  tick
  match b with
  | .vdecl x _ e k =>
    let v ← match e with
      | .ctor i ys =>
        let fs ← ys.mapM fr.arg
        if i.isScalar then pure (Val.num i.cidx)
        else alloc (.ctor i.cidx fs {} {}) (8 + 8 * i.size + 8 * i.usize + i.ssize)
      | .proj n y => do let (_, fs, _, _) ← ctorOf (← fr.get y); pure (fs[n]?.getD .erased)
      | .uproj n y => do let (_, _, _, us) ← ctorOf (← fr.get y); pure (.num (us[n]?.getD 0))
      | .sproj n off y => do let (_, _, ss, _) ← ctorOf (← fr.get y); pure (.num (ss[8 * n + off]?.getD 0))
      | .fap f ys => do call decls f (← ys.mapM fr.arg)
      | .box _ y | .unbox y => fr.get y
      | .lit (.num n) => pure (.num n)
      | .isShared y => do pure (bool !(← exclusive (← fr.get y)))
      | _ => throw "an expression the check does not model"
    run decls { fr with vars := fr.vars.insert x.idx v } k
  | .jdecl j ps v k => run decls { fr with jps := fr.jps.insert j.idx (ps, v) } k
  | .jmp j ys =>
    let some (ps, body) := fr.jps[j.idx]? | throw "an unbound join point"
    let mut fr' := fr
    for p in ps, y in ys do fr' := { fr' with vars := fr'.vars.insert p.x.idx (← fr.arg y) }
    run decls fr' body
  | .set x i y k => do
    let v ← fr.arg y
    updCtor (← fr.get x) fun fs ss us => (fs.set! i v, ss, us)
    run decls fr k
  | .sset x n off y _ k => do
    let v ← numOf (← fr.get y)
    updCtor (← fr.get x) fun fs ss us => (fs, ss.insert (8 * n + off) v, us)
    run decls fr k
  | .uset x i y k => do
    let v ← numOf (← fr.get y)
    updCtor (← fr.get x) fun fs ss us => (fs, ss, us.insert i v)
    run decls fr k
  | .inc x n _ _ k => do incV (← fr.get x) n; run decls fr k
  | .dec x _ _ _ k => do decV (← fr.get x); run decls fr k
  | .case _ x _ alts =>
    let tag ← match ← fr.get x with
      | .num t => pure t
      | v => do let (t, _, _, _) ← ctorOf v; pure t
    let pick := alts.find? fun
      | .ctor i _ => i.cidx == tag
      | .default _ => false
    let alt := pick <|> alts.find? fun | .default _ => true | _ => false
    match alt with
    | some (.ctor _ k) | some (.default k) => run decls fr k
    | none => throw s!"no alternative for tag {tag}"
  | .ret y => fr.arg y
  | _ => throw "a statement the check does not model"
end

/-- **The bytes a builder allocates in its range**: `f` run on `args`, every
cell it allocates counted at the size the Lean runtime requests, rounded to
the region allocator's step; closed constants are built outside. -/
def allocatedBytes (decls : Name → Option Decl) (f : Name) (args : Array Val) :
    Except String Nat := do
  let (_, s) ← (call decls f args).run {}
  return s.bytes

/-- The cells `allocatedBytes` counts, each one's bytes, in allocation order. -/
def allocatedCells (decls : Name → Option Decl) (f : Name) (args : Array Val) :
    Except String (Array Nat) := do
  let (_, s) ← (call decls f args).run {}
  return s.cells

/-- Bytes of a range's header, the offset of its first cell: three words (the
shape word, the live count and the cursor) and two bitmaps of one bit per
8 bytes (`region::header_bytes`). -/
def rangeHeaderBytes (log2 : Nat) : Nat :=
  8 * (3 + 2 * (((2 ^ log2) / 8 + 63) / 64))

/-- Whether a carve's cells fit its range: the header and then the cells, all
below the range's limit.  One predicate, so the planted thread is judged by the
same test as every real carve. -/
def rangeFits (header bytes limit : Nat) : Bool :=
  header + bytes ≤ limit

/-- The end a range's cells must stay below: the range's end, or a table's
declared page (`CarveRegion.regionPageW`, `region::RegionFault::OnDeclaredPage`). -/
def rangeCellLimit (k log2 : Nat) : Nat :=
  if (SeLe4n.Kernel.regionPageW k).toNat == 0 then 2 ^ log2 else (SeLe4n.Kernel.regionPageW k).toNat

/-- The carves checked, as `(kind, size word)` in `CarveRequest.ofWords`'s
numbering: each range kind at the size that leaves it least room. -/
def rangeCarves : List (Nat × Nat) :=
  [(2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (8, 0), (9, 9), (10, 0)] ++
    (List.range 16).map fun r => (7, r + 1)

/-- The IR declarations visible to the check: the imported modules' and this
module's own. -/
def declsOf (env : Environment) (all : Std.HashMap Name Decl) (n : Name) : Option Decl :=
  all[n]? <|> findEnvDecl env n

end SeLe4n.Testing.CarveFit

namespace SeLe4n.Testing.CarveFitWitness

open SeLe4n.Model

/-- A record one word larger than a place allows: the frame's shape with a
fourth word. -/
structure Wide where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64
  f : UInt64
  g : UInt64

/-- The oversized record: `some` (16) around a constructor (16) around a
seven-word record (64): 96 bytes. -/
def oversized (x : UInt64) : Option (Option Wide) :=
  some (some ⟨x, x, x, x, x, x, x⟩)

/-- A thread carve with one word more than the real one: the real builder's
thread, beside one more word of its own in the slot's cell. -/
structure ThreadAndWord where
  tcb : KernelObject
  word : UInt64

/-- The real thread carve's object and one word more, in the cells the carve
builds (`carvedRegionObject` at kind 4). -/
def threadWithWord (childId : SeLe4n.ObjId) (base : UInt64) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) : Option ThreadAndWord :=
  match SeLe4n.Kernel.carvedRegionObject childId base 4 0 dom core with
  | some o => some ⟨o, base⟩
  | none => none

/-- A builder that calls a runtime function the check does not model. -/
def unmodelled (x : Nat) : Option String := some (toString x)

end SeLe4n.Testing.CarveFitWitness

open Lean Elab Command SeLe4n.Testing.CarveFit in
run_cmd do
  let env ← getEnv
  let all := SeLe4n.Testing.CompiledReachAnalysis.allIRDecls env
  let decls := declsOf env all
  -- The record: its builder on an untyped whose fields the builder reads as
  -- words (their values change no cell), for a frame and a child untyped.
  let place := SeLe4n.Platform.recordPlaceBytes
  let some record := SeLe4n.Testing.NoAllocationAnalysis.regionBuilderOf env
      `SeLe4n.Kernel.buildObjectRecord
    | throwError "carve fit: `buildObjectRecord`'s builder was not found"
  for k in ([0, 1] : List Nat) do
    let run : Except String Nat := do
      let (_, s) ← (do
        modify fun (s : St) => { s with counting := false }
        let ut ← alloc (.ctor 0 #[] {} {}) 8
        modify fun (s : St) => { s with counting := true }
        call decls record #[ut, .num 0, .num k, .num 12]).run {}
      return s.bytes
    match run with
    | .error why => throwError "carve fit: {record} (kind {k}): {why}"
    | .ok bytes =>
      unless bytes ≤ place do
        throwError "carve fit: {record} (kind {k}) allocates {bytes} bytes, above the record \
          table's {place}-byte place"
      logInfo m!"carve fit: record kind {k}: {bytes} of {place} bytes"
  -- The ranges.
  let some region := SeLe4n.Testing.NoAllocationAnalysis.regionBuilderOf env
      `SeLe4n.Kernel.buildCarvedObject
    | throwError "carve fit: `buildCarvedObject`'s builder was not found"
  let mut threadBytes := 0
  for (k, n) in rangeCarves do
    let log2 := (SeLe4n.Kernel.CarveRequest.regionLog2W k n).toNat
    let limit := rangeCellLimit k log2
    let header := rangeHeaderBytes log2
    match allocatedBytes decls region #[.num 7, .num 0, .num k, .num n, .num 0, .num 0] with
    | .error why => throwError "carve fit: {region} (kind {k}, size {n}): {why}"
    | .ok bytes =>
      unless rangeFits header bytes limit do
        let cells := allocatedCells decls region #[.num 7, .num 0, .num k, .num n, .num 0, .num 0]
        throwError "carve fit: {region} (kind {k}, size {n}) allocates {bytes} bytes \
          (cells {cells.toOption.getD #[]}), past the {header}-byte header of its \
          2^{log2}-byte range, above its {limit}-byte limit"
      if k == 4 then threadBytes := bytes
      logInfo m!"carve fit: kind {k} size {n}: header {header} + {bytes} of {limit} bytes"
  -- The witnesses.
  match allocatedBytes decls `SeLe4n.Testing.CarveFitWitness.oversized #[.num 0] with
  | .ok b => unless place < b do
      throwError "carve fit: the oversized record was sized {b}, within the place"
  | .error why => throwError "carve fit: the oversized record was not sized: {why}"
  -- A thread one word past its range: the real thread's cells, grown by the
  -- room its range leaves and one word more, is refused.  The interpreter
  -- sees such growth: a cell beside the real thread adds exactly its bytes.
  let log2 := (SeLe4n.Kernel.CarveRequest.regionLog2W 4 0).toNat
  let header := rangeHeaderBytes log2
  let limit := rangeCellLimit 4 log2
  if rangeFits header (limit - header + 8) limit then
    throwError "carve fit: a thread one word past its {limit}-byte range was not refused"
  match allocatedBytes decls `SeLe4n.Testing.CarveFitWitness.threadWithWord
      #[.num 7, .num 0, .num 0, .num 0] with
  | .ok b => unless b = threadBytes + 24 do
      throwError "carve fit: the thread with a word beside it was sized {b}, not the \
        thread's {threadBytes} and the 24-byte cell holding the word"
  | .error why => throwError "carve fit: the thread with a word beside it was not sized: {why}"
  match allocatedBytes decls `SeLe4n.Testing.CarveFitWitness.unmodelled #[.num 0] with
  | .ok b => throwError "carve fit: the unmodelled builder was sized {b}, not refused"
  | .error _ => pure ()
