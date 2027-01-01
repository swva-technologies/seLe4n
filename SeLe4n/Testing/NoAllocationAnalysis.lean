/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import Lean.Compiler.IR.CompilerM
import SeLe4n.Testing.BootEntryContract
import SeLe4n.Testing.CompiledReachAnalysis
open Lean IR

/-!
# Which allocations a kernel entry can make

The analysis behind `SeLe4n.Testing.NoAllocationCensus` (WS-SX SX53.3 part
3.7.5).  It reads the compiled IR the C is printed from (`declMapExt`, after
`ExpandResetReuse`, so a reuse is either a `reuse` or an explicit `isShared`
branch) and lists every site at which the code a kernel entry reaches can
allocate, by class:

* `fresh`: a constructor with fields, a string or a Nat literal past the
  scalar range, or a call that builds a new object (a fresh array or list);
* `closure`: a partial application (`pap`), which builds a closure;
* `boxedWord`: a 64-bit word or float boxed into an object;
* `arrayGrowth`: a call that grows an array, byte array or string;
* `bignum`: a call whose Nat result can pass the scalar range (an add,
  multiply, power or left shift, a `UInt64.toNat`, a `BitVec` built over a
  power of two), which then allocates a big number;
* `indirect`: an application of a closure (`ap`), whose code is not known
  here, so it fails closed;
* `copyIfShared`: an allocation made only when the value it rewrites is
  shared: a `reuse`, a constructor on the shared arm of an `isShared` test
  (or in a join point only that arm reaches), or a call that copies a shared
  array before writing it.  It is reported and does not fail
  (`SiteClass.fails`).

A site is keyed by the IR declaration it sits in.  The walk follows `fap` and
`pap` edges from the roots; a declaration with no parameters is a constant the
module initialiser computes once, at boot, so a reference to one is a read, not
a call.  A callee with no IR body (an `@[extern]`, or a library function whose
IR the environment does not carry) is classified by `leafClass`; one it does
not classify is a failure, never a leaf that allocates nothing.
-/

namespace SeLe4n.Testing.NoAllocationAnalysis

/-- The kinds of allocation site. -/
inductive SiteClass where
  | fresh | closure | boxedWord | arrayGrowth | bignum | indirect | copyIfShared
  | regionCell
  deriving DecidableEq, Repr, Hashable, Inhabited

def SiteClass.label : SiteClass → String
  | .fresh => "fresh" | .closure => "closure" | .boxedWord => "boxedWord"
  | .arrayGrowth => "arrayGrowth" | .bignum => "bignum" | .indirect => "indirect"
  | .copyIfShared => "copyIfShared" | .regionCell => "regionCell"

def SiteClass.all : List SiteClass :=
  [.fresh, .closure, .boxedWord, .arrayGrowth, .bignum, .indirect, .copyIfShared, .regionCell]

/-- Whether a site of this class fails the check (or is only reported). -/
def SiteClass.fails : SiteClass → Bool
  | .copyIfShared | .regionCell => false
  | _ => true

/-- One allocation site: the class, the IR declaration it sits in, and what it
builds or calls. -/
structure Site where
  cls : SiteClass
  decl : Name
  detail : String
  deriving Inhabited

/-- The hardware layer's bindings the kernel reaches, each classified by what
its Rust definition does (for an `AArch64` primitive, its body in
`aarch64_primitives.h`, one instruction): a binding returning a word or unit
allocates nothing;
`ffiEntryWordBuffer`, `ffiTrapContext` and `ffiStalledContext` hand back
persistent objects;
`ffiFpCaptureInto` rewrites the context it is handed in place and builds a
fresh one only when that context is shared (`scalar_words_into_lean`).  A
binding not listed is not classified, so a new one cannot inherit a contract
by its namespace. -/
def ffiClass (n : Name) : Option (List SiteClass) :=
  match n with
  | `SeLe4n.Platform.FFI.ffiFpCaptureInto => some [.copyIfShared]
  | `SeLe4n.Platform.FFI.ffiEntryWordBuffer | `SeLe4n.Platform.FFI.ffiTrapContext
  | `SeLe4n.Platform.FFI.ffiApplyPhysicalWrite | `SeLe4n.Platform.FFI.ffiCaptureUserWords
  | `SeLe4n.Platform.FFI.ffiFatalHaltAll
  | `SeLe4n.Platform.FFI.ffiLeaveRetiredTranslation
  | `SeLe4n.Platform.FFI.ffiFpLoadCommit | `SeLe4n.Platform.FFI.ffiFpStageContext
  | `SeLe4n.Platform.FFI.ffiIcMaintenance | `SeLe4n.Platform.FFI.ffiKernelHeapFreeBytes
  | `SeLe4n.Platform.FFI.ffiPerCoreIrqCount | `SeLe4n.Platform.FFI.ffiPerCoreSgiCount
  | `SeLe4n.Platform.FFI.ffiPerCoreSyscallCount | `SeLe4n.Platform.FFI.ffiPerCoreTimerTickCount
  | `SeLe4n.Platform.FFI.ffiRestoreCommit | `SeLe4n.Platform.FFI.ffiRestoreStageContext
  | `SeLe4n.Platform.FFI.ffiSendSgi | `SeLe4n.Platform.FFI.ffiShootdownAllocateRoundGeneration
  | `SeLe4n.Platform.FFI.ffiShootdownOnlineMask | `SeLe4n.Platform.FFI.ffiShootdownPublishBegin
  | `SeLe4n.Platform.FFI.ffiShootdownPublishCommit | `SeLe4n.Platform.FFI.ffiShootdownPublishSlot
  | `SeLe4n.Platform.FFI.ffiShootdownRoundLockRelease
  | `SeLe4n.Platform.FFI.ffiShootdownRoundLockTryAcquire
  | `SeLe4n.Platform.FFI.ffiShootdownSelfServiceRound | `SeLe4n.Platform.FFI.ffiShootdownWaitAllAcked
  | `SeLe4n.Platform.FFI.ffiStallAndCapture | `SeLe4n.Platform.FFI.ffiStalledContext
  | `SeLe4n.Platform.FFI.ffiStallIfChanged | `SeLe4n.Platform.FFI.ffiSwitchToThread
  | `SeLe4n.Platform.FFI.ffiSyscallReturnFrame | `SeLe4n.Platform.FFI.ffiTimerAdvanceTickCount
  | `SeLe4n.Kernel.Architecture.AArch64.currentCoreIndex
  | `SeLe4n.Kernel.Architecture.AArch64.readInstructionSetAttributes0
  | `SeLe4n.Kernel.Architecture.AArch64.readCurrentLevel
  | `SeLe4n.Kernel.Architecture.AArch64.dsbIsh | `SeLe4n.Kernel.Architecture.AArch64.dsbOsh
  | `SeLe4n.Kernel.Architecture.AArch64.isb
  | `SeLe4n.Kernel.Architecture.AArch64.tlbiVmalle1is
  | `SeLe4n.Kernel.Architecture.AArch64.tlbiVae1is
  | `SeLe4n.Kernel.Architecture.AArch64.tlbiAside1is
  | `SeLe4n.Kernel.Architecture.AArch64.tlbiVale1is
  | `SeLe4n.Kernel.Architecture.AArch64.tlbiVmalle1os
  | `SeLe4n.Kernel.Architecture.AArch64.tlbiVae1os
  | `SeLe4n.Kernel.Architecture.AArch64.tlbiAside1os
  | `SeLe4n.Kernel.Architecture.AArch64.tlbiVale1os => some []
  | _ => none

/-- **The region externs** (WS-UC UC9, D8): pure bindings the HAL implements by
sending this core's allocations to an object's untyped range around one
`@[export]`ed builder, which builds the object's cells there.  A call to one is
a `regionCell` site.  The builder each one runs is read off its Lean body
(`regionBuilderOf`), never listed. -/
def regionExterns : List Name := [`SeLe4n.Kernel.buildCarvedObject, `SeLe4n.Kernel.buildObjectRecord]

/-- The callees whose code the IR does not carry, classified by the classes of
site a call can make: `some []` allocates nothing, `none` is not classified
(and fails).  Every Nat operation that can return a big number is a `bignum`
site: one whose result can pass the scalar range, and one whose result is at
most an argument (`sub`, `div`, `mod`, `land`, `lor`, `shiftRight`), which
builds a new big number when an argument is one, since a big Nat can come from
a constant the boot computed as well as from a pinned site.  A library function
that applies a closure it is handed (a predicate, an equality, an element
function) is an `indirect` site as well, since the closure's code is not
known here. -/
def leafClass (n : Name) : Option (List SiteClass) :=
  if n.getPrefix == `SeLe4n.Platform.FFI || n.getPrefix == `SeLe4n.Kernel.Architecture.AArch64 then
    ffiClass n
  else if regionExterns.contains n then some [.regionCell]
  else match n with
  -- comparisons and fixed-width word arithmetic and conversions
  | `Nat.decEq | `Nat.decLt | `Nat.decLe
  | `UInt8.decEq | `UInt16.decEq | `UInt32.decEq | `UInt64.decEq | `UInt64.decLt
  | `UInt64.decLe | `USize.decEq | `USize.decLt
  | `UInt16.land | `UInt16.lor | `UInt16.shiftRight | `UInt16.shiftLeft | `UInt16.add | `UInt16.mul
  | `UInt16.decLt | `UInt16.decLe | `UInt16.toNat | `UInt16.toUInt64 | `UInt64.toUInt16
  | `UInt8.sub | `UInt8.add | `UInt8.decLt | `UInt8.decLe
  | `UInt32.sub | `UInt32.add | `UInt32.decLt | `UInt32.decLe
  | `UInt8.land | `UInt8.lor | `UInt64.land | `UInt64.lor | `UInt64.mod | `UInt64.div | `UInt64.sub | `UInt64.shiftLeft
  | `UInt64.shiftRight | `UInt64.complement | `UInt64.mul | `UInt64.add | `USize.add
  | `USize.mul | `USize.mod
  | `Bool.toUInt64 | `Bool.toUInt32 | `UInt32.land
  | `UInt8.ofNat | `UInt8.ofNatLT | `UInt16.ofNat | `UInt32.ofNat | `UInt64.ofNat
  | `UInt64.ofNatLT | `USize.ofNat | `UInt8.toUInt64 | `UInt32.toUInt64
  | `UInt64.toUInt8 | `UInt64.toUInt32 | `UInt64.toUSize | `USize.toUInt64 | `UInt8.toNat
  | `UInt32.toNat
  -- reads
  | `Array.getInternal | `Array.getInternalBorrowed | `Array.uget | `Array.size
  | `Array.usize | `Array.isEmpty._redArg
  | `ByteArray.get! | `ByteArray.uget | `ByteArray.size | `ByteArray.usize | `String.getUTF8Byte | `String.utf8ByteSize
  | `List.isEmpty._redArg | `List.lengthTR._redArg
  | `List.drop._redArg | `List.elem._at_.Lean.Meta.Occurrences.contains.spec_0
  | `ST.Prim.Ref.get | `ST.Prim.Ref.set | `ST.Prim.Ref.put | `ST.Prim.Ref.take
  | `Array.ugetBorrowed | `getObjTagNat
  | `instDecidableEqFin._boxed | `instInhabitedST._redArg._lam_0._boxed
  | `panicCore => some []
  -- Nat results that can be big numbers
  | `Nat.add | `Nat.mul | `Nat.pow | `Nat.shiftLeft | `UInt64.toNat
  | `Nat.sub | `Nat.div | `Nat.mod | `Nat.land | `Nat.lor | `Nat.shiftRight | `Nat.testBit
  | `BitVec.ofNat | `BitVec.not | `BitVec.twoPow => some [.bignum]
  -- library functions that apply a closure they are handed
  | `List.any._redArg | `List.elem._redArg | `Option.instDecidableEq._redArg
  | `instBEqOfDecidableEq._redArg._lam_0._boxed => some [.indirect]
  | `Array.ofFn._redArg | `List.eraseDupsBy._redArg => some [.fresh, .indirect]
  -- growth in place, or a copy when full
  | `Array.push | `ByteArray.push | `ByteArray.copySlice | `String.append
  | `List.foldl._at_.Array.appendList.spec_0._redArg => some [.arrayGrowth]
  -- new objects
  | `Array.mk | `Array.mkEmpty | `Array.replicate
  | `Array.append._redArg | `Array.extract._redArg | `Array.toList
  | `ByteArray.empty | `ByteArray.emptyWithCapacity | `ByteArray.mk | `List.range | `List.finRange
  | `List.reverse._redArg | `List.appendTR._redArg
  | `Nat.reprFast | `mkPanicMessageWithDecl => some [.fresh]
  -- a read that builds its answer: the `some` around a found element, and an
  -- empty array's `back!`, whose panic report (`lean_array_get_panic`) is a
  -- fresh string
  | `List.get?Internal._redArg | `Array.back!._redArg
  | `Array.get!Internal | `Array.get!InternalBorrowed => some [.fresh]
  -- a write that copies the array first when it is shared
  | `Array.set | `Array.uset | `Array.pop | `ByteArray.set! | `ByteArray.uset => some [.copyIfShared]
  | _ => none

/-- What one declaration's body contributes: its sites, the declarations it
calls whose bodies run (each with parameters), and the callees `leafClass`
does not classify. -/
structure DeclScan where
  sites : Array Site := #[]
  calls : Array Name := #[]
  unclassified : Array Name := #[]

/-- Every join point of `b`, by index. -/
partial def joinBodies (b : FnBody) (acc : Std.HashMap Nat FnBody) : Std.HashMap Nat FnBody :=
  match b with
  | .jdecl j _ v k => joinBodies k (joinBodies v (acc.insert j.idx v))
  | .case _ _ _ cs => cs.foldl (fun a alt => joinBodies alt.body a) acc
  | .ret _ | .jmp _ _ | .unreachable => acc
  | k => joinBodies k.body acc

/-- Every variable bound to an `isShared` result, every join point's
parameters, and every jump's arguments, over the whole of `b`. -/
partial def sharedFacts (b : FnBody) (acc : Std.HashSet Nat × Std.HashMap Nat (Array Param) ×
    Array (Nat × Array Arg)) : Std.HashSet Nat × Std.HashMap Nat (Array Param) ×
    Array (Nat × Array Arg) :=
  match b with
  | .vdecl x _ (.isShared _) k =>
    sharedFacts k (acc.1.insert x.idx, acc.2)
  | .jdecl j ys v k => sharedFacts k (sharedFacts v (acc.1, acc.2.1.insert j.idx ys, acc.2.2))
  | .case _ _ _ cs => cs.foldl (fun a alt => sharedFacts alt.body a) acc
  | .jmp j as => (acc.1, acc.2.1, acc.2.2.push (j.idx, as))
  | .ret _ | .unreachable => acc
  | k => sharedFacts k.body acc

/-- The variables that hold an `isShared` result: those bound to one, and the
join point parameters every jump fills with one.  From Lean 4.37 the compiler
expands a reuse itself and hands the `isShared` answer to the join point that
writes in place or copies, which then cases on its parameter. -/
def sharedFlags (b : FnBody) : Std.HashSet Nat := Id.run do
  let (direct, params, jmps) := sharedFacts b ({}, {}, #[])
  let mut flags := direct
  let mut changed := true
  while changed do
    changed := false
    for (j, ys) in params.toArray do
      for h : k in [0:ys.size] do
        let p := ys[k].x.idx
        if flags.contains p then continue
        let toJ := jmps.filter (·.1 == j)
        if !toJ.isEmpty && toJ.all (fun (_, as) => match as[k]? with
            | some (.var y) => flags.contains y.idx
            | _ => false) then
          flags := flags.insert p
          changed := true
  return flags

/-- Whether arm `alt` of a `case` on an `isShared` result runs when the value
is shared: the `true` constructor, or a default beside an explicit `false`. -/
def sharedArm (alts : Array Alt) : Alt → Bool
  | .ctor c _ => c.cidx == 1
  | .default _ => alts.any fun | .ctor c _ => c.cidx == 0 | _ => false

/-- The jumps of `b` (outside its own join point bodies), each with whether it
sits in shared context.  `shared` holds the variables bound to `isShared`. -/
partial def jumps (b : FnBody) (ctx : Bool) (shared : Std.HashSet Nat)
    (acc : Array (Nat × Bool)) : Array (Nat × Bool) :=
  match b with
  | .vdecl x _ e k =>
    jumps k ctx (match e with | .isShared _ => shared.insert x.idx | _ => shared) acc
  | .jdecl _ _ _ k => jumps k ctx shared acc
  | .case _ x _ cs => cs.foldl (fun a alt =>
      jumps alt.body (ctx || (shared.contains x.idx && sharedArm cs alt)) shared a) acc
  | .jmp j _ => acc.push (j.idx, ctx)
  | .ret _ | .unreachable => acc
  | k => jumps k.body ctx shared acc

/-- Each reached join point's context: `true` when every jump to it sits in
shared context.  A join point no jump reaches is absent. -/
partial def joinContexts (main : FnBody) (joins : Std.HashMap Nat FnBody)
    (flags : Std.HashSet Nat) : Std.HashMap Nat Bool := Id.run do
  let mut ctxOf : Std.HashMap Nat Bool := {}
  let mut work : Array (Nat × Bool) := jumps main false flags #[]
  while !work.isEmpty do
    let (j, c) := work.back!
    work := work.pop
    match ctxOf.get? j with
    | some old => if old && !c then
        ctxOf := ctxOf.insert j false
        if let some v := joins.get? j then work := jumps v false flags work
    | none =>
      ctxOf := ctxOf.insert j c
      if let some v := joins.get? j then work := jumps v c flags work
  return ctxOf

/-- Whether a box of a value of this type allocates (a 64-bit word or a
float; smaller scalars are tagged in the pointer). -/
def boxAllocates : IRType → Bool
  | .uint64 | .usize | .float | .float32 => true
  | _ => false

/-- The sites and calls of one body, skipping its join point bodies (each is
scanned on its own, in the context `joinContexts` gives it). -/
partial def scanBody (all : Std.HashMap Name Decl) (fn : Name) (b : FnBody) (ctx : Bool)
    (shared : Std.HashSet Nat) (s : DeclScan) (overwrite : Bool := false)
    (convert : Bool := false) : DeclScan :=
  match b with
  | .vdecl x ty e k =>
    let site (c : SiteClass) (d : String) (s : DeclScan) : DeclScan :=
      { s with sites := s.sites.push { cls := c, decl := fn, detail := d } }
    let s := match e with
      | .ctor i _ =>
        if i.isScalar then s
        else site (if ctx then .copyIfShared else .fresh) i.name.toString s
      | .reuse _ i _ _ => site .copyIfShared i.name.toString s
      | .pap c _ =>
        let s := { site .closure c.toString s with calls := s.calls.push c }
        match all.get? c with
        | some (.fdecl ..) => s
        | _ => match leafClass c with
          | some cs => cs.foldl (fun s cls => site cls c.toString s) s
          | none => { s with unclassified := s.unclassified.push c }
      | .ap .. => site .indirect "a closure application" s
      | .box t _ => if boxAllocates t then site .boxedWord (toString (format t)) s else s
      | .lit (.str _) => site .fresh "a string literal" s
      | .lit (.num n) => if ty.isObj && n ≥ 2 ^ 63 then site .bignum s!"the literal {n}" s else s
      | .fap c _ =>
        match all.get? c with
        | some (.fdecl _ ps _ _ _) => if ps.isEmpty then s else { s with calls := s.calls.push c }
        | _ =>
          if overwrite && c == ``ByteArray.copySlice then site .copyIfShared c.toString s
          else if convert && c == ``UInt64.toNat then s
          else match leafClass c with
          | some cs => cs.foldl (fun s cls => site cls c.toString s) s
          | none => { s with unclassified := s.unclassified.push c }
      | _ => s
    scanBody all fn k ctx (match e with | .isShared _ => shared.insert x.idx | _ => shared) s overwrite convert
  | .jdecl _ _ _ k => scanBody all fn k ctx shared s overwrite convert
  | .case _ x _ cs => cs.foldl (fun s alt =>
      scanBody all fn alt.body (ctx || (shared.contains x.idx && sharedArm cs alt)) shared s overwrite convert) s
  | .ret _ | .jmp _ _ | .unreachable => s
  | k => scanBody all fn k.body ctx shared s overwrite convert

/-- One declaration's scan: its body, then each join point a jump reaches, in
that join point's context.  `overwrite` says the declaration is a bounded
overwrite (`boundedOverwrites`): its one `ByteArray.copySlice` is then
copy-if-shared.  `convert` says it is a bounded conversion
(`boundedConversions`): its one `UInt64.toNat` then builds nothing. -/
def scanDecl (all : Std.HashMap Name Decl) (fn : Name) (body : FnBody)
    (overwrite : Bool := false) (convert : Bool := false) : DeclScan := Id.run do
  let joins := joinBodies body {}
  let flags := sharedFlags body
  let ctxOf := joinContexts body joins flags
  let mut s := scanBody all fn body false flags {} overwrite convert
  for (j, c) in ctxOf.toArray.qsort (·.1 < ·.1) do
    if let some v := joins.get? j then s := scanBody all fn v c flags s overwrite convert
  return s

/-! ## The bounded overwrite

`ByteArray.copySlice` grows its destination when the copy runs past its end,
so a call is `arrayGrowth`.  The one exception is read off the code, not
granted by name: an IR declaration whose whole body is
`ByteArray.copySlice src 0 dst off (ByteArray.size src) _` over its own three
parameters, in that order, and whose Lean declaration has exactly the type
`∀ (src dst : ByteArray) (off : Nat), off + src.size ≤ dst.size → ByteArray`,
the bound an explicit argument (not an `autoParam`, not an `optParam`).  Every
caller then supplies a proof that the copy ends inside `dst`, and the
runtime's copy (`byte_array_copy_slice` in `sele4n-lean-runtime`) keeps
`dst`'s size: it writes into `dst` when `dst` is not shared and copies it, at
its own size, when it is.  That is copy-if-shared.  Every other `copySlice`
stays growth. -/

/-- Whether `body`, over the parameters `ps`, is exactly the bounded
overwrite's compiled form: straight-line, ending in the return of
`ByteArray.copySlice ps[0] z ps[1] ps[2] n e`, where `z` is the literal 0 and
`n` is `ByteArray.size ps[0]`. -/
def overwriteShape (ps : Array Param) (body : FnBody) : Bool :=
  ps.size == 3 && go {} {} body
where
  /-- The walk down the straight line, collecting the zero literals and the
  source's size reads. -/
  go (zeros sizes : Std.HashSet Nat) : FnBody → Bool
    | .vdecl x _ (.lit (.num 0)) k => go (zeros.insert x.idx) sizes k
    | .vdecl x _ (.fap ``ByteArray.size #[.var y]) k =>
      go zeros (if y == ps[0]!.x then sizes.insert x.idx else sizes) k
    | .vdecl _ _ (.lit (.num _)) k => go zeros sizes k
    | .vdecl r _ (.fap ``ByteArray.copySlice #[.var a, .var z, .var d, .var o, .var n, .var _])
        (.ret (.var r')) =>
      r == r' && a == ps[0]!.x && d == ps[1]!.x && o == ps[2]!.x &&
        zeros.contains z.idx && sizes.contains n.idx
    | _ => false

/-- The IR declarations that are a bounded overwrite: the compiled form
`overwriteShape` reads, of a Lean declaration (the IR name, less a `_redArg`
suffix) whose type is alpha-equivalent to `expected`, the type the census
elaborates. -/
def boundedOverwrites (env : Environment) (all : Std.HashMap Name Decl) (expected : Lean.Expr) :
    Std.HashSet Name :=
  all.fold (init := {}) fun acc n d => match d with
    | .fdecl _ ps _ body _ =>
      let lean := match n with | .str p "_redArg" => p | _ => n
      match env.find? lean with
      | some ci => if overwriteShape ps body && ci.type.eqv expected then acc.insert n else acc
      | none => acc
    | _ => acc

/-! ## The bounded conversion

`UInt64.toNat` builds a heap number when the word is at least `2 ^ 63`, the
small-number limit on the 64-bit target, so a call is `bignum`.  The one
exception is read off the code, not granted by name: an IR declaration whose
whole body is `UInt64.toNat` of its first parameter, returned, and whose Lean
declaration has exactly the type `∀ (w : UInt64), w.toNat < 2 ^ 62 → Nat`, the
bound an explicit argument.  Every caller then supplies a proof that the word
is below `2 ^ 62`, so the number is a scalar.  Every other `UInt64.toNat`
stays `bignum`, and so does this body under any other bound. -/

/-- Whether `body`, over the parameters `ps`, is exactly the bounded
conversion's compiled form: the return of `UInt64.toNat ps[0]`, the bound's
parameter, if the IR keeps it, irrelevant. -/
def conversionShape (ps : Array Param) (body : FnBody) : Bool :=
  (ps.size == 1 || (ps.size == 2 && ps[1]!.ty == .erased)) &&
  match body with
  | .vdecl r _ (.fap ``UInt64.toNat #[.var a]) (.ret (.var r')) => r == r' && a == ps[0]!.x
  | _ => false

/-- The IR declarations that are a bounded conversion: the compiled form
`conversionShape` reads, of a Lean declaration (the IR name, less a `_redArg`
suffix) whose type is alpha-equivalent to `expected`, the type the census
elaborates. -/
def boundedConversions (env : Environment) (all : Std.HashMap Name Decl) (expected : Lean.Expr) :
    Std.HashSet Name :=
  all.fold (init := {}) fun acc n d => match d with
    | .fdecl _ ps _ body _ =>
      let lean := match n with | .str p "_redArg" => p | _ => n
      match env.find? lean with
      | some ci => if conversionShape ps body && ci.type.eqv expected then acc.insert n else acc
      | none => acc
    | _ => acc

/-- The walk from `roots`: every declaration with parameters reached through
`fap` and `pap`, scanned once. -/
def walk (all : Std.HashMap Name Decl) (roots : Array Name)
    (overwrites : Std.HashSet Name := {}) (conversions : Std.HashSet Name := {}) :
    Std.HashSet Name × DeclScan := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut out : DeclScan := {}
  let mut work := roots.toList
  while !work.isEmpty do
    let c := work.head!
    work := work.tail!
    if seen.contains c then continue
    seen := seen.insert c
    match all.get? c with
    | some (.fdecl _ ps _ body _) =>
      if ps.isEmpty then continue
      let s := scanDecl all c body (overwrites.contains c) (conversions.contains c)
      out := { sites := out.sites ++ s.sites, calls := out.calls,
               unclassified := out.unclassified ++ s.unclassified }
      work := s.calls.toList ++ work
    | _ => pure ()
  return (seen, out)

/-- The failing sites counted by class and declaration, sorted: the shape the
pin holds. -/
def tally (sites : Array Site) : Array (String × String × Nat) := Id.run do
  let mut m : Std.HashMap (String × String) Nat := {}
  for x in sites do
    if x.cls.fails then
      let k := (x.cls.label, x.decl.toString)
      m := m.insert k (m.getD k 0 + 1)
  let rows := m.toArray.map fun ((c, d), n) => (c, d, n)
  return rows.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)

/-- The pinned rows that differ from the found ones, both ways: a row found
and not pinned (or pinned with another count) fails, and so does a pin that no
longer holds, so the pin only ever states what the code does. -/
def reconcile (found pins : Array (String × String × Nat)) : Array String := Id.run do
  let key (r : String × String × Nat) := (r.1, r.2.1)
  let pinned : Std.HashMap (String × String) Nat := pins.foldl (fun m r => m.insert (key r) r.2.2) {}
  let foundAt : Std.HashMap (String × String) Nat := found.foldl (fun m r => m.insert (key r) r.2.2) {}
  let mut out := #[]
  if pinned.size != pins.size then out := out.push "a pin row is listed twice"
  for r in found do
    match pinned.get? (key r) with
    | none => out := out.push s!"not pinned: {r.1} {r.2.1} ({r.2.2})"
    | some n => if n != r.2.2 then out := out.push s!"pinned {n}, found {r.2.2}: {r.1} {r.2.1}"
  for r in pins do
    unless foundAt.contains (key r) do out := out.push s!"pinned, no longer found: {r.1} {r.2.1}"
  return out

/-- An expression under its leading lambdas. -/
def stripLambdas : Lean.Expr → Lean.Expr
  | .lam _ _ b _ => stripLambdas b
  | e => e

/-- The builder a region extern runs: its Lean body, under its binders, must be
an application of a constant that carries `@[export]`, and the extern must
carry `@[extern]`.  Anything else answers `none`, which the census refuses. -/
def regionBuilderOf (env : Environment) (ext : Name) : Option Name := do
  guard (isExtern env ext)
  let ci ← env.find? ext
  let v ← ci.value?
  let f := (stripLambdas v).getAppFn
  let b ← f.constName?
  guard (exportAttr.getParam? env b).isSome
  return b

/-- The builders the region externs run (`regionBuilderOf`), each found. -/
def regionBuilders (env : Environment) : Array Name :=
  (regionExterns.filterMap (regionBuilderOf env)).toArray

/-- The kernel entries: each `@[export]` of the kernel image's modules, less the
boot entries and the region externs' builders (which the census walks on their
own, `regionBuilders`). -/
def kernelEntries (env : Environment) : Array Name := Id.run do
  let image := (CompiledReachAnalysis.moduleClosure env #[`SeLe4n, `SeLe4n.Platform.Staged]).filter
    fun m => m.getRoot == `SeLe4n && !(`SeLe4n.Testing).isPrefixOf m
  let boot := SeLe4n.Testing.BootEntryContract.bootEntries.map (·.symbol)
  let names := env.header.moduleNames
  let mut roots := #[]
  for i in [0:names.size] do
    if image.contains names[i]! then
      for (n, sym) in exportAttr.ext.getModuleEntries env i do
        unless boot.contains sym || (regionBuilders env).contains n do roots := roots.push n
  return roots

end SeLe4n.Testing.NoAllocationAnalysis
