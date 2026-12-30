/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Testing.CarveRegionHost
import Lean
import SeLe4n.Testing.CompiledReachAnalysis
import SeLe4n.Testing.CompiledReachWitnesses
import SeLe4n.Testing.CompiledSourceListing
import SeLe4n.Testing.PureExternSites
open Lean SeLe4n.Testing.CompiledReachAnalysis SeLe4n.Testing.CompiledSourceListing
open SeLe4n.Testing.PureExternSites (pureExternSites pureExternAllowed)

/-!
# The compiled-reach gate

Reconciles, both ways, the compiled IR declarations of the kernel image's
modules that no root reaches (D69) against the pin file (`--pins`): class (1) is the kernel image's `@[export]` and `[init]`
declarations, read from the attributes; class (2) is `main` and the roots of
the `lean_exe` root modules (`--exe`, read from their `.olean`s) and of every
other package module the probe libraries (`--lib`) and the suites import.
Kernel code reached by nothing, and kernel code reached only from class (2)
(with a reason), must be on the pin file, keyed by the Lean constant each
declaration was compiled from, and every pin must still be so: the pins only
shrink (D70).  The standalone copies of
`@[inline]` and `@[macro_inline]` definitions and the compiler-derived copies
(compiled from a constant a reached declaration's code names before
optimisation) are exempt.  So is compile-time code: an IR declaration compiled
from a constant Lean itself marks `meta` (`isMarkedMeta`: a tactic's syntax and
macro rules, an autoParam binder's tactic script), which only the elaborator
runs.  The class rests on Lean's marking alone, so anything it does not mark
stays unreached; compile-time code a kernel-image root reaches fails the gate,
and `--symbols` lists its symbols for the image check, which refuses them.
The eliminators Lean generates and compiles for every inductive type
(`T.ctorElim`, `T.ctor.elim`, which it marks `isAuxRecursor`) are exempt the
same way: no option turns them off, and the image check refuses them too.
So are the adapters Lean emits for a foreign function (`f._boxed` of an
`@[extern]` constant, which it marks `isExtern`): the function is the HAL's,
the adapter is generated whether or not any Lean code calls it, and the image
check refuses any that survives.  The constructor-index decoder Lean's `DecidableEq`
derivation writes for an enumeration type (`T.ofNat`, recognised by the theorem
`T.ofNat_ctorIdx` the derivation adds beside it) is exempt on the same terms:
the derivation compiles it and no code calls it, since the decision procedure
compares indices.

No boot builder is reachable after boot.  The gate walks the IR call graph a
second time from the post-boot roots alone, every kernel-image `@[export]`
other than the `lean_kernel_main*` boot entries (`envPostBootRoots`: the
secondary-core start, the syscall, fault and interrupt entries, the timer
tick, the reschedule and the cross-core call), and fails on every boot builder
it reaches.  A boot builder is derived from its type, not listed: a compiled
declaration whose type names a boot-state type (`bootStateTypes`:
`IntermediateState` and `PlatformConfig`, which only boot builds and reads),
through type definitions and structure fields (`bootBuildersIn`).  A reached
declaration the environment cannot type fails the gate too.

A test executable can run kernel code without calling it: the compiler inlines
a small definition, a decision instance or a closed constant into the suite, and
the suite's compiled code no longer names it.  The driver therefore runs the
gate once per executable with `--exe-named M`, in an environment of that module
and its imports alone (no one environment imports them all, since each declares
`main`), and collects what the code it runs names before optimisation; a
declaration otherwise reached by nothing that a suite names this way is kernel
code reached only from class (2) (`--exe-named-file`; a witness holds it).

`scripts/check_compiled_reach.py` derives `--exe` and `--lib` from
`lakefile.toml`.  `--symbols FILE` writes the C symbols of every kernel-image
IR declaration outside the kernel-image roots' call graph, the exempt copies
included, with the declaration each belongs to, which
`scripts/check_kernel_image_survivors.py` holds the linked images to.
`--print` lists each class.  `--source FILE` writes the Lean source compiled
into the image (`CompiledSourceListing`): the roots, how many IR declarations
they reach and how many of those lie outside the package, and each production
source declaration they reach or whose body the compiler inlined into what
they reach, once, with its lines; a declaration it cannot place fails the gate.
-/

def coreCtx : Core.Context := { fileName := "<compiled-reach gate>", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000, options := maxRecDepth.set {} 100000 }

def witnessModule : Name := `SeLe4n.Testing.CompiledReachWitnesses

/-- Whether a declared type, past its binders, is a `BaseIO` action.

Lean treats an extern of any other type as a pure function: it may hoist a call
that takes no argument to a constant read once, and delete a call whose result
nothing uses.  A kernel extern reads or writes the machine, so each call must
stay where it is written, which only the `BaseIO` world token guarantees. -/
partial def resultIsBaseIO : Expr → Bool
  | .forallE _ _ b _ => resultIsBaseIO b
  | .mdata _ b => resultIsBaseIO b
  | t => t.getAppFn.isConstOf ``BaseIO

/-- The `@[extern]` constants of the modules `inModule` accepts: how many there
are, and those whose type is not a `BaseIO` action, read from the environment's
own extern attribute rather than from the source text.  A pure extern stands
only when `allowed` names it and it carries `@[never_extract]`
(`pureExternAllowed`); its call sites are then read one by one. -/
def externEffects (env : Environment) (inModule : Name → Bool) (allowed : Array Name) :
    Nat × Array Name :=
  env.constants.fold (init := (0, #[])) fun (k, bad) n ci =>
    match env.getModuleIdxFor? n with
    | some i =>
      if isExtern env n && inModule env.header.moduleNames[i.toNat]! then
        (k + 1, if resultIsBaseIO ci.type || pureExternAllowed env allowed n then bad else bad.push n)
      else (k, bad)
    | none => (k, bad)

/-- WS-UC UC9: **the closed list of pure kernel externs**, each with the
argument positions that must come from run-time values and its child id's:
the region builder, whose base (0) and child id (2) do, and (WS-UC UC10) the
record table's builder, whose child id (0) and index (2) do.  Each must carry
`@[never_extract]`, and every call site is read (`PureExternSites`). -/
def pureKernelExterns : Array (Name × Array Nat × Nat) :=
  #[(`SeLe4n.Kernel.buildCarvedObject, #[0, 2], 2), (`SeLe4n.Kernel.buildObjectRecord, #[0, 2], 0)]

/-- The IR declarations of the modules `inModule` accepts. -/
def irDeclsIn (env : Environment) (inModule : Name → Bool) : Array IR.Decl := Id.run do
  let mut out := #[]
  for i in [0:env.header.moduleNames.size] do
    if inModule env.header.moduleNames[i]! then
      out := out ++ IR.declMapExt.getModuleEntries env i
  return out

/-! ## TLB maintenance routing, read from the compiled code

Which compiled code may issue a TLBI is decided here, over the IR, rather than
over the source text: a source scanner always has one more way around it (a
helper beside the primitives, a second binding to the same C function, barriers
written before the instruction).  The kinds of the primitives header's
functions come from `scripts/check_tlbi_broadcast_discipline.py`, which reads
the header (`--tlbi-header-kinds FILE`, one `function kind` per line).  An
extern is a TLBI when its C text calls a header function that emits one; one
whose text calls a `sele4n_prim_` function the header does not define is
refused, since it cannot be classified.  Then only the dispatcher's compiled
code may name a TLBI extern (or its boxed adapter), and every path through the
dispatcher leaves a retired address space before each TLBI and follows it at
once with the DSB over its domain and an ISB. -/

section TlbiRouting
open Lean.IR

/-- What a header function's body emits. -/
inductive PrimKind | tlbiInner | tlbiOuter | dsbInner | dsbOuter | isb | other
  deriving BEq, Repr

def PrimKind.ofString? : String → Option PrimKind
  | "tlbi-is" => some .tlbiInner | "tlbi-os" => some .tlbiOuter
  | "dsb-ish" => some .dsbInner | "dsb-osh" => some .dsbOuter
  | "isb" => some .isb | "other" => some .other | _ => none

/-- The C text an `@[extern]` constant's call compiles to. -/
def externCText (env : Environment) (n : Name) : Option String :=
  (getExternAttrData? env n).bind fun d => d.entries.findSome? fun
    | .inline _ s => some s | .standard _ s => some s | _ => none

/-- Every `sele4n_prim_` identifier a C text names. -/
def primNames (s : String) : Array String := Id.run do
  let mut out := #[]
  for part in (s.splitOn "sele4n_prim_").drop 1 do
    let ident := part.takeWhile (fun c => c.isAlphanum || c == '_')
    out := out.push ("sele4n_prim_" ++ ident.toString)
  return out

/-- The routing facts the rule reads: each classified extern's kind, and the
externs that could not be classified. -/
structure TlbiExterns where
  kinds : Std.HashMap Name PrimKind := {}
  unknown : Array (Name × String) := #[]

/-- The kind of an extern's C text by the header functions it calls, or the
reason it cannot be classified.  A mnemonic written into the text itself is
`scripts/check_tlbi_broadcast_discipline.py`'s to refuse: only the primitives
header may emit one. -/
def classifyText (header : Std.HashMap String PrimKind) (s : String) : Except String PrimKind := do
  let mut kinds : Array PrimKind := #[]
  for f in primNames s do
    match header.get? f with
    | some k => kinds := kinds.push k
    | none => throw s!"calls `{f}`, which the primitives header does not define"
  let maint := kinds.filter (· != .other)
  if maint.size > 1 then throw "calls more than one maintenance function"
  return maint[0]?.getD .other

/-- Classify every extern of the environment (`classifyText`). -/
def classifyTlbiExterns (env : Environment) (header : Std.HashMap String PrimKind) :
    TlbiExterns := Id.run do
  let mut t : TlbiExterns := {}
  for (n, _) in env.constants.toList do
    let some s := externCText env n | continue
    match classifyText header s with
    | .ok k => t := { t with kinds := t.kinds.insert n k }
    | .error e => t := { t with unknown := t.unknown.push (n, e) }
  return t

def PrimKind.isTlbi : PrimKind → Bool | .tlbiInner | .tlbiOuter => true | _ => false

/-- The extern a callee name reaches: itself, or the extern its boxed adapter
wraps. -/
def unboxed (n : Name) : Name :=
  match n with | .str p "_boxed" => p | _ => n

/-- Every IR declaration other than `dispatcher` (and an extern's own boxed
adapter) that names a TLBI extern, with the extern. -/
def tlbiCallersOutside (decls : Std.HashMap Name Decl) (kinds : Std.HashMap Name PrimKind)
    (dispatcher : Name) : Array (Name × Name) := Id.run do
  let mut out := #[]
  for (n, d) in decls.toList do
    let .fdecl _ _ _ b _ := d | continue
    if n == dispatcher then continue
    for c in SeLe4n.Testing.StateHoldAnalysis.callees b #[] do
      let e := unboxed c
      if (kinds.get? e).any PrimKind.isTlbi && !(unboxed n == e && c == e) then
        out := out.push (n, e)
  return out

/-- Each straight-line call sequence through a body, or `none` when the body
has a join point (its paths are then no sequences, so the rule refuses it). -/
partial def callPaths (b : FnBody) (acc : Array Name) : Option (Array (Array Name)) :=
  match b with
  | .vdecl _ _ e k =>
    callPaths k (match e with | .fap c _ | .pap c _ => acc.push c | _ => acc)
  | .jdecl .. | .jmp .. => none
  | .case _ _ _ cs => cs.foldlM (fun a alt => (a ++ ·) <$> callPaths alt.body acc) #[]
  | .ret _ | .unreachable => some #[acc]
  | k => callPaths k.body acc

/-- What is wrong with each path of the dispatcher's body. -/
def dispatcherPathProblems (decls : Std.HashMap Name Decl) (kinds : Std.HashMap Name PrimKind)
    (dispatcher leave : Name) : Array String := Id.run do
  let some (.fdecl _ _ _ b _) := decls.get? dispatcher
    | return #[s!"`{dispatcher}` has no compiled body"]
  let some paths := callPaths b #[]
    | return #[s!"`{dispatcher}` has a join point: its paths cannot be read as call sequences"]
  let kindOf (c : Name) : PrimKind := (kinds.get? (unboxed c)).getD .other
  let mut out := #[]
  let mut issued := 0
  for p in paths do
    let mut left := false
    for i in [0:p.size] do
      let c := p[i]!
      if c == leave then left := true
      let k := kindOf c
      unless k.isTlbi do continue
      issued := issued + 1
      unless left do out := out.push s!"`{dispatcher}` issues `{c}` without `{leave}` before it"
      left := false
      let dsb := if k == .tlbiOuter then PrimKind.dsbOuter else .dsbInner
      unless (p[i+1]?.map kindOf) == some dsb && (p[i+2]?.map kindOf) == some .isb do
        out := out.push s!"`{dispatcher}` issues `{c}` not followed at once by its DSB and an ISB \
          (then {p[i+1]?} {p[i+2]?})"
  -- a failed derivation is not an empty one
  if issued == 0 then out := out.push s!"`{dispatcher}` never issues a TLBI"
  return out

/-- The routing rule's witnesses, on IR built here: the clean dispatcher passes,
and each way around the rule fails. -/
def tlbiRoutingWitnesses : Array String × Nat := Id.run do
  let leave := `w.leave
  let call (cs : List Name) : FnBody :=
    cs.foldr (fun c k => .vdecl ⟨1⟩ .object (.fap c #[]) k) (.ret (.var ⟨1⟩))
  let fn (n : Name) (b : FnBody) : Decl := .fdecl n #[] .object b { maxJp := 0, maxVar := 1 }
  let kinds : Std.HashMap Name PrimKind := Std.HashMap.ofList
    [(`w.tlbi, .tlbiInner), (`w.tlbiOs, .tlbiOuter), (`w.dsb, .dsbInner), (`w.dsbOs, .dsbOuter), (`w.isb, .isb)]
  let one (b : FnBody) : Std.HashMap Name Decl := ({} : Std.HashMap Name Decl).insert `w.disp (fn `w.disp b)
  let probs (b : FnBody) := dispatcherPathProblems (one b) kinds `w.disp leave
  let mut out := #[]
  let mut ran := 0
  ran := ran + 1
  unless (probs (call [leave, `w.tlbi, `w.dsb, `w.isb])).isEmpty do
    out := out.push s!"witness TLB maintenance routing: the clean dispatcher was refused: {probs (call [leave, `w.tlbi, `w.dsb, `w.isb])}"
  for (what, b) in [("barriers before the TLBI", call [leave, `w.dsb, `w.isb, `w.tlbi]),
      ("the ISB before the DSB", call [leave, `w.tlbi, `w.isb, `w.dsb]),
      ("no leave before the TLBI", call [`w.tlbi, `w.dsb, `w.isb]),
      ("an inner DSB after an outer TLBI", call [leave, `w.tlbiOs, `w.dsb, `w.isb]),
      ("a join point", .jdecl ⟨0⟩ #[] (call [leave, `w.tlbi, `w.dsb, `w.isb]) (.jmp ⟨0⟩ #[])),
      ("a dispatcher that issues no TLBI", call [leave])] do
    ran := ran + 1
    if (probs b).isEmpty then out := out.push s!"witness TLB maintenance routing: {what} passed"
  -- only the dispatcher names a TLBI extern; an extern's own adapter may
  let decls : Std.HashMap Name Decl := Std.HashMap.ofList
    [(`w.disp, fn `w.disp (call [leave, `w.tlbi, `w.dsb, `w.isb])),
     (`w.tlbi._boxed, fn `w.tlbi._boxed (call [`w.tlbi])),
     (`w.helper, fn `w.helper (call [`w.tlbiOs])),
     (`w.closure, fn `w.closure (.vdecl ⟨1⟩ .object (.pap `w.tlbi._boxed #[]) (.ret (.var ⟨1⟩)))),
     (`w.plain, fn `w.plain (call [`w.dsb, `w.isb]))]
  let outside := tlbiCallersOutside decls kinds `w.disp
  ran := ran + 1
  unless outside.size == 2 && outside.contains (`w.helper, `w.tlbiOs) && outside.contains (`w.closure, `w.tlbi) do
    out := out.push s!"witness TLB maintenance routing: callers outside the dispatcher {outside}, expected the helper and the closure"
  -- an extern text is classified by the header, and refused when it cannot be
  let header : Std.HashMap String PrimKind := Std.HashMap.ofList
    [("sele4n_prim_tlbi_vae1is", .tlbiInner), ("sele4n_prim_isb", .isb)]
  ran := ran + 1
  unless (classifyText header "sele4n_prim_tlbi_vae1is(#1)" matches .ok .tlbiInner) &&
      (classifyText header "sele4n_prim_isb()" matches .ok .isb) &&
      (classifyText header "lean_uint8_to_nat(#1)" matches .ok .other) &&
      (classifyText header "sele4n_prim_tlbi_vae1os(#1)" matches .error _) &&
      (classifyText header "(sele4n_prim_isb(), sele4n_prim_tlbi_vae1is(#1))" matches .error _) do
    out := out.push "witness TLB maintenance routing: an extern text was misclassified"
  return (out, ran)

end TlbiRouting

/-- The witnesses (`CompiledReachWitnesses`): the module's compiled IR classified
with its `@[export]` as class (1) and `classTwoRoot` as class (2), each
declaration's class compared with the one its name states, and `reconcile` and
`readPins` run on planted pins.  Returns the failures and the witnesses run. -/
def runWitnesses (env : Environment) : CoreM (Array String × Nat) := do
  let W := witnessModule
  let some i := env.getModuleIdx? W | return (#[s!"{W} is not imported"], 0)
  let decls := compiledIn env (({} : Std.HashSet Name).insert W)
  let c ← classify env decls (envModuleRoots env i) #[({}, #[W ++ `classTwoRoot])]
    (({} : Std.HashSet Name).insert (W ++ `exeInlinedHelper))
  let mut out := #[]
  let mut ran := 0
  let classOf (n : Name) : String :=
    if c.imageReach.contains n then "reached" else if c.inlineCopies.contains n then "inline"
    else if c.derived.contains n then "derived"
    else if c.compileTime.contains n then "compileTime"
    else if c.eliminators.contains n then "eliminator"
    else if c.externAdapters.contains n then "extern"
    else if c.enumDecoders.contains n then "enumDecoder"
    else if c.classTwoOnly.any (·.1 == n) then "class2"
    else if c.unreached.any (·.1 == n) then "unreached" else "absent"
  for (n, want) in [(`witnessRoot, "reached"), (`reachedHelper, "reached"),
      (`applyTwice, "derived"), (`weightAdd, "derived"), (`inlined, "inline"), (`classTwoRoot, "class2"),
      (`classTwoHelper, "class2"), (`exeInlinedHelper, "class2"), (`unreachedDef, "unreached"),
      (`compileTimeSyntax, "compileTime"), (`compileTimeScript._auto_1, "compileTime"),
      (`compileTimeCaller, "reached"), (`Shape.ctorElim, "eliminator"),
      (`Shape.line.elim, "eliminator"), (`foreignWitness._boxed, "extern"),
      (`Shape.ofNat, "enumDecoder")] do
    ran := ran + 1
    let got := classOf (W ++ n)
    if got != want then out := out.push s!"witness {n}: classified {got}, expected {want}"
  -- the source listing folds the reached IR back to the declarations written
  -- here, each once, with ranges inside this module's lines
  let inl ← namedBeforeOptimisation (c.imageReach.fold (fun (a : Array Name) n => a.push (baseOf env n)) #[])
  let src ← compiledSource env (envModuleRoots env i) c.imageReach inl (· == W)
  ran := ran + 1
  let listedNames := src.decls.map (·.name)
  let want := #[`witnessRoot, `reachedHelper, `applyTwice, `inlined, `weightAdd, `compileTimeCaller,
    `compileTimeHelper, `buildBootWitness, `bootEntryWitness, `postBootWitness].map (W ++ ·)
  unless src.failures.isEmpty && listedNames.size == want.size && want.all listedNames.contains &&
      src.decls.all (fun d => d.module == W && 0 < d.startLine && d.startLine ≤ d.endLine &&
        d.inlined == (#[`inlined, `weightAdd].map (W ++ ·)).contains d.name) &&
      0 < src.reached do
    out := out.push s!"witness source listing: {listedNames} ({src.failures}), expected {want}"
  -- compile-time code a kernel root reaches is refused, not exempt
  ran := ran + 1
  unless c.compileTimeReached.contains (W ++ `compileTimeHelper) && c.compileTimeReached.size == 1 do
    out := out.push s!"witness compileTimeHelper: compile-time code reached from a root was not refused \
      ({c.compileTimeReached})"
  -- the boot-builder rule: the boot entry is no post-boot root, the post-boot
  -- root routed through a boot builder is refused, and the builder alone
  ran := ran + 1
  let post := envPostBootRoots env i
  let (hits, untyped) := bootBuildersIn env #[W ++ `BootWitnessState]
    (irReach (allIRDecls env) {} post)
  unless !post.contains (W ++ `bootEntryWitness) && post.contains (W ++ `postBootWitness) &&
      !hits.isEmpty && hits.all (·.2 == W ++ `buildBootWitness) && untyped.isEmpty do
    out := out.push s!"witness boot builder: post-boot roots {post}, builders {hits}, untyped {untyped}"
  -- an extern that is no `BaseIO` action is refused: the witness module's
  -- one pure foreign function is found, and nothing else is
  ran := ran + 1
  let (kw, badW) := externEffects env (· == W) #[W ++ `siteWitness, W ++ `listedNoAttrWitness]
  unless kw == 3 && badW.size == 2 && badW.contains (W ++ `foreignWitness) &&
      badW.contains (W ++ `listedNoAttrWitness) do
    out := out.push s!"witness extern effect: {kw} externs, refused {badW}, expected \
      [foreignWitness, listedNoAttrWitness]"
  -- the call sites of a listed pure extern: the run-time site is accepted,
  -- the closed, literal and doubled ones refused, and nothing else is found
  ran := ran + 1
  let sites := pureExternSites (irDeclsIn env (· == W)) (W ++ `siteWitness) #[0, 1] 1
  let refused := sites.filter (!·.problems.isEmpty) |>.map (·.decl)
  let wantRefused := #[`closedSiteWitness, `literalSiteWitness, `twiceSiteWitness].map (W ++ ·)
  unless sites.any (fun s => s.decl == W ++ `goodSiteWitness && s.problems.isEmpty) &&
      wantRefused.all refused.contains && refused.all wantRefused.contains do
    out := out.push s!"witness pure extern sites: refused {refused}, expected {wantRefused}"
  -- the pins both ways: a found constant not pinned, a pin no longer found
  let r := reconcile "w" #[`a, `b] #["b", "c"]
  ran := ran + 1
  unless r.any (·.endsWith "not pinned: a") && r.any (·.endsWith "no longer so: c") && r.size == 2 do
    out := out.push s!"witness reconcile: {r}"
  ran := ran + 1
  unless (reconcile "w" #[`a] #["a", "a"]).size == 1 do out := out.push "witness reconcile: a doubled pin passed"
  ran := ran + 1
  match Json.parse "{\"unreached\":[],\"classTwoOnly\":[{\"constant\":\"x\",\"reason\":\" \"}]}" >>= readPins with
  | .ok _ => out := out.push "witness readPins: a class-(2) pin without a reason was read"
  | .error _ => pure ()
  return (out, ran)

def argsAfter (args : List String) (flag : String) : List String :=
  ((args.dropWhile (· != flag)).drop 1).takeWhile (!·.startsWith "--")

/-- The one compiled function that may issue a TLBI, and the call that leaves
an address space the flush retires before each. -/
def tlbiDispatcher : Name := `SeLe4n.Platform.FFI.ffiTlbiForSharing
/-- See `tlbiDispatcher`. -/
def tlbiLeave : Name := `SeLe4n.Platform.FFI.ffiLeaveRetiredTranslation

/-- The boot-state types: what boot builds and reads, and nothing after boot.
A compiled declaration whose type names one is a boot builder (`bootBuildersIn`),
and no post-boot root may reach it. -/
def bootStateTypes : Array Name := #[`SeLe4n.Model.IntermediateState, `SeLe4n.Platform.Boot.PlatformConfig]

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  -- `importModules (loadExts := true)` runs the imported modules' extension
  -- initializers, which Lean allows only once this is called.
  enableInitializersExecution
  -- `--exe-named M`: the constants the code a test executable's root module
  -- `M` runs names before optimisation, one per line.  The executable is no
  -- module the gate's own environment can import beside the others (each
  -- declares its own `main`), so the driver runs this once per executable, in
  -- an environment of that module and its imports alone.
  if let some m := (argsAfter args "--exe-named").head? then
    let m := m.toName
    let env ← importModules #[{ module := m }] {} (loadExts := true)
    let some i := env.getModuleIdx? m
      | IO.eprintln s!"{m}: not imported"; return 1
    let roots := envModuleRoots env i.toNat
    if roots.isEmpty then IO.eprintln s!"{m}: no root (main, @[export], [init]) read"; return 1
    let r := irReach (allIRDecls env) {} roots
    let bases := r.fold (fun (a : Array Name) n => a.push (baseOf env n)) #[]
    let (named, _) ← (namedBeforeOptimisation bases).toIO coreCtx { env }
    for n in named do IO.println n
    return 0
  let exes := (argsAfter args "--exe").map String.toName
  let libs := (argsAfter args "--lib").map String.toName
  let pinPath := (argsAfter args "--pins").head?
  let mut failures : Array String := #[]
  -- a failed derivation is not an empty one
  if exes.isEmpty then failures := failures.push "no lean_exe root module given"
  if libs.isEmpty then failures := failures.push "no probe library root given"
  let mut pins : Array String × Array (String × String) := (#[], #[])
  match pinPath with
  | none => failures := failures.push "no pin file given (--pins)"
  | some f =>
    match Json.parse (← IO.FS.readFile f) >>= readPins with
    | .ok p => pins := p
    | .error e => failures := failures.push s!"{f}: {e}"
  let mut others : Array (Std.HashMap Name IR.Decl × Array Name) := #[]
  let mut imports : Array Name := #[`SeLe4n, witnessModule] ++ libs.toArray
  for m in exes do
    let (ds, roots, imps) ← readExeModule m
    if roots.isEmpty then failures := failures.push s!"{m}: no root (main, @[export], [init]) read"
    others := others.push (ds.foldl (fun a d => a.insert d.name d) {}, roots)
    imports := imports ++ imps
  let env ← importModules (imports.map ({ module := · })) {} (loadExts := true)
  let image := (moduleClosure env #[`SeLe4n]).filter (·.getRoot == `SeLe4n)
  let names := env.header.moduleNames
  let mut imageRoots : Array Name := #[]
  let mut postBootRoots : Array Name := #[]
  let mut libRoots : Array (Name × Nat) := #[]
  for i in [0:names.size] do
    let m := names[i]!
    if image.contains m then
      imageRoots := imageRoots ++ envModuleRoots env i
      postBootRoots := postBootRoots ++ envPostBootRoots env i
    else if m.getRoot == `SeLe4n && m != witnessModule then
      others := others.push ({}, envModuleRoots env i)
      libRoots := libRoots ++ (envModuleRoots env i).map (·, i)
  if imageRoots.isEmpty then failures := failures.push "no kernel-image root derived"
  let decls := compiledIn env image
  let mut exeNamed : Std.HashSet Name := {}
  match (argsAfter args "--exe-named-file").head? with
  | none => failures := failures.push "no test-executable names given (--exe-named-file)"
  | some f =>
    let ls := (← IO.FS.lines f).filter (· ≠ "")
    -- a failed derivation is not an empty one
    if ls.isEmpty then failures := failures.push s!"{f}: no test-executable name read"
    exeNamed := ls.foldl (fun s l => s.insert l.toName) exeNamed
  let (c, _) ← (classify env decls imageRoots others exeNamed).toIO coreCtx { env }
  let ((wf, ran), _) ← (runWitnesses env).toIO coreCtx { env }
  failures := failures ++ wf
  IO.println s!"witnesses: {ran} run, {wf.size} failed"
  IO.println s!"kernel image: {image.size} modules, {c.total} compiled IR declarations, {imageRoots.size} roots; {c.live} reached from them; outside: {c.inlineCopies.size} inline copies, {c.derived.size} compiler-derived, {c.compileTime.size} compile-time, {c.eliminators.size} generated eliminators, {c.externAdapters.size} foreign-function adapters, {c.enumDecoders.size} enumeration decoders, {c.classTwoOnly.size} reached only from class (2), {c.unreached.size} reached by nothing"
  -- every kernel extern is a `BaseIO` action, so the compiler keeps each call
  let (kExt, pureExt) := externEffects env image.contains (pureKernelExterns.map (·.1))
  -- a failed derivation is not an empty one
  if kExt == 0 then failures := failures.push "no kernel-image extern read"
  IO.println s!"kernel externs: {kExt}, {pureExt.size} not a BaseIO action"
  for n in pureExt do
    failures := failures.push s!"kernel extern is no BaseIO action: {n} (the compiler may hoist or \
      delete a pure call; give it a BaseIO result)"
  -- each listed pure extern: present, and every call site in the package's
  -- compiled IR, inlined copies included, of the shape the list requires
  let pkgDecls := irDeclsIn env (fun m => m.getRoot == `SeLe4n && m != witnessModule)
  for (ext, checked, child) in pureKernelExterns do
    unless env.contains ext && hasNeverExtractAttribute env ext do
      failures := failures.push s!"listed pure extern {ext} is missing or has no @[never_extract]"
    let sites := pureExternSites pkgDecls ext checked child
    -- a failed derivation is not an empty one
    if sites.isEmpty then failures := failures.push s!"no call site of {ext} read"
    IO.println s!"pure extern {ext}: {sites.size} call sites"
    for s in sites do
      for p in s.problems do
        failures := failures.push s!"call site of {ext} in {s.decl}: {p}"
  -- TLB maintenance: only the dispatcher's compiled code issues a TLBI, and
  -- every path through it leaves, issues, then completes with DSB and ISB
  let wt := tlbiRoutingWitnesses
  failures := failures ++ wt.1
  IO.println s!"TLB maintenance routing witnesses: {wt.2} run, {wt.1.size} failed"
  match (argsAfter args "--tlbi-header-kinds").head? with
  | none => failures := failures.push "no primitives-header kinds given (--tlbi-header-kinds)"
  | some f =>
    let mut header : Std.HashMap String PrimKind := {}
    for l in (← IO.FS.lines f) do
      match l.splitOn " " with
      | [fn, k] =>
        match PrimKind.ofString? k with
        | some pk => header := header.insert fn pk
        | none => failures := failures.push s!"{f}: unknown kind `{k}` for `{fn}`"
      | [""] => pure ()
      | _ => failures := failures.push s!"{f}: unreadable line `{l}`"
    -- a failed derivation is not an empty one
    if header.isEmpty then failures := failures.push s!"{f}: no header function read"
    let t := classifyTlbiExterns env header
    for (n, why) in t.unknown do
      failures := failures.push s!"extern `{n}` cannot be classified: its C text {why}"
    let tlbis := t.kinds.fold (fun (a : Array Name) n k => if k.isTlbi then a.push n else a) #[]
    if tlbis.isEmpty then failures := failures.push "read no extern from the environment that issues a TLBI"
    let mut decls := allIRDecls env
    for (ds, _) in others do
      for (n, d) in ds.toList do decls := decls.insert n d
    for (n, e) in tlbiCallersOutside decls t.kinds tlbiDispatcher do
      failures := failures.push s!"`{n}` names `{e}`, which issues a TLBI: only `{tlbiDispatcher}` is to issue a TLBI: it chooses \
        the domain and completes the instruction with a DSB over that domain and an ISB"
    failures := failures ++ dispatcherPathProblems decls t.kinds tlbiDispatcher tlbiLeave
    IO.println s!"TLB maintenance routing: {tlbis.size} externs issue a TLBI, {t.unknown.size} unclassified"
  -- no boot builder reachable after boot
  if postBootRoots.isEmpty then failures := failures.push "no post-boot root derived"
  for t in bootStateTypes do
    unless env.contains t do failures := failures.push s!"boot-state type {t} is not in the environment"
  let postReach := irReach (allIRDecls env) {} postBootRoots
  let (builders, untyped) := bootBuildersIn env bootStateTypes postReach
  IO.println s!"after boot: {postBootRoots.size} roots reach {postReach.size} IR declarations, \
    {builders.size} boot builders, {untyped.size} untyped"
  for (n, b) in builders do
    failures := failures.push s!"boot builder reached after boot: {n} (the type of `{b}` names boot state)"
  for n in untyped do
    failures := failures.push s!"reached after boot and not typed: {n} (refused: it may build boot state)"
  for n in c.compileTimeReached do
    failures := failures.push s!"compile-time code reached from a kernel-image root: {n} (Lean marks \
      `{baseOf env n}` meta: the elaborator runs it, the kernel must not)"
  failures := failures ++ reconcile "compiled, reached by no root" (c.unreached.map (·.2)) pins.1
  failures := failures ++ reconcile "kernel code reached only from class (2)" (c.classTwoOnly.map (·.2)) (pins.2.map (·.1))
  if args.contains "--print" then
    for n in c.inlineCopies do IO.println s!"INLINE\t{n}"
    for n in c.derived do IO.println s!"DERIVED\t{n}"
    for n in c.compileTime do IO.println s!"COMPILETIME\t{n}"
    for n in c.eliminators do IO.println s!"ELIMINATOR\t{n}"
    for n in c.externAdapters do IO.println s!"EXTERN\t{n}"
    for n in c.enumDecoders do IO.println s!"ENUMDECODER\t{n}"
    for (n, b) in c.classTwoOnly do IO.println s!"CLASS2\t{n}\t{b}"
    for (n, b) in c.unreached do IO.println s!"UNREACHED\t{n}\t{b}"
  if let some out := (argsAfter args "--symbols").head? then
    let cls : Std.HashMap Name String :=
      let m := c.inlineCopies.foldl (fun (m : Std.HashMap Name String) n => m.insert n "inline") {}
      let m := c.derived.foldl (fun m n => m.insert n "derived") m
      let m := c.compileTime.foldl (fun m n => m.insert n "compileTime") m
      let m := c.eliminators.foldl (fun m n => m.insert n "eliminator") m
      let m := c.externAdapters.foldl (fun m n => m.insert n "extern") m
      let m := c.enumDecoders.foldl (fun m n => m.insert n "enumDecoder") m
      let m := c.classTwoOnly.foldl (fun m (n, _) => m.insert n "class2") m
      c.unreached.foldl (fun m (n, _) => m.insert n "unreached") m
    let row (u : Compiled) (k : String) : Array String :=
      (symbolsOf env u).map (· ++ s!"\t{u.decl.name}\t{baseOf env u.decl.name}\t{k}")
    let mut syms : Array String := #[]
    for u in decls do
      syms := syms ++ row u (if c.imageReach.contains u.decl.name then "reached" else cls.getD u.decl.name "unreached")
    -- each image module's initializer, which the boot path calls, and each
    -- class-(2) library module's, which its own image's boot path calls
    for i in [0:names.size] do
      let m := names[i]!
      let k := if image.contains m then some "initializer"
        else if m.getRoot == `SeLe4n && m != witnessModule then some "classTwoRoot" else none
      if let some k := k then
        let f := mkModuleInitializationFunctionName m (env.getModulePackageByIdx? i)
        syms := syms.push s!"{f}\t{m}\t{m}\t{k}"
    -- the class-(2) libraries' and executables' own roots
    let allD := allIRDecls env
    for (n, i) in libRoots do
      if let some d := allD.get? n then
        syms := syms ++ row { decl := d, module := names[i]!, modIdx := i } "classTwoRoot"
    IO.FS.writeFile out ("\n".intercalate syms.toList ++ "\n")
    IO.println s!"wrote {syms.size} symbols of {decls.size} declarations to {out}"
  if let some out := (argsAfter args "--source").head? then
    let listed (m : Name) : Bool := image.contains m && !(`SeLe4n.Testing).isPrefixOf m
    let bases := c.imageReach.fold (fun (a : Array Name) n => a.push (baseOf env n)) #[]
    let (inl, _) ← (namedBeforeOptimisation bases).toIO coreCtx { env }
    let (src, _) ← (compiledSource env imageRoots c.imageReach inl listed).toIO coreCtx { env }
    failures := failures ++ src.failures
    IO.FS.writeFile out (src.toJson.pretty ++ "\n")
    IO.println s!"wrote {src.decls.size} source declarations ({src.reached} reached IR declarations, \
      {src.outsidePackage} outside the package) to {out}"
  for f in failures do IO.eprintln s!"FAIL: {f}"
  if failures.isEmpty then
    IO.println "compiled-reach gate: PASS"
    return 0
  return 1
