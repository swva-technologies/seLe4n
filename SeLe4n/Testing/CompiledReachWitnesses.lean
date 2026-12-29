/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

/-!
# Planted witnesses for the compiled-reach gate

One declaration per class the gate decides (`tests/CompiledReachGate.lean`).
The gate classifies this module's compiled IR as it classifies the kernel
image's, with `witnessRoot` (an `@[export]`, read from the attribute) as the
class-(1) root and `classTwoRoot` as the only class-(2) root, and fails unless
each declaration lands in the class its name states.  Nothing imports this
module but the gate, so none of it reaches the kernel's archive.
-/

namespace SeLe4n.Testing.CompiledReachWitnesses

/-- Reached: the class-(1) root calls it. -/
def reachedHelper (n : Nat) : Nat := n * n + 1

/-- Compiler-derived: the root's code names it before optimisation, and the
compiler specialises it away, so no IR call to it remains. -/
@[specialize] def applyTwice (f : Nat → Nat) (n : Nat) : Nat := f (f n)

/-- A witness type whose `Add` instance the root uses. -/
structure Weight where
  val : Nat

/-- Compiler-derived through inlining alone: the root's code names this
instance before optimisation, the compiler inlines it (an instance is
inlined at every use), and no IR declaration reached names it after. -/
instance weightAdd : Add Weight := ⟨fun a b => ⟨a.val * 2 + b.val⟩⟩

/-- A standalone `@[inline]` copy: exempt by the attribute. -/
@[inline] def inlined (n : Nat) : Nat := n + 7

/-- A foreign function: Lean emits the adapter `foreignWitness._boxed` for it
whether or not any code calls it.  It names a function of Lean's own runtime,
so the gate's executable links.  The root calls it, and the source listing
must still leave it out: its body is foreign, none of it Lean. -/
@[extern "lean_uint8_to_nat"]
opaque foreignWitness : UInt8 → Nat

/-- A pure foreign function the closed list of pure externs names, with
`@[never_extract]`: the gate accepts it, and reads its call sites
(`PureExternSites`).  It names a function of Lean's own runtime. -/
@[extern "lean_nat_add", never_extract]
opaque siteWitness : Nat → Nat → Nat

/-- A pure foreign function the witness list names without `@[never_extract]`:
refused. -/
@[extern "lean_nat_sub"]
opaque listedNoAttrWitness : Nat → Nat → Nat

/-- A call site the gate accepts: both arguments computed at run time. -/
def goodSiteWitness (a b : Nat) : Nat := siteWitness (a + 1) b

/-- A call site in a closed declaration: refused. -/
def closedSiteWitness : Nat := siteWitness 3 4

/-- A call site whose first argument is a literal: refused. -/
def literalSiteWitness (a : Nat) : Nat := siteWitness 5 a

/-- Two calls for one child id: refused. -/
def twiceSiteWitness (a b : Nat) : Nat := siteWitness a b + siteWitness (a + 1) b

/-- The class-(1) root. -/
@[export sele4n_compiled_reach_witness_root]
def witnessRoot (n : Nat) : Nat :=
  applyTwice reachedHelper (inlined n) + (Weight.mk n + Weight.mk 3).val +
    foreignWitness n.toUInt8

/-- Reached only from class (2). -/
def classTwoHelper (n : Nat) : Nat := n * 3 + 2

/-- The class-(2) root the gate names. -/
def classTwoRoot (n : Nat) : Nat := classTwoHelper n + 1

/-- Named only by a test executable's code before optimisation (the witness
passes it as such): kernel code reached only from class (2). -/
def exeInlinedHelper (n : Nat) : Nat := n * 7 + 1

/-- Reached by nothing: the class the gate refuses unless pinned. -/
def unreachedDef (n : Nat) : Nat := n * 5 + 3

/-- A generated eliminator: Lean compiles `Shape.ctorElim` and
`Shape.line.elim` for this type whether or not any code uses them; and its
derived `DecidableEq` compiles the decoder `Shape.ofNat`, which no code calls. -/
inductive Shape where
  /-- one constructor -/
  | dot
  /-- another -/
  | line
  deriving DecidableEq

/-- Compile-time code: a tactic's syntax, which Lean marks `meta`. -/
syntax (name := compileTimeSyntax) "compiled_reach_witness_tactic" : tactic

/-- Compile-time code: the autoParam binder's tactic script
(`compileTimeScript._auto_1`), which Lean marks `meta`. -/
theorem compileTimeScript (n : Nat) (h : n = n := by rfl) : n = n := h

/-- Compile-time code a kernel root calls: the gate refuses it. -/
meta def compileTimeHelper (n : Nat) : Nat := n + 11

/-- A second class-(1) root, calling compile-time code. -/
@[export sele4n_compiled_reach_witness_compile_time]
def compileTimeCaller (n : Nat) : Nat := compileTimeHelper n

/-- A witness boot-state type: the boot-builder rule's witness names it as the
one boot-state type. -/
structure BootWitnessState where
  /-- a word -/
  word : Nat
  /-- another, so the structure is no single-field wrapper -/
  tag : Nat

/-- A boot builder: its type names the boot-state type. -/
@[noinline] def buildBootWitness (n : Nat) : BootWitnessState := ⟨n + 13, n⟩

/-- A boot entry (its symbol starts `lean_kernel_main`): it may reach a boot
builder. -/
@[export lean_kernel_main_compiled_reach_witness]
def bootEntryWitness (n : Nat) : Nat := (buildBootWitness n).word

/-- A post-boot root routed through a boot builder: the rule refuses it. -/
@[export sele4n_compiled_reach_witness_post_boot]
def postBootWitness (n : Nat) : Nat := (buildBootWitness n).tag + 1

end SeLe4n.Testing.CompiledReachWitnesses
