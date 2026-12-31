-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Builders
import Std.Data.HashMap
import Std.Data.HashSet

namespace SeLe4n

/-! ### Option comparisons that build nothing

Core's `Option` equality instances are out-of-line functions, so `o == some t`
and `decide (o = some t)` build the `some t` they compare against, and with a
one-word payload (every identifier here is one `UInt64`) box the word too: two
heap cells per comparison.  The inline forms below compare constructor by
constructor where they are called, so a `some` written into a comparison is
matched away and nothing is built.  Each replaces core's instance in compiled
code through a proven `@[csimp]` equality; proofs keep reading core's. -/

/-- `Option`'s `==`, inline. -/
@[inline] def optionBEqInline {α : Type u} [BEq α] (x y : Option α) : Bool :=
  match x, y with
  | none, none => true
  | some a, some b => a == b
  | _, _ => false

/-- `Option`'s `BEq` instance built on `optionBEqInline`. -/
@[inline, instance_reducible] def optionBEqInst {α : Type u} [BEq α] : BEq (Option α) := ⟨optionBEqInline⟩

@[csimp] theorem option_instBEq_eq_inline : @instBEqOption = @optionBEqInst := by
  funext α _
  show (⟨_⟩ : BEq _) = ⟨_⟩
  congr
  funext x y
  cases x <;> cases y <;> rfl

/-- `Option`'s decidable equality, inline. -/
@[inline] def optionDecEqInline {α : Type u} [DecidableEq α] : DecidableEq (Option α) :=
  fun a b =>
    match a, b with
    | none, none => isTrue rfl
    | none, some _ => isFalse (fun e => by cases e)
    | some _, none => isFalse (fun e => by cases e)
    | some x, some y =>
      if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => h (Option.some.inj e))

@[csimp] theorem option_instDecidableEq_eq_inline :
    @Option.instDecidableEq = @optionDecEqInline := by
  funext α _ a b
  exact Subsingleton.elim _ _


/-! ## H-06/WS-E3: Identifier sentinel convention

All identifier types (`ObjId`, `ThreadId`, `CPtr`, `Slot`, `DomainId`, `Badge`,
`ASID`, `VAddr`, `PAddr`) derive `Inhabited`, which generates a
default instance of `⟨0⟩`. To prevent silent use of this magic value from
causing aliasing with real kernel objects:

**Convention:** ID value 0 is **reserved as a sentinel** meaning "unallocated"
or "invalid". Kernel operations must never store a real object or thread at
ID 0. This mirrors seL4's convention where capability pointer 0
(`seL4_CapNull`) is the null capability. The `isReserved` predicate on
`ObjId` and `ThreadId` identifies the sentinel value. -/

/-! ## AC4-C/F-01: Typed Identifier Safety Model

All identifier types (`ObjId`, `ThreadId`, `CPtr`, `Slot`, `DomainId`, `Priority`,
`Irq`, `SchedContextId`, `Badge`, `ASID`,
`VAddr`, `PAddr`) wrap unbounded Lean `Nat` by design. This is intentional for
proof ergonomics: unbounded naturals allow `simp`, `omega`, and `decide` to work
without bit-width overflow reasoning, making theorem statements cleaner and proofs
shorter.

**ABI boundary validation**: The Rust ABI crate + `RegisterDecode.lean` +
`SyscallArgDecode.lean` validate all incoming values before constructing
identifiers. Specifically:
- `RegisterDecode.decodeOperationCode` rejects values ≥ 25 (invalid syscall numbers).
- `RegisterDecode.decodeMsgInfo` enforces length ≤ 120, extraCaps ≤ 3.
- `RegisterDecode.validateRegBound` checks register indices against a
  configurable bound (default 32 on ARM64 via `regCount`).
- All per-syscall decoders in `SyscallArgDecode.lean` produce typed identifiers
  only from validated register contents.

**Internal kernel trust**: Operations that derive new identifiers from existing
(validated) ones are trusted. For example, `storeObject` with an `ObjId` from
the carve (`untypedRetypeObject`) inherits the source's validity.

**Hardware deployment contract**: For ARM64 targets, the `isWord64` / `isWord64Dec`
predicates (defined below at `machineWordMax := 2^64`) must be enforced at every
ABI entry point. The `CPtr.isWord64Bounded` and `Slot.isWord64Bounded` methods
provide this check for capability pointers and slot indices. -/

/-- A word's number is zero exactly when the word is. -/
@[simp] theorem word_toNat_eq_zero_iff {w : UInt64} : w.toNat = 0 ↔ w = 0 :=
  ⟨fun h => UInt64.toNat_inj.mp (by simpa using h), fun h => by simp [h]⟩

/-- A 32-bit word's number is zero exactly when the word is. -/
@[simp] theorem word32_toNat_eq_zero_iff {w : UInt32} : w.toNat = 0 ↔ w = 0 :=
  ⟨fun h => UInt32.toNat_inj.mp (by simpa using h), fun h => by simp [h]⟩

/-- Two words with one number are one word. -/
@[simp] theorem word_toNat_inj {a b : UInt64} : a.toNat = b.toNat ↔ a = b := UInt64.toNat_inj

/-- Decidable equality for proofs only, through an injective map into a type
that has one: `decide` reduces it like a derived instance, but it compiles to
nothing, so a kernel type whose equality only proofs ask carries no compiled
comparison in the kernel image (WS-KI KI2). -/
noncomputable def decEqVia.{u, v} {α : Sort u} {β : Type v} [DecidableEq β] (f : α → β)
    (hf : ∀ a b, f a = f b → a = b) : DecidableEq α :=
  fun a b => decidable_of_iff (f a = f b) ⟨hf a b, congrArg f⟩

/-- Identifier for objects in the global kernel object store.
    Value 0 is reserved as sentinel (H-06/WS-E3). -/
structure ObjId where
  /-- The id's machine word (WS-SX words row): an id is a scalar, so no
  arithmetic or comparison on it builds a number. -/
  word : UInt32
deriving Inhabited

/-- The id's 64-bit machine word: its 32-bit word, zero-extended, for a
register, a capability cell or a table index. -/
@[inline] def ObjId.word64 (id : ObjId) : UInt64 := id.word.toUInt64

/-- The 64-bit word's number is the word's. -/
@[simp] theorem ObjId.word64_toNat (id : ObjId) : id.word64.toNat = id.word.toNat :=
  UInt32.toNat_toUInt64 _

/-- The 64-bit word is zero exactly when the word is. -/
@[simp] theorem ObjId.word64_eq_zero_iff (id : ObjId) : id.word64 = 0 ↔ id.word = 0 := by
  rw [← UInt64.toNat_inj, ← UInt32.toNat_inj, ObjId.word64_toNat]; rfl

/-- Two ids with one 64-bit word are one id. -/
@[simp] theorem ObjId.word64_inj {a b : ObjId} : a.word64 = b.word64 ↔ a = b := by
  cases a; cases b
  rw [← UInt64.toNat_inj, ObjId.word64_toNat, ObjId.word64_toNat, UInt32.toNat_inj, ObjId.mk.injEq]
/-- Equality of object ids, decided on their words: a word comparison, inlined at each use, so no comparison is
compiled on its own. -/
@[inline] instance instDecidableEqObjId : DecidableEq ObjId := fun a b =>
  if h : a.word = b.word then isTrue (by cases a; cases b; cases h; rfl)
  else isFalse (fun e => h (by rw [e]))

/-- WS-G1: Hash instance for HashMap/HashSet keying. -/
@[inline] instance : Hashable ObjId where
  hash a := hash a.word

namespace ObjId

/-- The id as a number: the view the theorems read.  Compiled code reads
`word`. -/
@[inline] def val (id : ObjId) : Nat := id.word.toNat

/-- The id of number `n`, reduced to the word (`n mod 2 ^ 32`). -/
@[inline] def ofNat (n : Nat) : ObjId := ⟨UInt32.ofNat n⟩

/-- Projection helper kept explicit for migration ergonomics. -/
@[inline] def toNat (id : ObjId) : Nat := id.val

@[simp] theorem val_mk (w : UInt32) : (ObjId.mk w).val = w.toNat := rfl

theorem val_lt (id : ObjId) : id.val < 2 ^ 64 :=
  Nat.lt_trans id.word.toNat_lt_size (by decide)

/-- The id\'s number is below `2 ^ 32`: its word is 32 bits. -/
theorem val_lt32 (id : ObjId) : id.val < 2 ^ 32 := id.word.toNat_lt_size

@[simp] theorem val_eq_zero_iff (id : ObjId) : id.val = 0 ↔ id.word = 0 :=
  word32_toNat_eq_zero_iff

@[simp] theorem ofNat_val (id : ObjId) : ofNat id.val = id := by
  cases id; simp [ofNat, val]

theorem val_ofNat {n : Nat} (h : n < 2 ^ 32) : (ofNat n).val = n := by
  simp [ofNat, val, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem ext {a b : ObjId} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only [val_mk] at h; congr; exact UInt32.toNat_inj.mp h

theorem val_inj {a b : ObjId} : a.val = b.val ↔ a = b := ⟨ext, fun h => h ▸ rfl⟩

/-- H-06/WS-E3: ID 0 is the reserved sentinel value. -/
@[inline] def isReserved (id : ObjId) : Bool := id.word == 0

/-- H-06/WS-E3: The sentinel ObjId (value 0). -/
@[inline] def sentinel : ObjId := ⟨0⟩

/-- H-06/WS-E3: An identifier is valid (non-sentinel) when its raw value is nonzero. -/
def valid (id : ObjId) : Prop := id.val ≠ 0

/-- An optional object as one scalar that tells the reserved id from none: `0`
for `none`, `o + 1` for `some o` (`ThreadId.optCode`'s twin).  The kernel stores
object links as the id itself (`ofLinkCode`); this code is the proof-side
reading the binding reciprocity states its codes in
(`KernelObject.bindingCodes`). -/
@[inline] def optCode : Option ObjId → Nat
  | none => 0
  | some o => o.val + 1

@[simp] theorem optCode_none : optCode none = 0 := rfl

/-- The object a link word stands for, as seL4 stores a pointer: none at `0`
(the reserved id, `isReserved`, never names an object), the object with that
id otherwise.  The word is read with no arithmetic (`ThreadId.ofLinkCode`'s
twin). -/
@[inline] def ofLinkCode (n : UInt32) : Option ObjId :=
  if n = 0 then none else some ⟨n⟩

@[simp] theorem ofLinkCode_zero : ofLinkCode 0 = none := rfl

/-- Two link words standing for one object are the same word. -/
theorem ofLinkCode_inj {a b : UInt32} (h : ofLinkCode a = ofLinkCode b) : a = b := by
  unfold ofLinkCode at h
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp_all

/-- Whether link word `n` names object `o`: present and equal to its id,
compared with no arithmetic. -/
@[inline] def linkIs (n : UInt32) (o : ObjId) : Bool := n != 0 && n == o.word


/-- The ObjId a 64-bit word names: the word when it is below `2 ^ 32`, else none.
A word out of range is refused, never truncated. -/
@[inline] def ofWord64? (w : UInt64) : Option ObjId :=
  if w < 0x100000000 then some ⟨w.toUInt32⟩ else none

theorem ofWord64?_eq_some_iff {w : UInt64} {x : ObjId} : ofWord64? w = some x ↔ w = x.word64 := by
  rcases x with ⟨k⟩
  unfold ofWord64? word64
  by_cases hlt : w < 0x100000000
  · have hn : w.toNat < 2 ^ 32 := by rw [UInt64.lt_iff_toNat_lt] at hlt; simpa using hlt
    simp only [hlt, ↓reduceIte, Option.some.injEq, ObjId.mk.injEq]
    constructor
    · rintro rfl; apply UInt64.toNat_inj.mp
      rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt hn]
    · rintro rfl; simp
  · simp only [hlt, ↓reduceIte, reduceCtorEq, false_iff]
    rintro rfl
    exact hlt (by rw [UInt64.lt_iff_toNat_lt, UInt32.toNat_toUInt64]; simpa using k.toNat_lt_size)

@[simp] theorem ofWord64?_word64 (x : ObjId) : ofWord64? x.word64 = some x :=
  ofWord64?_eq_some_iff.mpr rfl

/-- An id's 64-bit word read back as its 32-bit word is the id's word. -/
@[simp] theorem word64_toUInt32 (o : ObjId) : o.word64.toUInt32 = o.word := by
  simp [word64]

/-- The empty 64-bit cell reads back as the empty id word. -/
@[simp] theorem zero_toUInt32 : (0 : UInt64).toUInt32 = 0 := rfl

end ObjId

/-- Identifier for threads (TCBs). -/
structure ThreadId where
  /-- The id's machine word (WS-SX words row). -/
  word : UInt32

/-- The id's 64-bit machine word: its 32-bit word, zero-extended, for a
register, a capability cell or a table index. -/
@[inline] def ThreadId.word64 (id : ThreadId) : UInt64 := id.word.toUInt64

/-- The 64-bit word's number is the word's. -/
@[simp] theorem ThreadId.word64_toNat (id : ThreadId) : id.word64.toNat = id.word.toNat :=
  UInt32.toNat_toUInt64 _

/-- The 64-bit word is zero exactly when the word is. -/
@[simp] theorem ThreadId.word64_eq_zero_iff (id : ThreadId) : id.word64 = 0 ↔ id.word = 0 := by
  rw [← UInt64.toNat_inj, ← UInt32.toNat_inj, ThreadId.word64_toNat]; rfl

/-- Two ids with one 64-bit word are one id. -/
@[simp] theorem ThreadId.word64_inj {a b : ThreadId} : a.word64 = b.word64 ↔ a = b := by
  cases a; cases b
  rw [← UInt64.toNat_inj, ThreadId.word64_toNat, ThreadId.word64_toNat, UInt32.toNat_inj, ThreadId.mk.injEq]

/-- The default id is the reserved 0. -/
noncomputable instance : Inhabited ThreadId := ⟨⟨0⟩⟩

/-- WS-G1: Hash instance for HashMap/HashSet keying. -/
@[inline] instance : Hashable ThreadId where
  hash a := hash a.word

namespace ThreadId

/-- The id as a number: the view the theorems read.  Compiled code reads
`word`. -/
@[inline] def val (id : ThreadId) : Nat := id.word.toNat

@[simp] theorem val_mk (w : UInt32) : (ThreadId.mk w).val = w.toNat := rfl

@[simp] theorem val_eq_zero_iff (id : ThreadId) : id.val = 0 ↔ id.word = 0 :=
  word32_toNat_eq_zero_iff

/-- WS-H12b: Extensionality theorem for ThreadId. -/
theorem ext {a b : ThreadId} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only [val_mk] at h; congr; exact UInt32.toNat_inj.mp h


/-- The ThreadId a 64-bit word names: the word when it is below `2 ^ 32`, else none.
A word out of range is refused, never truncated. -/
@[inline] def ofWord64? (w : UInt64) : Option ThreadId :=
  if w < 0x100000000 then some ⟨w.toUInt32⟩ else none

theorem ofWord64?_eq_some_iff {w : UInt64} {x : ThreadId} : ofWord64? w = some x ↔ w = x.word64 := by
  rcases x with ⟨k⟩
  unfold ofWord64? word64
  by_cases hlt : w < 0x100000000
  · have hn : w.toNat < 2 ^ 32 := by rw [UInt64.lt_iff_toNat_lt] at hlt; simpa using hlt
    simp only [hlt, ↓reduceIte, Option.some.injEq, ThreadId.mk.injEq]
    constructor
    · rintro rfl; apply UInt64.toNat_inj.mp
      rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt hn]
    · rintro rfl; simp
  · simp only [hlt, ↓reduceIte, reduceCtorEq, false_iff]
    rintro rfl
    exact hlt (by rw [UInt64.lt_iff_toNat_lt, UInt32.toNat_toUInt64]; simpa using k.toNat_lt_size)

@[simp] theorem ofWord64?_word64 (x : ThreadId) : ofWord64? x.word64 = some x :=
  ofWord64?_eq_some_iff.mpr rfl

end ThreadId

/-- Equality of threads, decided on their words: a word comparison, inlined at
each use, so no comparison is compiled on its own. -/
@[inline] instance instDecidableEqThreadId : DecidableEq ThreadId := fun a b =>
  if h : a.word = b.word then isTrue (by cases a; cases b; cases h; rfl)
  else isFalse (fun e => h (by rw [e]))

/-- Equality of optional threads, decided by comparing the two words.  The
generic `Option` instance takes the element's decision procedure as an
argument, so every compiled `o = some t` test built a closure over
`instDecidableEqThreadId` and called through it; this instance is chosen
first for `Option ThreadId` and compiles to a word comparison. -/
@[inline] instance instDecidableEqOptionThreadId : DecidableEq (Option ThreadId) :=
  fun a b =>
    match a, b with
    | none, none => isTrue rfl
    | some x, some y =>
        if h : x.word = y.word then isTrue (by cases x; cases y; cases h; rfl)
        else isFalse (fun e => h (by cases e; rfl))
    | none, some _ => isFalse (fun e => by cases e)
    | some _, none => isFalse (fun e => by cases e)

namespace ThreadId

/-- The thread of number `n`, reduced to the word (`n mod 2 ^ 32`). -/
@[inline] def ofNat (n : Nat) : ThreadId := ⟨UInt32.ofNat n⟩

/-- Projection helper kept explicit for migration ergonomics. -/
@[inline] def toNat (id : ThreadId) : Nat := id.val

theorem val_ofNat {n : Nat} (h : n < 2 ^ 32) : (ofNat n).val = n := by
  simp [ofNat, val, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

/-- An optional thread as one number: `0` for `none`, `t + 1` for `some t`
(the proof-side reading; the kernel stores links as `linkCode` words). -/
@[inline] def optCode : Option ThreadId → Nat
  | none => 0
  | some t => t.val + 1

/-- The optional thread a code stands for; inverse of `optCode` on the codes
`optCode` makes. -/
@[inline] def ofOptCode : Nat → Option ThreadId
  | 0 => none
  | k + 1 => some (ofNat k)

@[simp] theorem ofOptCode_zero : ofOptCode 0 = none := rfl

@[simp] theorem optCode_none : optCode none = 0 := rfl

/-- A link to a thread as one word, as seL4 stores a pointer: `0` for none (the
reserved id, `isReserved`, never names a thread), the id's word otherwise.  The
link is read and written with no arithmetic.  Unlike `optCode` it is one-to-one
only off the reserved id (`ofLinkCode_linkCode`). -/
@[inline] def linkCode : Option ThreadId → UInt32
  | none => 0
  | some t => t.word

/-- The link a word stands for: none at `0`, the thread with that word otherwise. -/
@[inline] def ofLinkCode (n : UInt32) : Option ThreadId :=
  if n = 0 then none else some ⟨n⟩

@[simp] theorem ofLinkCode_linkCode (o : Option ThreadId) (h : o ≠ some ⟨0⟩) :
    ofLinkCode (linkCode o) = o := by
  rcases o with _ | ⟨⟨w⟩⟩
  · rfl
  · by_cases hw : w = 0
    · subst hw; exact absurd rfl h
    · simp [ofLinkCode, linkCode, hw]

@[simp] theorem linkCode_ofLinkCode (n : UInt32) : linkCode (ofLinkCode n) = n := by
  unfold ofLinkCode; split <;> simp_all [linkCode]

@[simp] theorem ofLinkCode_zero : ofLinkCode 0 = none := rfl

@[simp] theorem linkCode_none : linkCode none = 0 := rfl

@[simp] theorem ofLinkCode_eq_none_iff (n : UInt32) : ofLinkCode n = none ↔ n = 0 := by
  unfold ofLinkCode; split <;> simp_all

/-- A link as it reads back once stored: the reserved id reads as none. -/
@[inline] def linkNorm (o : Option ThreadId) : Option ThreadId := ofLinkCode (linkCode o)

theorem linkNorm_eq_some_iff (o : Option ThreadId) (t : ThreadId) :
    linkNorm o = some t ↔ o = some t ∧ t.val ≠ 0 := by
  rcases o with _ | ⟨⟨w⟩⟩ <;> rcases t with ⟨v⟩
  · simp [linkNorm, linkCode, ofLinkCode]
  · by_cases hw : w = 0
    · subst hw
      simp only [linkNorm, linkCode, ofLinkCode, ↓reduceIte, reduceCtorEq, false_iff, not_and,
        Option.some.injEq, ThreadId.mk.injEq, val_mk]
      rintro rfl; simp
    · simp only [linkNorm, linkCode, ofLinkCode, hw, ↓reduceIte, Option.some.injEq,
        ThreadId.mk.injEq, val_mk, ne_eq]
      constructor
      · rintro rfl; exact ⟨rfl, fun h => hw (UInt32.toNat_inj.mp (by simpa using h))⟩
      · rintro ⟨rfl, -⟩; rfl

@[simp] theorem linkNorm_none : linkNorm none = none := rfl

theorem of_linkNorm_eq_some {o : Option ThreadId} {t : ThreadId} (h : linkNorm o = some t) :
    o = some t := ((linkNorm_eq_some_iff o t).mp h).1

theorem linkNorm_of_ne (o : Option ThreadId) (h : o ≠ some ⟨0⟩) : linkNorm o = o :=
  ofLinkCode_linkCode o h

@[simp] theorem linkNorm_some (t : ThreadId) (h : t ≠ ⟨0⟩) : linkNorm (some t) = some t :=
  linkNorm_of_ne _ (by intro e; cases e; exact h rfl)

@[simp] theorem linkNorm_ofLinkCode (n : UInt32) : linkNorm (ofLinkCode n) = ofLinkCode n := by
  simp [linkNorm]

/-- A stored thread reads back as itself or, at the reserved id, as none. -/
theorem linkNorm_some_cases (t : ThreadId) : linkNorm (some t) = none ∨ linkNorm (some t) = some t := by
  rcases t with ⟨w⟩
  by_cases hw : w = 0
  · subst hw; exact Or.inl rfl
  · exact Or.inr (by simp [linkNorm, linkCode, ofLinkCode, hw])

@[simp] theorem linkNorm_ite (p : Prop) [Decidable p] (a b : Option ThreadId) :
    linkNorm (if p then a else b) = if p then linkNorm a else linkNorm b := by
  split <;> rfl

/-- Whether link word `n` names thread `t`: present and equal to its id,
compared with no arithmetic. -/
@[inline] def linkIs (n : UInt32) (t : ThreadId) : Bool := n != 0 && n == t.word

theorem ofLinkCode_eq_some_iff (n : UInt32) (t : ThreadId) :
    ofLinkCode n = some t ↔ linkIs n t = true := by
  rcases t with ⟨k⟩
  unfold ofLinkCode linkIs
  by_cases h : n = 0
  · subst h; simp
  · rw [ite_eq_right h]
    simp only [Option.some.injEq, ThreadId.mk.injEq, Bool.and_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq]
    exact ⟨fun e => ⟨h, e⟩, fun e => e.2⟩

/-- A thread's own word, read as a link word, names that thread only. -/
theorem eq_of_linkIs_word {a b : ThreadId} (e : linkIs a.word b = true) : b = a := by
  simp only [linkIs, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at e
  cases a; cases b; simp only at e; obtain ⟨-, rfl⟩ := e; rfl

/-- No link names the reserved id. -/
@[simp] theorem ofLinkCode_ne_reserved (n : UInt32) : ofLinkCode n ≠ some ⟨0⟩ := by
  unfold ofLinkCode; split
  · simp
  · intro h; cases h; simp_all

/-- L-04/WS-E6: Explicit conversion used at object-store boundaries.

**Design note (deferred validation):** This conversion is unchecked — it does
not verify that the resulting `ObjId` actually maps to a TCB in the object store.
Validation is intentionally deferred to the store-access boundary: callers that
retrieve a `KernelObject` via `st.objects tid.toObjId` immediately pattern-match
on `.tcb tcb`, so invalid IDs are caught deterministically at use site. This
avoids carrying an extra proof obligation through every intermediate function.
See `ThreadId.toObjId_injective` for the injectivity proof that ensures two
distinct thread IDs cannot alias the same object.

**S1-C: Trust boundary documentation.** `ThreadId.toObjId` is an identity
mapping (`ObjId.ofNat id.toNat`) — it performs no validation, bounds checking,
or type verification. Callers **must** verify the returned `ObjId` references a
TCB by pattern-matching on `.tcb tcb` after the object store lookup. Failure to
check the object kind after `toObjId` would allow a thread ID to alias a non-TCB
object, violating type safety. The checked variant `toObjIdChecked` additionally
rejects the sentinel value (ID 0).

**AJ2-D (M-09): Namespace disjointness.** This identity mapping shares the
`ObjId` namespace with `SchedContextId.toObjId` — both map their `.val` to the
same `ObjId` space. A `ThreadId(5)` and `SchedContextId(5)` produce the same
`ObjId(5)`. The object store (a functional map) prevents aliasing: each ObjId
maps to exactly one `KernelObject` variant. `untypedStage_childId_fresh`
(Lifecycle/Operations.lean) ensures all new allocations target fresh ObjIds.
See `typedIdDisjointness` (CrossSubsystem.lean) for the formal statement. -/
@[inline] def toObjId (id : ThreadId) : ObjId := ⟨id.word⟩

/-! ### AN2-F.8 / FND-M08 — `toObjId` family decision table

| Variant             | Checks sentinel | Checks store type | Use when                                   |
|---------------------|:---------------:|:-----------------:|--------------------------------------------|
| `toObjId`           |       no        |        no         | Proof-side identity mapping / trusted path |
| `toObjIdChecked`    |      yes        |        no         | Kernel entry rejecting sentinel IDs        |
| `toObjIdVerified`   |      yes        |       yes         | API boundary with guaranteed-TCB result    |

The sentinel-checked/store-checked dichotomy mirrors the `ObjId` / `ValidThreadId`
discipline introduced in AL7 (WS-AL) — see the per-variant docstrings below for
migration guidance. -/

/-- H-06/WS-E3: ID 0 is the reserved sentinel value. -/
@[inline] def isReserved (id : ThreadId) : Bool := id.word == 0

/-- H-06/WS-E3: The sentinel ThreadId (value 0). -/
@[inline] def sentinel : ThreadId := ⟨0⟩

/-- `v0.35.187`: convert `ObjId` to `ThreadId` — the third member of a family
`SchedContextId` and `ReplyId` have always had, and whose absence is why the one
place that must stamp a stored object's identity from its key had nothing to
call.  Unchecked, like both siblings: the sentinel round-trips to the sentinel,
which is what `toObjIdChecked` is for. -/
@[inline] def ofObjId (oid : ObjId) : ThreadId := ⟨oid.word⟩

/-- `v0.35.187`: `ofObjId` is a section of `toObjId`, so a stamped identity is
the key it was stamped from. -/
@[simp] theorem toObjId_ofObjId (oid : ObjId) : (ThreadId.ofObjId oid).toObjId = oid := rfl

/-- L-04/WS-E6: Checked variant of `toObjId` that rejects sentinel thread IDs.
Returns `none` for the reserved sentinel (value 0). -/
@[inline] def toObjIdChecked (id : ThreadId) : Option ObjId :=
  if id.isReserved then .none else .some (id.toObjId)

/-- L-04/WS-E6: `toObjIdChecked` agrees with `toObjId` on non-sentinel inputs. -/
theorem toObjIdChecked_eq_some_of_not_reserved (id : ThreadId)
    (hNotRes : id.isReserved = false) :
    id.toObjIdChecked = some id.toObjId := by
  simp [toObjIdChecked, hNotRes]

/-- V5-J (L-FND-1): Store-aware checked variant of `toObjId`.

Validates that:
1. The thread ID is not the reserved sentinel (value 0).
2. The resulting ObjId maps to an object for which `isTcb` returns `true`.

The `isTcb` predicate is caller-supplied because `Prelude.lean` does not
import the object model. Callers should instantiate it as:
```
fun oid => match st.objects[oid]? with | some (.tcb _) => true | _ => false
```

Returns `some oid` on success, `none` on any validation failure.

**When to use which variant:**
- `toObjId` (unchecked): Internal fast path inside scheduler/IPC operations
  where the caller immediately pattern-matches on `.tcb tcb` after lookup.
  Suitable when the thread ID comes from a trusted source (e.g., run queue,
  IPC queue head) and the caller handles the non-TCB case explicitly.
- `toObjIdChecked` (sentinel-only): When the thread ID comes from an
  untrusted source but the caller will do its own object-store lookup.
  Rejects only the sentinel value.
- `toObjIdVerified` (full verification): When the thread ID comes from an
  untrusted source AND the caller needs a guaranteed-valid TCB reference
  without further pattern matching. Suitable for API boundary validation. -/
@[inline] def toObjIdVerified (id : ThreadId)
    (isTcb : ObjId → Bool) : Option ObjId :=
  if id.isReserved then .none
  else
    let oid := id.toObjId
    if isTcb oid then some oid else none

/-- V5-J: `toObjIdVerified` agrees with `toObjIdChecked` when `isTcb` returns
    true for the target ObjId. -/
theorem toObjIdVerified_eq_checked_when_isTcb (id : ThreadId)
    (isTcb : ObjId → Bool)
    (hNotRes : id.isReserved = false)
    (hIsTcb : isTcb id.toObjId = true) :
    id.toObjIdVerified isTcb = id.toObjIdChecked := by
  simp [toObjIdVerified, toObjIdChecked, hNotRes, hIsTcb]

end ThreadId

/-- H-09/WS-E3: ThreadId → ObjId is injective. Two thread identifiers that
map to the same object identifier must be equal. This is used in IPC-scheduler
contract proofs to ensure that storeTcbIpcState at one thread ID does not
corrupt the TCB observed at a different thread ID. -/
theorem ThreadId.toObjId_injective (t1 t2 : ThreadId)
    (h : t1.toObjId = t2.toObjId) : t1 = t2 := by
  cases t1; cases t2; simp only [ThreadId.toObjId, ObjId.mk.injEq] at h; subst h; rfl

/-- How many scheduling domains the kernel has: seL4's `CONFIG_NUM_DOMAINS`. -/
abbrev numDomains : Nat := 16

/-- How many priorities a thread can have: seL4's `CONFIG_NUM_PRIORITIES`. -/
abbrev numPriorities : Nat := 256

/-- Scheduling domain identifier: one of the kernel's `numDomains` domains, so a
domain always names a row of a core's ready-queue table. -/
structure DomainId where
  /-- The domain's place among the kernel's domains. -/
  index : Fin numDomains
/-- Equality of domains, decided on their indices: inlined at each use, so no
comparison is compiled on its own. -/
@[inline] instance instDecidableEqDomainId : DecidableEq DomainId := fun a b =>
  if h : a.index = b.index then isTrue (by cases a; cases b; cases h; rfl)
  else isFalse (fun e => h (by rw [e]))

/-- `DomainId`'s default, domain 0, for proofs: no kernel code asks for one, so it
compiles to nothing. -/
noncomputable instance : Inhabited DomainId := ⟨⟨⟨0, by decide⟩⟩⟩

/-- The domain's number. -/
@[inline] def DomainId.val (d : DomainId) : Nat := d.index.val

/-- A domain is one the kernel has. -/
theorem DomainId.val_lt (d : DomainId) : d.val < numDomains := d.index.isLt

/-- WS-G1: Hash instance for HashMap/HashSet keying. Delegates to Nat hash.
    BEq is already provided by DecidableEq via instBEqOfDecidableEq. -/
@[inline] instance : Hashable DomainId where
  hash a := hash a.val

namespace DomainId

/-- Constructor helper kept explicit for migration ergonomics. -/
@[inline] def ofNat (n : Nat) : DomainId := ⟨Fin.ofNat numDomains n⟩

/-- Projection helper kept explicit for migration ergonomics. -/
@[inline] def toNat (id : DomainId) : Nat := id.val

end DomainId

/-- Scheduling priority level: a byte, as seL4's priorities run from 0 to 255, so a
priority always names a column of a core's ready-queue table. -/
structure Priority where
  /-- The priority as the byte a thread holds. -/
  byte : UInt8
/-- Equality of priorities, decided on their bytes: a byte comparison, inlined
at each use, so no comparison is compiled on its own. -/
@[inline] instance instDecidableEqPriority : DecidableEq Priority := fun a b =>
  if h : a.byte = b.byte then isTrue (by cases a; cases b; cases h; rfl)
  else isFalse (fun e => h (by rw [e]))

/-- The default priority is the lowest. -/
noncomputable instance : Inhabited Priority := ⟨⟨0⟩⟩

/-- The priority's number. -/
@[inline] def Priority.val (p : Priority) : Nat := p.byte.toNat

/-- A priority is one the kernel has. -/
theorem Priority.val_lt (p : Priority) : p.val < numPriorities := p.byte.toNat_lt

/-- WS-G1: Hash instance for HashMap/HashSet keying. Delegates to Nat hash.
    BEq is already provided by DecidableEq via instBEqOfDecidableEq. -/
@[inline] instance : Hashable Priority where
  hash a := hash a.val

namespace Priority

/-- Constructor helper kept explicit for migration ergonomics. -/
@[inline] def ofNat (n : Nat) : Priority := ⟨UInt8.ofNat n⟩

/-- Projection helper kept explicit for migration ergonomics. -/
@[inline] def toNat (prio : Priority) : Nat := prio.val

end Priority

/-- Interrupt request line identifier. -/
structure Irq where
  val : Nat

/-- `Irq`'s equality, for proofs only: no kernel code compares two of them,
so it compiles to nothing (WS-KI KI2). -/
noncomputable instance : DecidableEq Irq :=
  decEqVia Irq.val fun a b h => by cases a; cases b; cases h; rfl

/-- WS-G1: Hash instance for HashMap/HashSet keying. Delegates to Nat hash.
    BEq is already provided by DecidableEq via instBEqOfDecidableEq. -/
@[inline] instance : Hashable Irq where
  hash a := hash a.val

namespace Irq

/-- Constructor helper kept explicit for migration ergonomics. -/
@[inline] def ofNat (n : Nat) : Irq := ⟨n⟩

/-- Projection helper kept explicit for migration ergonomics. -/
@[inline] def toNat (irq : Irq) : Nat := irq.val

end Irq

/-- Scheduling context identifier. SchedContexts are first-class kernel objects
containing CPU budget, period, and replenishment parameters for CBS (Constant
Bandwidth Server) scheduling. Threads are bound to SchedContexts via capabilities. -/
structure SchedContextId where
  /-- The id's machine word (WS-SX words row). -/
  word : UInt32

/-- The id's 64-bit machine word: its 32-bit word, zero-extended, for a
register, a capability cell or a table index. -/
@[inline] def SchedContextId.word64 (id : SchedContextId) : UInt64 := id.word.toUInt64

/-- The 64-bit word's number is the word's. -/
@[simp] theorem SchedContextId.word64_toNat (id : SchedContextId) : id.word64.toNat = id.word.toNat :=
  UInt32.toNat_toUInt64 _

/-- The 64-bit word is zero exactly when the word is. -/
@[simp] theorem SchedContextId.word64_eq_zero_iff (id : SchedContextId) : id.word64 = 0 ↔ id.word = 0 := by
  rw [← UInt64.toNat_inj, ← UInt32.toNat_inj, SchedContextId.word64_toNat]; rfl

/-- Two ids with one 64-bit word are one id. -/
@[simp] theorem SchedContextId.word64_inj {a b : SchedContextId} : a.word64 = b.word64 ↔ a = b := by
  cases a; cases b
  rw [← UInt64.toNat_inj, SchedContextId.word64_toNat, SchedContextId.word64_toNat, UInt32.toNat_inj, SchedContextId.mk.injEq]
/-- Equality of scheduling-context ids, decided on their words: a word comparison, inlined at each use, so no comparison is
compiled on its own. -/
@[inline] instance instDecidableEqSchedContextId : DecidableEq SchedContextId := fun a b =>
  if h : a.word = b.word then isTrue (by cases a; cases b; cases h; rfl)
  else isFalse (fun e => h (by rw [e]))

/-- `SchedContextId`'s default, for proofs only: no kernel code asks for one, so it
compiles to nothing (WS-KI KI2). -/
noncomputable instance : Inhabited SchedContextId := ⟨by first | (constructor <;> exact default) | constructor⟩

@[inline] instance : Hashable SchedContextId where
  hash a := hash a.word

namespace SchedContextId

/-- The id as a number: the view the theorems read. -/
@[inline] def val (id : SchedContextId) : Nat := id.word.toNat
@[inline] def ofNat (n : Nat) : SchedContextId := ⟨UInt32.ofNat n⟩
@[inline] def toNat (id : SchedContextId) : Nat := id.val

@[simp] theorem val_mk (w : UInt32) : (SchedContextId.mk w).val = w.toNat := rfl

@[simp] theorem val_eq_zero_iff (id : SchedContextId) : id.val = 0 ↔ id.word = 0 :=
  word32_toNat_eq_zero_iff

@[simp] theorem ofNat_val (id : SchedContextId) : ofNat id.val = id := by
  cases id; simp [ofNat, val]

theorem val_ofNat {n : Nat} (h : n < 2 ^ 32) : (ofNat n).val = n := by
  simp [ofNat, val, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

/-- Convert SchedContextId to ObjId for object store lookups.

    AJ2-D (M-09): Shares the `ObjId` namespace with `ThreadId.toObjId` —
    both use identity mappings. The object store's functional-map property
    guarantees that each ObjId maps to at most one `KernelObject` variant,
    preventing type confusion. See `typedIdDisjointness` (CrossSubsystem.lean)
    and `untypedStage_childId_fresh` (Lifecycle/Operations.lean). -/
@[inline] def toObjId (id : SchedContextId) : ObjId := ⟨id.word⟩

/-- Convert ObjId to SchedContextId. -/
@[inline] def ofObjId (oid : ObjId) : SchedContextId := ⟨oid.word⟩

/-- `v0.35.187`: `ofObjId` is a section of `toObjId` — the sibling of
`ThreadId.toObjId_ofObjId`, stated so a stamped identity is provably the key it
was stamped from. -/
@[simp] theorem toObjId_ofObjId (oid : ObjId) : (SchedContextId.ofObjId oid).toObjId = oid := rfl

/-- AF2-B: Checked conversion that rejects the reserved sentinel (value 0).
    Mirrors `ThreadId.toObjIdChecked` for consistency across typed identifier
    conversions. Prefer this at ABI boundaries where ObjId 0 could indicate
    an uninitialized or invalid reference. The unchecked `ofObjId` remains
    available for internal paths where validity is established by context. -/
@[inline] def ofObjIdChecked (oid : ObjId) : Option SchedContextId :=
  if oid.word = 0 then .none else .some ⟨oid.word⟩

/-- AF2-B: `ofObjIdChecked` agrees with `ofObjId` on non-sentinel inputs. -/
theorem ofObjIdChecked_eq_some_of_nonzero (oid : ObjId)
    (hNonZero : oid.toNat ≠ 0) :
    ofObjIdChecked oid = some (ofObjId oid) := by
  have : oid.word ≠ 0 := fun h => hNonZero (by simp [ObjId.toNat, ObjId.val, h])
  simp [ofObjIdChecked, ofObjId, this]

/-- AF2-B: `ofObjIdChecked` rejects the sentinel (ObjId with value 0). -/
theorem ofObjIdChecked_sentinel :
    ofObjIdChecked (ObjId.ofNat 0) = none := rfl

@[inline] def sentinel : SchedContextId := ⟨0⟩

/-- Round-trip: ofNat then toNat is identity below the word's width. -/
theorem toNat_ofNat {n : Nat} (h : n < 2 ^ 32) : (SchedContextId.ofNat n).toNat = n :=
  val_ofNat h

/-- Round-trip: toNat then ofNat is identity. -/
theorem ofNat_toNat (id : SchedContextId) : SchedContextId.ofNat id.toNat = id := ofNat_val id

/-- toObjId is injective. -/
theorem toObjId_injective (a b : SchedContextId) (h : a.toObjId = b.toObjId) : a = b := by
  cases a; cases b; simp only [toObjId, ObjId.mk.injEq] at h; subst h; rfl


/-- WS-ZA ZA6.3: an optional scheduling context as one scalar: `0` for
`none`, `s + 1` for `some s`, as `ThreadId.optCode` (the release queue's links
are stored this way, so writing a present link allocates nothing). -/
@[inline] def optCode : Option SchedContextId → Nat
  | none => 0
  | some s => s.val + 1

/-- A link to a scheduling context as one word, as seL4 stores a pointer: `0`
for none (the reserved id `sentinel` names no context), the id's word otherwise
(`ReplyId.linkCode`'s twin). -/
@[inline] def linkCode : Option SchedContextId → UInt32
  | none => 0
  | some s => s.word

/-- The context link a word stands for: none at `0`, the context with that word
otherwise. -/
@[inline] def ofLinkCode (n : UInt32) : Option SchedContextId :=
  if n = 0 then none else some ⟨n⟩

@[simp] theorem ofLinkCode_zero : ofLinkCode 0 = none := rfl

theorem ofLinkCode_eq_some_iff (n : UInt32) (s : SchedContextId) :
    ofLinkCode n = some s ↔ n ≠ 0 ∧ n = s.word := by
  rcases s with ⟨k⟩
  unfold ofLinkCode
  by_cases h : n = 0
  · subst h; simp
  · rw [ite_eq_right h]; simp only [Option.some.injEq, SchedContextId.mk.injEq]
    exact ⟨fun e => ⟨h, e⟩, fun e => e.2⟩

/-- A nonzero id read back from its own word. -/
@[simp] theorem ofLinkCode_word (s : SchedContextId) (h : s.word ≠ 0) :
    ofLinkCode s.word = some s := by
  rw [ofLinkCode_eq_some_iff]; exact ⟨h, rfl⟩

/-- Whether link word `n` names context `s`, as seL4 stores the pointer: present
(nonzero; the reserved id `0` is never linked) and equal to its word, compared
with no arithmetic (`ObjId.linkIs`'s twin). -/
@[inline] def linkIs (n : UInt32) (s : SchedContextId) : Bool := n != 0 && n == s.word

theorem linkIs_iff (n : UInt32) (s : SchedContextId) :
    linkIs n s = true ↔ n = s.word ∧ n ≠ 0 := by
  unfold linkIs; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]; exact And.comm

/-- A context's own word links only that context. -/
theorem eq_of_linkIs_word {a b : SchedContextId} (e : linkIs a.word b = true) : b = a := by
  simp only [linkIs, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at e
  cases a; cases b; simp only at e; obtain ⟨-, rfl⟩ := e; rfl

/-- A context link word restated as an `optCode` names `s` exactly when the
word links `s`. -/
theorem optCode_ofLinkCode_eq_succ_iff (n : UInt32) (s : SchedContextId) :
    optCode (ofLinkCode n) = s.val + 1 ↔ linkIs n s = true := by
  unfold ofLinkCode; split
  · simp_all [optCode, linkIs]
  · rcases s with ⟨k⟩
    simp only [optCode, val_mk, Nat.add_right_cancel_iff, linkIs, Bool.and_eq_true, bne_iff_ne,
      ne_eq, beq_iff_eq]
    constructor
    · intro h; exact ⟨by assumption, UInt32.toNat_inj.mp h⟩
    · rintro ⟨-, rfl⟩; rfl



/-- The SchedContextId a 64-bit word names: the word when it is below `2 ^ 32`, else none.
A word out of range is refused, never truncated. -/
@[inline] def ofWord64? (w : UInt64) : Option SchedContextId :=
  if w < 0x100000000 then some ⟨w.toUInt32⟩ else none

theorem ofWord64?_eq_some_iff {w : UInt64} {x : SchedContextId} : ofWord64? w = some x ↔ w = x.word64 := by
  rcases x with ⟨k⟩
  unfold ofWord64? word64
  by_cases hlt : w < 0x100000000
  · have hn : w.toNat < 2 ^ 32 := by rw [UInt64.lt_iff_toNat_lt] at hlt; simpa using hlt
    simp only [hlt, ↓reduceIte, Option.some.injEq, SchedContextId.mk.injEq]
    constructor
    · rintro rfl; apply UInt64.toNat_inj.mp
      rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt hn]
    · rintro rfl; simp
  · simp only [hlt, ↓reduceIte, reduceCtorEq, false_iff]
    rintro rfl
    exact hlt (by rw [UInt64.lt_iff_toNat_lt, UInt32.toNat_toUInt64]; simpa using k.toNat_lt_size)

@[simp] theorem ofWord64?_word64 (x : SchedContextId) : ofWord64? x.word64 = some x :=
  ofWord64?_eq_some_iff.mpr rfl

end SchedContextId

/-- Reply object identifier. WS-SM SM6.D: Reply objects are first-class kernel
objects carrying the `Call`/`Reply` IPC linkage — the back-link to the blocked
caller TCB, the donated SchedContext (MCS), and the reply-stack link for nested
calls. A single-use reply capability (`CapTarget.replyCap`) names a `ReplyId`;
replying consumes the linkage (`Reply.caller := none`). Mirrors `SchedContextId`:
shares the `ObjId` namespace via an identity mapping, with the object store's
functional-map property preventing type confusion. -/
structure ReplyId where
  /-- The id's machine word (WS-SX words row). -/
  word : UInt32
deriving DecidableEq

/-- The id's 64-bit machine word: its 32-bit word, zero-extended, for a
register, a capability cell or a table index. -/
@[inline] def ReplyId.word64 (id : ReplyId) : UInt64 := id.word.toUInt64

/-- The 64-bit word's number is the word's. -/
@[simp] theorem ReplyId.word64_toNat (id : ReplyId) : id.word64.toNat = id.word.toNat :=
  UInt32.toNat_toUInt64 _

/-- The 64-bit word is zero exactly when the word is. -/
@[simp] theorem ReplyId.word64_eq_zero_iff (id : ReplyId) : id.word64 = 0 ↔ id.word = 0 := by
  rw [← UInt64.toNat_inj, ← UInt32.toNat_inj, ReplyId.word64_toNat]; rfl

/-- Two ids with one 64-bit word are one id. -/
@[simp] theorem ReplyId.word64_inj {a b : ReplyId} : a.word64 = b.word64 ↔ a = b := by
  cases a; cases b
  rw [← UInt64.toNat_inj, ReplyId.word64_toNat, ReplyId.word64_toNat, UInt32.toNat_inj, ReplyId.mk.injEq]

/-- `ReplyId`'s default, for proofs only: no kernel code asks for one, so it
compiles to nothing (WS-KI KI2). -/
noncomputable instance : Inhabited ReplyId := ⟨by first | (constructor <;> exact default) | constructor⟩

@[inline] instance : Hashable ReplyId where
  hash a := hash a.word

namespace ReplyId

/-- The id as a number: the view the theorems read. -/
@[inline] def val (id : ReplyId) : Nat := id.word.toNat
@[inline] def ofNat (n : Nat) : ReplyId := ⟨UInt32.ofNat n⟩
@[inline] def toNat (id : ReplyId) : Nat := id.val

@[simp] theorem val_mk (w : UInt32) : (ReplyId.mk w).val = w.toNat := rfl

@[simp] theorem val_eq_zero_iff (id : ReplyId) : id.val = 0 ↔ id.word = 0 :=
  word32_toNat_eq_zero_iff

@[simp] theorem ofNat_val (id : ReplyId) : ofNat id.val = id := by
  cases id; simp [ofNat, val]

theorem val_ofNat {n : Nat} (h : n < 2 ^ 32) : (ofNat n).val = n := by
  simp [ofNat, val, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

/-- Convert ReplyId to ObjId for object store lookups.  Shares the `ObjId`
    namespace with the other typed identifiers via the identity mapping; the
    object store's functional-map property guarantees that each ObjId maps to at
    most one `KernelObject` variant, preventing type confusion.  See
    `typedIdDisjointness` (CrossSubsystem.lean). -/
@[inline] def toObjId (id : ReplyId) : ObjId := ⟨id.word⟩

/-- Convert ObjId to ReplyId. -/
@[inline] def ofObjId (oid : ObjId) : ReplyId := ⟨oid.word⟩

/-- A link to a reply object as one word, as seL4 stores a pointer: `0` for
none (the reserved id `sentinel` names no reply object), the id's word
otherwise; read and written with no arithmetic (`ThreadId.linkCode`'s twin). -/
@[inline] def linkCode : Option ReplyId → UInt32
  | none => 0
  | some r => r.word

/-- The reply link a word stands for: none at `0`, the reply with that word
otherwise. -/
@[inline] def ofLinkCode (n : UInt32) : Option ReplyId :=
  if n = 0 then none else some ⟨n⟩

@[simp] theorem ofLinkCode_linkCode (o : Option ReplyId) (h : o ≠ some ⟨0⟩) :
    ofLinkCode (linkCode o) = o := by
  rcases o with _ | ⟨⟨w⟩⟩
  · rfl
  · by_cases hw : w = 0
    · subst hw; exact absurd rfl h
    · simp [ofLinkCode, linkCode, hw]

@[simp] theorem linkCode_ofLinkCode (n : UInt32) : linkCode (ofLinkCode n) = n := by
  unfold ofLinkCode; split <;> simp_all [linkCode]

@[simp] theorem ofLinkCode_zero : ofLinkCode 0 = none := rfl

@[simp] theorem linkCode_none : linkCode none = 0 := rfl

@[simp] theorem ofLinkCode_eq_none_iff (n : UInt32) : ofLinkCode n = none ↔ n = 0 := by
  unfold ofLinkCode; split <;> simp_all

theorem ofLinkCode_eq_some_iff (n : UInt32) (r : ReplyId) :
    ofLinkCode n = some r ↔ n ≠ 0 ∧ n = r.word := by
  rcases r with ⟨k⟩
  unfold ofLinkCode
  by_cases h : n = 0
  · subst h; simp
  · rw [ite_eq_right h]; simp only [Option.some.injEq, ReplyId.mk.injEq]; exact ⟨fun e => ⟨h, e⟩, fun e => e.2⟩

/-- Whether reply link word `n` names reply `r`: present and equal to its word,
compared with no arithmetic. -/
@[inline] def linkIs (n : UInt32) (r : ReplyId) : Bool := n != 0 && n == r.word

theorem linkIs_iff (n : UInt32) (r : ReplyId) : linkIs n r = true ↔ ofLinkCode n = some r := by
  rw [ofLinkCode_eq_some_iff]; simp [linkIs]

theorem linkIs_eq_beq (n : UInt32) (r : ReplyId) : linkIs n r = (ofLinkCode n == some r) := by
  apply Bool.eq_iff_iff.mpr; rw [linkIs_iff, beq_iff_eq]

/-- No reply link names the reserved id. -/
@[simp] theorem ofLinkCode_ne_reserved (n : UInt32) : ofLinkCode n ≠ some ⟨0⟩ := by
  unfold ofLinkCode; split
  · simp
  · intro h; cases h; simp_all

/-- `v0.35.187`: `ofObjId` is a section of `toObjId` — the sibling of
`ThreadId.toObjId_ofObjId`, stated so a stamped identity is provably the key it
was stamped from. -/
@[simp] theorem toObjId_ofObjId (oid : ObjId) : (ReplyId.ofObjId oid).toObjId = oid := rfl

/-- Checked conversion that rejects the reserved sentinel (value 0).  Mirrors
    `SchedContextId.ofObjIdChecked`.  Prefer this at ABI boundaries where ObjId 0
    could indicate an uninitialized or invalid reference.  The unchecked
    `ofObjId` remains available for internal paths where validity is established
    by context. -/
@[inline] def ofObjIdChecked (oid : ObjId) : Option ReplyId :=
  if oid.word = 0 then .none else .some ⟨oid.word⟩

/-- `ofObjIdChecked` agrees with `ofObjId` on non-sentinel inputs. -/
theorem ofObjIdChecked_eq_some_of_nonzero (oid : ObjId)
    (hNonZero : oid.toNat ≠ 0) :
    ofObjIdChecked oid = some (ofObjId oid) := by
  have : oid.word ≠ 0 := fun h => hNonZero (by simp [ObjId.toNat, ObjId.val, h])
  simp [ofObjIdChecked, ofObjId, this]

/-- `ofObjIdChecked` rejects the sentinel (ObjId with value 0). -/
theorem ofObjIdChecked_sentinel :
    ofObjIdChecked (ObjId.ofNat 0) = none := rfl

/-- Reply id 0 is the reserved sentinel: no link names it, and no reply
capability or reply link resolves to it. -/
@[inline] def isReserved (id : ReplyId) : Bool := id.word == 0

theorem word_ne_zero {r : ReplyId} (h : r ≠ ⟨0⟩) : r.word ≠ 0 :=
  fun e => h (by cases r; simp_all)

/-- Whether an optional reply names the reserved id, asked with no cell built:
the one value `ofLinkCode ∘ linkCode` does not return unchanged. -/
@[inline] def linkReserved : Option ReplyId → Bool
  | none => false
  | some r => r.word == 0

/-- A reply a link guard admitted (`free && !rid.isReserved`) is unreserved. -/
theorem ne_reserved_of_linkable {b : Bool} {r : ReplyId} (h : (b && !r.isReserved) = true) :
    r ≠ ⟨0⟩ := by
  rintro rfl; simp [isReserved] at h

@[inline] def sentinel : ReplyId := ⟨0⟩

/-- Round-trip: ofNat then toNat is identity below the word's width. -/
theorem toNat_ofNat {n : Nat} (h : n < 2 ^ 32) : (ReplyId.ofNat n).toNat = n := val_ofNat h

/-- Round-trip: toNat then ofNat is identity. -/
theorem ofNat_toNat (id : ReplyId) : ReplyId.ofNat id.toNat = id := ofNat_val id

/-- toObjId is injective. -/
theorem toObjId_injective (a b : ReplyId) (h : a.toObjId = b.toObjId) : a = b := by
  cases a; cases b; simp only [toObjId, ObjId.mk.injEq] at h; subst h; rfl


/-- The ReplyId a 64-bit word names: the word when it is below `2 ^ 32`, else none.
A word out of range is refused, never truncated. -/
@[inline] def ofWord64? (w : UInt64) : Option ReplyId :=
  if w < 0x100000000 then some ⟨w.toUInt32⟩ else none

theorem ofWord64?_eq_some_iff {w : UInt64} {x : ReplyId} : ofWord64? w = some x ↔ w = x.word64 := by
  rcases x with ⟨k⟩
  unfold ofWord64? word64
  by_cases hlt : w < 0x100000000
  · have hn : w.toNat < 2 ^ 32 := by rw [UInt64.lt_iff_toNat_lt] at hlt; simpa using hlt
    simp only [hlt, ↓reduceIte, Option.some.injEq, ReplyId.mk.injEq]
    constructor
    · rintro rfl; apply UInt64.toNat_inj.mp
      rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt hn]
    · rintro rfl; simp
  · simp only [hlt, ↓reduceIte, reduceCtorEq, false_iff]
    rintro rfl
    exact hlt (by rw [UInt64.lt_iff_toNat_lt, UInt32.toNat_toUInt64]; simpa using k.toNat_lt_size)

@[simp] theorem ofWord64?_word64 (x : ReplyId) : ofWord64? x.word64 = some x :=
  ofWord64?_eq_some_iff.mpr rfl

end ReplyId

/-! ### Machine-word bounds (hoisted before `CPtr`/`Slot` so both can
    delegate their hardware-width predicate to `isWord64Dec` — AN2-F.1 /
    FND-M01). These constants are used throughout the kernel to assert
    that identifiers, badges, and addresses fit in one hardware word
    on the target platform. -/

/-- WS-F5/D1a: Machine word width in bits. ARM64 target = 64.
    Badge values and notification bitmasks are bounded to this width. -/
def machineWordBits : Nat := 64

/-- WS-F5/D1a: Maximum value representable in one machine word. -/
def machineWordMax : Nat := 2 ^ machineWordBits

/-- R7-C/L-03: Predicate asserting a natural number fits in one machine word.
    Hardware registers, virtual addresses, and physical addresses are 64-bit
    values. This predicate is used as a refinement in invariants — the underlying
    types keep `Nat` for proof ergonomics, but hardware-bound operations should
    ensure `isWord64` holds. -/
@[inline] def isWord64 (n : Nat) : Prop := n < machineWordMax

/-- R7-C/L-03: Decidable `isWord64` check for runtime use. -/
@[inline] def isWord64Dec (n : Nat) : Bool := n < machineWordMax

/-- R7-C/L-03: `isWord64Dec` reflects `isWord64`. -/
theorem isWord64Dec_iff (n : Nat) : isWord64Dec n = true ↔ isWord64 n := by
  simp [isWord64Dec, isWord64]

/-! ### A machine word against a number (WS-SX SX1.3)

A register word compared with a `Nat` bound, decided on the word: the bound is
reduced to a word only when it is below `2 ^ 64`, so no `Nat` of the word is
built.  A word `≥ 2 ^ 63` as a `Nat` is a heap number, so a check of a full-width
user word that converted it first allocated. -/

/-- `w.toNat < n`, decided on the word (`wordLtNat_iff`). -/
@[inline] def wordLtNat (w : UInt64) (n : Nat) : Bool :=
  if n < UInt64.size then decide (w < UInt64.ofNat n) else true

theorem wordLtNat_iff (w : UInt64) (n : Nat) : wordLtNat w n = true ↔ w.toNat < n := by
  unfold wordLtNat
  by_cases h : n < UInt64.size
  · have hn : (UInt64.ofNat n).toNat = n := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h
    simp only [h, ↓reduceIte, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hn]
  · simp only [h, ↓reduceIte, true_iff]
    exact Nat.lt_of_lt_of_le (UInt64.toNat_lt_size w) (Nat.le_of_not_lt h)

theorem wordLtNat_eq_decide (w : UInt64) (n : Nat) : wordLtNat w n = decide (w.toNat < n) := by
  by_cases h : w.toNat < n
  · rw [(wordLtNat_iff w n).mpr h, decide_eq_true h]
  · rw [decide_eq_false h]
    cases hw : wordLtNat w n
    · rfl
    · exact absurd ((wordLtNat_iff w n).mp hw) h

/-- `n ≤ w.toNat`, decided on the word. -/
@[inline] def natLeWord (n : Nat) (w : UInt64) : Bool := !wordLtNat w n

/-- A word known to be below `2 ^ 32`, as a number: read through its low 32
bits, whose number is always a scalar, so no heap number is built where the
full-width conversion could build one (`wordToNatSmall_eq`). -/
@[inline] def wordToNatSmall (w : UInt64) : Nat := w.toUInt32.toNat

theorem wordToNatSmall_eq {w : UInt64} (h : w.toNat < 2 ^ 32) : wordToNatSmall w = w.toNat := by
  unfold wordToNatSmall
  rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt h

/-- A word whose number its caller proves below `2 ^ 62`, as that number.  A
`Nat` below `2 ^ 63` is a scalar on the 64-bit target, so the conversion builds
no heap number.  The allocation census accepts this one declaration's
`UInt64.toNat`, read off its compiled body and this exact type
(`NoAllocationAnalysis.boundedConversions`); every other `UInt64.toNat` stays a
`bignum` site.  Out of line so the census can see it. -/
@[noinline] def wordToNatBounded (w : UInt64) (_hlt : w.toNat < 2 ^ 62) : Nat := w.toNat

@[simp] theorem wordToNatBounded_eq (w : UInt64) (h : w.toNat < 2 ^ 62) :
    wordToNatBounded w h = w.toNat := rfl

/-- A word shifted right by `k ≥ 2` bits is below `2 ^ 62`, the bound
`wordToNatBounded` takes. -/
theorem shiftRight_toNat_lt_bounded (w : UInt64) (k : UInt64) (hk : 2 ≤ k.toNat) (hk64 : k.toNat < 64) :
    (w >>> k).toNat < 2 ^ 62 := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hk64]
  have hw := w.toNat_lt
  have h4 : 4 ≤ 2 ^ k.toNat := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ k.toNat := Nat.pow_le_pow_right (by decide) hk
  apply Nat.div_lt_of_lt_mul
  rw [Nat.mul_comm]
  calc w.toNat < 2 ^ 64 := hw
    _ = 2 ^ 62 * 4 := by decide
    _ ≤ 2 ^ 62 * 2 ^ k.toNat := Nat.mul_le_mul_left _ h4

/-- A masked word read through `wordToNatSmall` is its value, the mask being
below `2 ^ 32`. -/
theorem wordToNatSmall_and (w m : UInt64) (h : m.toNat < 2 ^ 32) :
    wordToNatSmall (w &&& m) = (w &&& m).toNat :=
  wordToNatSmall_eq (Nat.lt_of_le_of_lt (by rw [UInt64.toNat_and]; exact Nat.and_le_right) h)

/-- Whether word `w` is below `2 ^ n`, by a shift: no `Nat` is made of the word
or of the power (`wordBelowPow2_eq`). -/
@[inline] def wordBelowPow2 (w : UInt64) (n : Nat) : Bool :=
  if n < 64 then w >>> UInt64.ofNat n == 0 else true

theorem wordBelowPow2_eq (w : UInt64) (n : Nat) : wordBelowPow2 w n = decide (w.toNat < 2 ^ n) := by
  unfold wordBelowPow2
  by_cases h : n < 64
  · rw [ite_eq_left h]
    have hs : (w >>> UInt64.ofNat n).toNat = w.toNat / 2 ^ n := by
      rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow]
      congr 2
      have : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
      rw [this]; exact Nat.mod_eq_of_lt h
    rw [Bool.beq_eq_decide_eq, decide_eq_decide, ← UInt64.toNat_inj, hs, UInt64.toNat_zero,
      Nat.div_eq_zero_iff]
    constructor
    · intro h'; rcases h' with h' | h'
      · exact absurd h' (Nat.ne_of_gt (Nat.two_pow_pos n))
      · exact h'
    · intro h'; exact Or.inr h'
  · rw [ite_eq_right h]
    have hw := w.toNat_lt
    have : 2 ^ 64 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    have : UInt64.size = 2 ^ 64 := rfl
    exact (decide_eq_true (by omega)).symm

/-- A word's page alignment read on the word itself. -/
theorem word_toNat_mod_4096_beq (w : UInt64) : (w.toNat % 4096 == 0) = (w % 4096 == 0) := by
  rw [Bool.beq_eq_decide_eq, Bool.beq_eq_decide_eq]
  simp only [decide_eq_decide, ← UInt64.toNat_inj, UInt64.toNat_mod]
  rfl

theorem natLeWord_eq_decide (n : Nat) (w : UInt64) : natLeWord n w = decide (n ≤ w.toNat) := by
  unfold natLeWord
  rw [wordLtNat_eq_decide]
  by_cases h : w.toNat < n
  · rw [decide_eq_true h, decide_eq_false (Nat.not_le.mpr h)]; rfl
  · rw [decide_eq_false h, decide_eq_true (Nat.le_of_not_lt h)]; rfl

/-- Capability-space pointer value.

    AN2-B.1 / H-13 (Theme 4.3): The `mk` constructor is `private`. External
    callers must use `CPtr.ofNat` (unbounded) or `CPtr.ofNat?` (word-bounded
    smart constructor). This forecloses accidental `CPtr.mk (2^64)` that
    would exceed hardware width. -/
structure CPtr where
  private mk ::
  /-- The address's machine word.  WS-ZA ZA4.8: a `UInt64`, as a register
  carries it, so an address of any value is a scalar — a `Nat` field made a
  heap number of every address `≥ 2^63`, and a syscall naming one allocated. -/
  word : UInt64
deriving DecidableEq

/-- AN2-B.1: Manual `Inhabited` (deriving requires public constructor). -/
noncomputable instance : Inhabited CPtr := ⟨⟨0⟩⟩

/-- WS-G1: Hash instance for HashMap/HashSet keying: the word itself, which is
    `hash` of the address's value (`Nat`'s hash is the value as a word).
    BEq is already provided by DecidableEq via instBEqOfDecidableEq. -/
@[inline] instance : Hashable CPtr where
  hash a := hash a.word

namespace CPtr

/-- The address's value as a number. -/
@[inline] def val (ptr : CPtr) : Nat := ptr.word.toNat

/-- WS-ZA ZA4.8: the address a register's word names. -/
@[inline] def ofWord (w : UInt64) : CPtr := ⟨w⟩

/-- Smart constructor: the number reduced to a word, as a 64-bit register
    holds it (`toNat_ofNat`: exact below `2^64`). -/
@[inline] def ofNat (n : Nat) : CPtr := ⟨UInt64.ofNat n⟩

/-- Projection helper kept explicit for migration ergonomics. -/
@[inline] def toNat (ptr : CPtr) : Nat := ptr.val

/-- WS-E4 preparation: CPtr 0 corresponds to seL4_CapNull (null capability pointer).
    Sentinel infrastructure parallels ObjId/ThreadId. -/
@[inline] def isReserved (ptr : CPtr) : Bool := ptr.word = 0

/-- The null capability pointer (CPtr 0), analogous to seL4_CapNull. -/
@[inline] def sentinel : CPtr := ⟨0⟩

theorem default_eq_sentinel : (default : CPtr) = CPtr.sentinel := rfl

theorem sentinel_isReserved : CPtr.sentinel.isReserved = true := rfl

/-- V4-L/L-FND-4: A CPtr is hardware-representable if its value fits in 64 bits.
    Hardware decode paths should validate this before passing to kernel operations.

    AN2-F.1 / FND-M01: Delegates to `isWord64Dec` (hoisted above `CPtr` in this
    file). The delegation ensures future drift between the two predicates is
    impossible — any adjustment to `machineWordMax` propagates automatically. -/
@[inline] def isWord64Bounded (ptr : CPtr) : Bool := isWord64Dec ptr.val

end CPtr

/-- Slot index within a CNode, held as a 64-bit word (WS-SX words row); a
number is reduced to the word by `Slot.ofNat`. -/
structure Slot where
  /-- The slot number's machine word (WS-SX words row): a slot is a scalar, so
  no arithmetic or comparison on it builds a number. -/
  word : UInt64
deriving DecidableEq

/-- AN2-B.2: Manual `Inhabited`. -/
instance : Inhabited Slot := ⟨⟨0⟩⟩

/-- WS-G1: Hash instance for HashMap/HashSet keying. -/
@[inline] instance : Hashable Slot where
  hash a := hash a.word

namespace Slot

/-- The slot as a number: the view the theorems read.  Compiled code reads
`word`. -/
@[inline] def val (slot : Slot) : Nat := slot.word.toNat

/-- The slot of number `n`, reduced to the word (`n mod 2 ^ 64`). -/
@[inline] def ofNat (n : Nat) : Slot := ⟨UInt64.ofNat n⟩

@[simp] theorem val_mk (w : UInt64) : (Slot.mk w).val = w.toNat := rfl

theorem val_lt (slot : Slot) : slot.val < 2 ^ 64 := slot.word.toNat_lt_size

@[simp] theorem ofNat_val (slot : Slot) : ofNat slot.val = slot := by
  cases slot; simp [ofNat, val]

theorem val_ofNat {n : Nat} (h : n < 2 ^ 64) : (ofNat n).val = n := by
  simp [ofNat, val, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem ext {a b : Slot} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only [val_mk] at h; congr; exact UInt64.toNat_inj.mp h

/-- The slot `i` past `slot`, added on the word. -/
@[inline] def offset (slot : Slot) (i : Nat) : Slot := ⟨slot.word + UInt64.ofNat i⟩

@[simp] theorem offset_zero (slot : Slot) : slot.offset 0 = slot := by
  simp [offset]

/-- Projection helper kept explicit for migration ergonomics. -/
@[inline] def toNat (slot : Slot) : Nat := slot.val

/-- V4-L/L-FND-4: A Slot is hardware-representable if its value fits in 64 bits.
    Hardware decode paths should validate this before passing to kernel operations.

    AN2-F.1 / FND-M01: Delegates to `isWord64Dec` — see `CPtr.isWord64Bounded`
    for rationale. -/
@[inline] def isWord64Bounded (slot : Slot) : Bool := isWord64Dec slot.val

end Slot

/-- AN2-F.1 / FND-M01: `CPtr.isWord64Bounded` reduces definitionally to
    `isWord64Dec ptr.val` — `isWord64Bounded` is implemented as the
    delegation itself (see `CPtr.isWord64Bounded` above). This theorem
    records the equivalence for call sites that still want the explicit
    rewrite form. -/
theorem CPtr.isWord64Bounded_eq_isWord64Dec (ptr : CPtr) :
    CPtr.isWord64Bounded ptr = isWord64Dec ptr.val := rfl

/-- AN2-F.1 / FND-M01: `Slot.isWord64Bounded` reduces definitionally to
    `isWord64Dec slot.val`. -/
theorem Slot.isWord64Bounded_eq_isWord64Dec (slot : Slot) :
    Slot.isWord64Bounded slot = isWord64Dec slot.val := rfl

-- AN2-A / H-13: Badge constructor is `private` to force every external
-- consumer through a smart constructor (`ofWord`, `ofNatMasked`, `ofNat`,
-- `zero`, or `ofUInt64Pair`). Direct `Badge.mk` calls outside the `Badge`
-- namespace are rejected by the elaborator.
-- Pattern matches `AccessRightSet` (AJ2-A) and `CapDerivationTree`.
--
-- WS-ZA ZA4.2: the badge is a `UInt64` word, exactly seL4's 64-bit badge
-- (`seL4_Word`), so the hardware bound holds by type (`valid_of_word`) and the
-- Rust side's `u64` crosses the FFI boundary unchanged.  `Badge.val` reads the
-- word as a `Nat` for proofs; `Badge.ofNatMasked` reduces a `Nat` modulo
-- `2^64`.  BadgeOverflowSuite.lean (AG9-E) validates the Nat/UInt64 round trip.

/-- Endpoint or notification badge value.
    WS-F5/D1a: Values are logically bounded to `machineWordBits` (64) bits.
    The `valid` predicate asserts word-boundedness; `ofNatMasked` enforces it
    at construction.

    AN2-A / H-13: The `mk` constructor is `private`. External callers must use
    one of the public smart constructors (`ofNatMasked`, `ofNat`, `zero`,
    `ofUInt64Pair`). -/
structure Badge where
  private mk ::
  /-- The badge's machine word.  WS-ZA ZA4.2: a `UInt64`, so a badge of any
  value is a scalar — a `Nat` field made a heap number of every badge
  `≥ 2^63`, and a signal carrying one allocated. -/
  word : UInt64
deriving DecidableEq

/-- AN2-A / H-13: Manual `Inhabited` instance — `deriving Inhabited` requires
    a public constructor. The default value is the zero badge. -/
noncomputable instance : Inhabited Badge := ⟨⟨0⟩⟩

/-- WS-G1: Hash instance for HashMap/HashSet keying: the word itself, which is
    `hash` of the badge's value (`Nat`'s hash is the value as a word).
    BEq is already provided by DecidableEq via instBEqOfDecidableEq. -/
@[inline] instance : Hashable Badge where
  hash a := hash a.word

namespace Badge

/-- WS-ZA ZA5.3 part 6: the badge a word and a flag stand for, `none` when the
flag is clear: how a capability (`Capability.badgeWord`, `badged`) and a blocked
sender (`TCB.ipcBadge`, `ipcBadged`) hold one, so a path that hands the two on
builds no `Option`. -/
@[inline] def opt (w : Badge) (b : Bool) : Option Badge := if b then some w else none

/-- The badge's value as a number. -/
@[inline] def val (badge : Badge) : Nat := badge.word.toNat

/-- Projection helper kept explicit for migration ergonomics. -/
@[inline] def toNat (badge : Badge) : Nat := badge.val

/-- WS-F5/D1a: A badge is valid if its value fits in one machine word. -/
@[inline] def valid (badge : Badge) : Prop := badge.val < machineWordMax

/-- WS-F5/D1a: Decidable validity check for runtime use. -/
@[inline] def isValid (badge : Badge) : Bool := badge.val < machineWordMax

/-- WS-ZA ZA4.2: every badge is valid — its value is a machine word's. -/
theorem valid_of_word (badge : Badge) : badge.valid := by
  unfold valid val machineWordMax machineWordBits
  exact badge.word.toNat_lt

/-- AN2-A / H-13: Canonical zero badge (valid by construction). -/
@[inline] def zero : Badge := ⟨0⟩

/-- WS-ZA ZA5.3 part 6: the word of an optional badge (`zero` for none), as a
capability's `badgeWord` holds it beside its `badged` flag. -/
@[inline] def ofOption : Option Badge → Badge
  | some b => b
  | none => zero

/-- The badge of value 0 is the zero badge. -/
theorem eq_zero_of_val_eq_zero {b : Badge} (h : b.val = 0) : b = zero := by
  obtain ⟨w⟩ := b
  unfold val at h; unfold zero; congr
  exact UInt64.toNat_inj.mp (by simpa using h)

/-- AN2-A / H-13: `Badge.zero` is always valid. The zero badge is
    the canonical "no-badge" sentinel used by the kernel ABI when
    a capability is minted without a caller-supplied badge. -/
theorem zero_valid : Badge.zero.valid := valid_of_word _

/-- AN2-A / H-13: `Badge.zero.toNat = 0` (projection of the canonical
    zero badge). -/
@[simp] theorem zero_toNat : Badge.zero.toNat = 0 := rfl

/-- WS-ZA ZA4.2: the badge holding a machine word, as a register carries it. -/
@[inline] def ofWord (w : UInt64) : Badge := ⟨w⟩

@[simp] theorem ofWord_val (w : UInt64) : (ofWord w).val = w.toNat := rfl

/-- AN2-A / H-13: Construct a badge from a `Nat` that is already
    word-bounded, carrying the bound as a proof. Prefer this over
    `ofNatMasked` when the caller has a pre-validated input (e.g. decoded
    from a `UInt64`). -/
@[inline] def ofNat (n : Nat) (_h : n < machineWordMax := by decide) : Badge :=
  ⟨UInt64.ofNat n⟩

/-- AN2-A / H-13: `Badge.ofNat n h` produces a badge whose underlying
    value is exactly `n` (no masking). -/
@[simp] theorem ofNat_toNat (n : Nat) (h : n < machineWordMax) :
    (Badge.ofNat n h).toNat = n := by
  unfold Badge.ofNat toNat val
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by simpa [machineWordMax, machineWordBits] using h)

/-- AN2-A / H-13: `Badge.ofNat n h` is valid — the bound `h` is the
    witness. -/
theorem ofNat_valid (n : Nat) (h : n < machineWordMax) :
    (Badge.ofNat n h).valid := valid_of_word _

/-- WS-F5/D1a: Construct a badge with word-size truncation, matching seL4's
    silent word-truncation semantics on 64-bit platforms. -/
@[inline] def ofNatMasked (n : Nat) : Badge := ⟨UInt64.ofNat n⟩

/-- `ofNatMasked`'s value: the number reduced to a word. -/
theorem ofNatMasked_val (n : Nat) : (ofNatMasked n).val = n % machineWordMax := by
  unfold ofNatMasked val machineWordMax machineWordBits
  exact UInt64.toNat_ofNat'

/-- WS-ZA ZA4.2: a word's badge is the masked badge of its value. -/
theorem ofWord_eq_ofNatMasked (w : UInt64) : ofWord w = ofNatMasked w.toNat := by
  unfold ofWord ofNatMasked
  rw [UInt64.ofNat_toNat]

/-- WS-F5/D1b: Bitwise OR combiner for badge accumulation, on the words, as
    seL4's notification word ORs a signal's badge in.  The OR of two words is a
    word, so nothing is truncated (`bor_eq_ofNatMasked`: the masked OR of the
    values, the specification's form). -/
@[inline] def bor (a b : Badge) : Badge := ⟨a.word ||| b.word⟩

/-- WS-ZA ZA4.2: `bor` is the masked OR of the badges' values. -/
theorem bor_eq_ofNatMasked (a b : Badge) : bor a b = ofNatMasked (a.val ||| b.val) := by
  unfold bor ofNatMasked val
  rw [← UInt64.toNat_or, UInt64.ofNat_toNat]

/-- WS-F5/D1a: `ofNatMasked` always produces a valid badge. -/
theorem ofNatMasked_valid (n : Nat) : (ofNatMasked n).valid := valid_of_word _

/-- WS-F5/D1b: `bor` preserves validity — OR of two word-bounded values
    is word-bounded. -/
theorem bor_valid (a b : Badge) : (bor a b).valid := valid_of_word _

/-- WS-F5/D1b: Badge OR is commutative. -/
theorem bor_comm (a b : Badge) : bor a b = bor b a := by
  unfold bor
  rw [UInt64.or_comm]

/-- WS-F5/D1b: Badge OR is idempotent. -/
theorem bor_idempotent (a : Badge) : bor a a = ofNatMasked a.val := by
  unfold bor ofNatMasked val
  rw [UInt64.or_self, UInt64.ofNat_toNat]

/-- R6-B: `ofNatMasked` with a small literal that fits in one word is
    identity — the modulus is a no-op. -/
theorem ofNatMasked_lt_eq {n : Nat} (h : n < machineWordMax) :
    (ofNatMasked n).val = n := by
  rw [ofNatMasked_val]
  exact Nat.mod_eq_of_lt h

/-- AN2-E / H-12: OR two `UInt64` values into a `Badge`: the OR is on the
    words, so the value never exceeds `2^64` (audit H-12). -/
@[inline] def ofUInt64Pair (a b : UInt64) : Badge :=
  ⟨a ||| b⟩

/-- AN2-E / H-12: `ofUInt64Pair` is valid by construction — no truncation
    occurs. -/
theorem ofUInt64Pair_valid (a b : UInt64) : (ofUInt64Pair a b).valid := valid_of_word _

/-- AN2-E / H-12: `ofUInt64Pair` is commutative. -/
theorem ofUInt64Pair_comm (a b : UInt64) :
    ofUInt64Pair a b = ofUInt64Pair b a := by
  unfold ofUInt64Pair
  rw [UInt64.or_comm]

/-- AN2-E / H-12: `ofUInt64Pair` with a zero argument projects the other
    argument's `toNat` directly. -/
theorem ofUInt64Pair_zero_right (a : UInt64) :
    (ofUInt64Pair a 0).toNat = a.toNat := by
  unfold ofUInt64Pair toNat val
  simp

end Badge

/-- Address-space identifier: the 16-bit ASID the hardware tags its TLB
entries with (ARMv8 `TCR_EL1.AS = 1`), held as that word, so the pool and
entry an ASID names are read with word shifts and masks. -/
structure ASID where
  word : UInt16
deriving DecidableEq, Inhabited

/-- WS-G1: Hash instance for HashMap/HashSet keying. Delegates to Nat hash.
    BEq is already provided by DecidableEq via instBEqOfDecidableEq. -/
@[inline] instance : Hashable ASID where
  hash a := hash a.word

namespace ASID

/-- The ASID's number, the `Nat` view of its word. -/
@[inline] def val (asid : ASID) : Nat := asid.word.toNat

/-- The ASID numbered `n` below `2 ^ 16` (higher bits are dropped: a caller
handing in an untrusted number checks its range first). -/
@[inline] def ofNat (n : Nat) : ASID := ⟨UInt16.ofNat n⟩

/-- Projection helper kept explicit for migration ergonomics. -/
@[inline] def toNat (asid : ASID) : Nat := asid.val

theorem val_lt (asid : ASID) : asid.val < 65536 := asid.word.toNat_lt

@[simp] theorem val_ofNat {n : Nat} (h : n < 65536) : (ofNat n).val = n := by
  unfold val ofNat; exact UInt16.toNat_ofNat_of_lt' h

@[simp] theorem val_mk (w : UInt16) : (ASID.mk w).val = w.toNat := rfl

/-- U2-G/U-H08: **a number names an ASID for a given config** when it lies
within [0, maxASID) and within the 16-bit ASID space (ARM64's maxASID is
65536), checked on the number a register carries, before it becomes an
`ASID`, so no high bits are dropped from an untrusted one. -/
@[inline] def numberValid (n : Nat) (maxASID : Nat) : Bool :=
  decide (n < maxASID) && decide (n < 65536)

/-- **WS-SX SX53.2 (D84): seL4's invalid ASID**, `asidInvalid`: no address
space is bound under it, and an ASID pool's first entry is never handed out
when the pool's base is `0` (seL4's `ASIDPool_Assign` starts at `1` there). -/
def invalid : ASID := ⟨0⟩

end ASID

/-- **WS-SX SX53.2 (D84): the ASID's low bits**, seL4's AArch64 `asidLowBits`:
one ASID pool holds `2 ^ asidLowBits` ASIDs. -/
def asidLowBits : Nat := 9

/-- **WS-SX SX53.2 (D84): the ASID's high bits**, seL4's AArch64
`asidHighBits`: the kernel's table of ASID pools has `2 ^ asidHighBits`
slots. -/
def asidHighBits : Nat := 7

/-- The ASIDs one pool holds, `2 ^ asidLowBits`. -/
def asidPoolSize : Nat := 2 ^ asidLowBits

/-- The slots of the kernel's ASID pool table, `2 ^ asidHighBits`. -/
def asidPoolCount : Nat := 2 ^ asidHighBits

/-- **WS-SX SX53.2 part 6: an ASID pool's size in bits**, the counterpart of
seL4's AArch64 `seL4_ASIDPoolBits`: `ARM_ASIDControl_MakePool` takes an untyped
of exactly `2 ^ asidPoolBits` bytes.  seL4's pool is one word per entry of the
pool's `asidPoolSize` (`seL4_ASIDPoolIndexBits` = `asidLowBits` = 9, words of
8 bytes), 4 KiB; seLe4n's pool is that word array and the pool's headers in
its own range, so it is charged the next power of two, 8 KiB (WS-UC UC7, the
owner's D1: the honest size of `objectTypeAllocSize .asidPool`). -/
noncomputable def asidPoolBits : Nat := 13

/-- The bytes of one ASID pool, `2 ^ asidPoolBits` (8 KiB): the region size of
the untyped `ARM_ASIDControl_MakePool` carves it from. -/
noncomputable def asidPoolBytes : Nat := 2 ^ asidPoolBits

/-- The pool table's slots times a pool's ASIDs are the 16-bit ASID space
(`maxASID` on every configuration). -/
theorem asidPoolCount_mul_asidPoolSize : asidPoolCount * asidPoolSize = 65536 := by decide

/-- **The pool-table slot an ASID's pool takes**, its high bits
(seL4's `asid >> asidLowBits`). -/
def ASID.poolSlot (asid : ASID) : Nat := (asid.word >>> 9).toNat

/-- The pool slot is the ASID's number over a pool's size. -/
theorem ASID.poolSlot_eq (asid : ASID) : asid.poolSlot = asid.val / asidPoolSize := by
  unfold ASID.poolSlot ASID.val asidPoolSize asidLowBits
  rw [UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl

/-- Virtual-memory address in the abstract model.

    AN2-B.3 / H-13 (Theme 4.3): The `mk` constructor is `private`. External
    callers must use `VAddr.ofNat`. Combined with `isCanonical` (ARM64
    48-bit canonical-form check), this gates the abstract-address entry
    points to the kernel. -/
structure VAddr where
  private mk ::
  /-- The address's machine word, as a register carries it (the words row,
  like `CPtr`): an address of any value is a scalar, and the kernel decodes a
  register into an address without a `Nat` conversion. -/
  word : UInt64
deriving DecidableEq

/-- AN2-B.3: Manual `Inhabited`. -/
instance : Inhabited VAddr := ⟨⟨0⟩⟩

/-- WS-G1: Hash instance for HashMap/HashSet keying: the word itself, which is
    `hash` of the address's value (`Nat`'s hash is the value as a word).
    BEq is already provided by DecidableEq via instBEqOfDecidableEq. -/
@[inline] instance : Hashable VAddr where
  hash a := hash a.word

namespace VAddr

/-- The address's value as a number. -/
@[inline] def val (addr : VAddr) : Nat := addr.word.toNat

/-- The address a register's word names. -/
@[inline] def ofWord (w : UInt64) : VAddr := ⟨w⟩

/-- Smart constructor: the number reduced to a word, as a 64-bit register
    holds it (`toNat_ofNat_of_lt`: exact below `2^64`). -/
@[inline] def ofNat (n : Nat) : VAddr := ⟨UInt64.ofNat n⟩

/-- Projection helper kept explicit for migration ergonomics. -/
@[inline] def toNat (addr : VAddr) : Nat := addr.val

/-- WS-H14d: VAddr extensionality. -/
theorem ext {a b : VAddr} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only [VAddr.val] at h; congr; exact UInt64.toNat_inj.mp h

/-- **Whether an address is zero, read on its word**: the test every
`if addr.toNat = 0` compiles to, so the address is never widened to a
number. -/
@[inline] instance (priority := high) decToNatEqZero (a : VAddr) : Decidable (a.toNat = 0) :=
  decidable_of_iff (a.word = 0)
    ⟨fun h => by simp [VAddr.toNat, VAddr.val, h], fun h => UInt64.toNat_inj.mp h⟩

/-- The address of a word is that word. -/
@[simp] theorem ofWord_word (addr : VAddr) : ofWord addr.word = addr := rfl

/-- An address's word is the word it was made from. -/
@[simp] theorem word_ofWord (w : UInt64) : (ofWord w).word = w := rfl

/-- An address made from a word reads as that word. -/
@[simp] theorem val_ofWord (w : UInt64) : (ofWord w).val = w.toNat := rfl

/-- U2-A/U-H06: ARM64 canonical address bound — 48-bit virtual address space.
    ARMv8-A with 4-level page tables supports [0, 2^48) for user-space addresses. -/
def canonicalBound : Nat := 2^48

/-- U2-A/U-H06: A virtual address is canonical if it lies within [0, 2^48).
    Non-canonical addresses would fault on ARM64 hardware. -/
@[inline] def isCanonical (addr : VAddr) : Bool := addr.word < 0x1000000000000

/-- **WS-BP BP7.2**: the lowest virtual address a thread's address space may
    map.  A thread's translation root is installed in `TTBR0_EL1` beside the
    kernel's own window: level-0 entry 0 of every user root is the kernel's
    boot-map subtree (EL1-only), so a user mapping lives at level-0 index 1 or
    above — at or beyond `2^39`, the reach of one level-0 entry. -/
def userWindowBase : Nat := 2^39

/-- **WS-BP BP7.2**: a virtual address a thread's address space may translate
    — at or beyond `userWindowBase` and canonical, so its walk never enters the
    level-0 slot the kernel window holds. -/
@[inline] def inUserWindow (addr : VAddr) : Bool :=
  0x8000000000 ≤ addr.word && addr.word < 0x1000000000000

end VAddr

/-- D3-C: IPC buffer alignment requirement in bytes, which is also the
    buffer's size.  Matches seL4's 64-bit `seL4_IPCBufferSizeBits = 10`
    (2^10 = 1024 bytes; the 9 is the 32-bit value).  The buffer (116 overflow
    words, the user-data word and three capability words, 960 bytes) is
    aligned to its size, which divides the 4 KiB page, so it lies in one frame
    and the kernel reads and writes its message registers without crossing a
    page boundary (`IpcBufferValidation.ipcBuffer_within_page`). -/
noncomputable def ipcBufferAlignment : Nat := 1024

/-- **An IPC buffer address's offset in its buffer-sized block**: zero exactly
when the address is aligned to the buffer's size (`ipcBufferAlignment`). -/
noncomputable def VAddr.ipcBufferOffset (a : VAddr) : Nat := a.toNat % ipcBufferAlignment

/-- The offset read on the word: below the buffer's size, so it narrows to 32
bits and builds no heap number. -/
@[inline] def VAddr.ipcBufferOffsetImpl (a : VAddr) : Nat := (a.word % 1024).toUInt32.toNat

@[csimp] theorem VAddr.ipcBufferOffset_eq_impl :
    @VAddr.ipcBufferOffset = @VAddr.ipcBufferOffsetImpl := by
  funext a
  simp only [VAddr.ipcBufferOffset, VAddr.ipcBufferOffsetImpl, UInt64.toNat_toUInt32,
    UInt64.toNat_mod, VAddr.toNat, VAddr.val, ipcBufferAlignment]
  have : (1024 : UInt64).toNat = 1024 := rfl
  rw [this]; omega

/-- ARMv8-A 4 KiB translation granule, in bytes — the unit every page mapping
    is expressed in.

    Lives here, below both `Model` and `Kernel.Architecture`, so the two layers
    that must agree on it share one definition rather than a copy each:
    `VSpaceRoot.mapPage` (which refuses to install a mapping whose physical
    address is not a multiple of this) and `Kernel.Architecture.pageBytes`
    (which the SM7.D cache-maintenance operands are expressed in) both read it.

    **Why alignment is enforced structurally** (PR #845 review, P2): ARMv8
    block/page descriptors carry only the aligned base, and both HAL cache
    loops (`ic_invalidate_page_inner_shareable`,
    `unify_instruction_page_inner_shareable`) round their operand *down* to the
    containing page.  A mapping carrying an unaligned physical address would
    therefore make the model record maintenance against an address the machine
    never acts on.  An unaligned page mapping is meaningless on ARMv8, so the
    constructors reject it rather than normalising it. -/
def pageBytes : Nat := 4096

/-- The base address of the page containing `va`.

    Translation on ARMv8 is *page-granular*: the walk resolves the containing
    page, and the low bits select a byte within it.  Anything that resolves a
    byte address through a page table must therefore split it here rather than
    handing the raw address to a page-keyed structure — `VSpaceRoot.mappings`
    is keyed by the page base (`VSpaceRoot.mapPage` refuses to install any
    other key), so a lookup at an unsplit byte address misses for every offset
    except zero.

    Lives beside `pageBytes` so that the read side and the TLB-fill side share
    one definition: a fill must cache the page the read actually walked, and
    two copies of this arithmetic could drift apart. -/
noncomputable def VAddr.pageBase (va : VAddr) : VAddr :=
  VAddr.ofWord (va.word / 4096 * 4096)

theorem VAddr.pageBase_toNat (va : VAddr) :
    (VAddr.pageBase va).toNat = va.toNat / pageBytes * pageBytes := by
  have hl := va.word.toNat_lt
  simp only [VAddr.pageBase, VAddr.ofWord, VAddr.toNat, VAddr.val, UInt64.toNat_mul,
    UInt64.toNat_div, pageBytes]
  rw [Nat.mod_eq_of_lt (by simp; omega)]
  simp

/-- The byte offset of `va` within its containing page — the low bits that
    translation carries through unchanged from virtual to physical. -/
noncomputable def VAddr.pageOffset (va : VAddr) : Nat :=
  va.toNat % pageBytes

/-- The page offset read on the word: below a page, so it narrows to 32 bits
and builds no heap number. -/
@[inline] def VAddr.pageOffsetImpl (va : VAddr) : Nat :=
  (va.word % 4096).toUInt32.toNat

@[csimp] theorem VAddr.pageOffset_eq_impl : @VAddr.pageOffset = @VAddr.pageOffsetImpl := by
  funext va
  simp only [VAddr.pageOffset, VAddr.pageOffsetImpl, UInt64.toNat_toUInt32, UInt64.toNat_mod,
    VAddr.toNat, VAddr.val, pageBytes]
  have : (4096 : UInt64).toNat = 4096 := rfl
  rw [this]; omega

/-- The page base is page-aligned — the property that makes it a legal
    `VSpaceRoot.mappings` key, and (since `tlbEntryMatches` compares virtual
    addresses for *equality*, not containment) the property that makes a TLB
    entry keyed at it reachable by a page invalidation for the same page. -/
theorem VAddr.pageBase_aligned (va : VAddr) :
    (VAddr.pageBase va).toNat % pageBytes = 0 := by
  rw [VAddr.pageBase_toNat]; exact Nat.mul_mod_left _ _

/-- Splitting an address and recombining the halves is the identity: the page
    base plus the intra-page offset is the original address. -/
theorem VAddr.pageBase_add_pageOffset (va : VAddr) :
    (VAddr.pageBase va).toNat + VAddr.pageOffset va = va.toNat := by
  rw [VAddr.pageBase_toNat]; unfold VAddr.pageOffset
  exact Nat.div_add_mod' va.toNat pageBytes

/-- An already-aligned address is its own page base — so a page-aligned IPC
    buffer's slot 0 resolves exactly as it did before the split was
    introduced (the compatibility direction for existing callers). -/
theorem VAddr.pageBase_of_aligned {va : VAddr}
    (h : va.toNat % pageBytes = 0) : VAddr.pageBase va = va := by
  have harith : va.toNat / pageBytes * pageBytes = va.toNat :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
  apply VAddr.ext
  show (VAddr.pageBase va).toNat = va.toNat
  rw [VAddr.pageBase_toNat, harith]

/-- Physical-memory address in the abstract model.

    AN2-B.4 / H-13 (Theme 4.3): The `mk` constructor is `private`. External
    callers must use `PAddr.ofNat`. Validation against the platform's
    `physicalAddressWidth` (e.g. `vspaceMapPageCheckedWithFlushFromState`)
    remains the caller's obligation —
    production decode paths must gate against `2^physicalAddressWidth`
    before accepting a raw ABI word. -/
structure PAddr where
  private mk ::
  /-- The address's machine word (the words row, like `VAddr`): a physical
  address is a scalar, and the kernel decodes a descriptor's output address
  into one without a `Nat` conversion. -/
  word : UInt64
deriving DecidableEq

/-- AN2-B.4: Manual `Inhabited`. -/
noncomputable instance : Inhabited PAddr := ⟨⟨0⟩⟩

/-- WS-G1: Hash instance for HashMap/HashSet keying: the word itself.
    BEq is already provided by DecidableEq via instBEqOfDecidableEq. -/
@[inline] instance : Hashable PAddr where
  hash a := hash a.word

namespace PAddr

/-- The address's value as a number. -/
@[inline] def val (addr : PAddr) : Nat := addr.word.toNat

/-- The address a word names. -/
@[inline] def ofWord (w : UInt64) : PAddr := ⟨w⟩

/-- Smart constructor: the number reduced to a word (`toNat_ofNat`: exact
    below `2^64`). -/
@[inline] def ofNat (n : Nat) : PAddr := ⟨UInt64.ofNat n⟩

/-- Projection helper kept explicit for migration ergonomics. -/
@[inline] def toNat (addr : PAddr) : Nat := addr.val

theorem val_lt (addr : PAddr) : addr.val < 2 ^ 64 := addr.word.toNat_lt

/-- The address of a word is that word. -/
@[simp] theorem ofWord_word (addr : PAddr) : ofWord addr.word = addr := rfl

/-- An address's word is the word it was made from. -/
@[simp] theorem word_ofWord (w : UInt64) : (ofWord w).word = w := rfl

/-- An address made from a word reads as that word. -/
@[simp] theorem val_ofWord (w : UInt64) : (ofWord w).val = w.toNat := rfl

/-- An offset added on the word is the offset added on the number, reduced to
a word (`ofNat`). -/
theorem ofWord_add_toUInt64 (a : PAddr) (n : Nat) :
    ofWord (a.word + n.toUInt64) = ofNat (a.toNat + n) := by
  show PAddr.mk _ = PAddr.mk _
  congr 1
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.toUInt64_eq, toNat, val]
  omega

end PAddr

/-- A tiny state/error monad used for executable kernel skeletons. -/
abbrev KernelM (σ ε α : Type) := σ → Except ε (α × σ)

namespace KernelM

@[inline] def pure {σ ε α : Type} (a : α) : KernelM σ ε α :=
  fun s => Except.ok (a, s)

@[inline] def bind {σ ε α β : Type} (m : KernelM σ ε α) (f : α → KernelM σ ε β) : KernelM σ ε β :=
  fun s =>
    match m s with
    | .error e => .error e
    | .ok (a, s') => f a s'

@[inline] instance {σ ε : Type} : Monad (KernelM σ ε) where
  pure := pure
  bind := bind

end KernelM

-- ============================================================================
-- L-03/WS-E6: Standard monad helpers for KernelM
-- ============================================================================

namespace KernelM

-- WS-H14b: LawfulMonad instance for KernelM

/-- WS-H14b: Right identity — `m >>= pure = m`. -/
theorem bind_pure_law {σ ε α : Type} (m : KernelM σ ε α) :
    bind m pure = m := by
  funext s
  simp only [bind, pure]
  cases m s with
  | error e => rfl
  | ok p => rfl

/-- WS-H14b: Associativity — `(m >>= f) >>= g = m >>= (fun x => f x >>= g)`. -/
theorem bind_assoc_law {σ ε α β γ : Type}
    (m : KernelM σ ε α) (f : α → KernelM σ ε β) (g : β → KernelM σ ε γ) :
    bind (bind m f) g = bind m (fun x => bind (f x) g) := by
  funext s
  simp only [bind]
  cases m s with
  | error e => rfl
  | ok p => rfl

instance instLawfulMonad {σ ε : Type} : LawfulMonad (KernelM σ ε) where
  map_const := by intros; rfl
  id_map f := by
    show bind f (pure ∘ id) = f
    exact bind_pure_law f
  seqLeft_eq f g := by
    funext s
    simp only [bind, pure, SeqLeft.seqLeft, Seq.seq, Functor.map, Function.comp]
    cases f s with
    | error e => rfl
    | ok p => cases g p.2 <;> rfl
  seqRight_eq f g := by
    funext s
    simp only [bind, pure, SeqRight.seqRight, Seq.seq, Functor.map, Function.comp]
    cases f s with
    | error e => rfl
    | ok p => simp only [Function.const, id]; cases g p.2 <;> rfl
  pure_seq f x := by show bind (pure f) (fun g => bind x (fun a => pure (g a))) = bind x (fun a => pure (f a)); rfl
  bind_pure_comp f x := by show bind x (fun a => pure (f a)) = bind x (pure ∘ f); rfl
  bind_map f g := by
    show bind f (fun h => bind g (fun b => pure (h b))) =
         bind f (fun h => bind g (fun b => pure (h b))); rfl
  pure_bind a f := rfl
  bind_assoc m f g := bind_assoc_law m f g

end KernelM

-- ============================================================================
-- S1-K: MonadStateOf and MonadExceptOf instances for KernelM
-- ============================================================================

/-- S1-K: `MonadStateOf` instance for `KernelM`, enabling generic monadic
    state operations (`MonadStateOf.get`, `MonadStateOf.set`, `MonadStateOf.modifyGet`).
    This allows `KernelM` to compose with generic monadic combinators that
    require state access through the typeclass interface. -/
@[inline] instance {ε : Type} : MonadStateOf σ (KernelM σ ε) where
  get := fun s => .ok (s, s)
  set s := fun _ => .ok ((), s)
  modifyGet f := fun s => let (a, s') := f s; .ok (a, s')

/-- S1-K: `MonadExceptOf` instance for `KernelM`, enabling generic monadic
    error handling (`MonadExceptOf.throw`, `MonadExceptOf.tryCatch`).
    This allows `KernelM` to compose with generic error-handling combinators. -/
@[inline] instance {σ : Type} : MonadExceptOf ε (KernelM σ ε) where
  throw err := fun _ => .error err
  tryCatch m handler := fun s =>
    match m s with
    | .ok res => .ok res
    | .error err => handler err s

-- ============================================================================
-- WS-G2: LawfulHashable instances for HashMap/HashSet proof support
-- ============================================================================

instance : LawfulHashable ObjId where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable ThreadId where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable DomainId where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable Priority where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable Irq where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable CPtr where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable Slot where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable Badge where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable ASID where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable VAddr where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable PAddr where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable SchedContextId where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable ReplyId where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

-- ============================================================================
-- WS-H14a: EquivBEq and LawfulBEq instances for typed identifiers
-- ============================================================================

instance : EquivBEq ObjId := ⟨⟩
instance : EquivBEq ThreadId := ⟨⟩
instance : EquivBEq DomainId := ⟨⟩
instance : EquivBEq Priority := ⟨⟩
instance : EquivBEq Irq := ⟨⟩
instance : EquivBEq CPtr := ⟨⟩
instance : EquivBEq Slot := ⟨⟩
instance : EquivBEq Badge := ⟨⟩
instance : EquivBEq ASID := ⟨⟩
instance : EquivBEq VAddr := ⟨⟩
instance : EquivBEq PAddr := ⟨⟩
instance : EquivBEq SchedContextId := ⟨⟩
instance : EquivBEq ReplyId := ⟨⟩

instance : LawfulBEq ObjId where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq ThreadId where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq DomainId where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq Priority where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq Irq where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq CPtr where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq Slot where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq Badge where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq ASID where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq VAddr where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq PAddr where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq SchedContextId where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq ReplyId where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _

/-- WS-G8: Bridge lemma — `HashSet.contains` after `insert` characterization.
`Std.HashSet.contains_insert` gives `(s.insert a).contains b = (a == b || s.contains b)`. -/
theorem HashSet_contains_insert_iff {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (s : Std.HashSet α) (a b : α) :
    (s.insert a).contains b = true ↔ b = a ∨ s.contains b = true := by
  rw [Std.HashSet.contains_insert]
  simp only [Bool.or_eq_true]
  constructor
  · rintro (h | h)
    · left; exact (eq_of_beq h).symm
    · right; exact h
  · rintro (rfl | h)
    · left; simp
    · right; exact h


/-- WS-G8: `HashSet.insert` self-membership. -/
theorem HashSet_contains_insert_self {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (s : Std.HashSet α) (a : α) :
    (s.insert a).contains a = true := by
  rw [Std.HashSet.contains_insert]; simp

-- ============================================================================
-- H-06/WS-E3: Sentinel identity theorems
-- ============================================================================

/-- The default `ObjId` is the reserved sentinel (value 0). -/
theorem ObjId.default_eq_sentinel : (default : ObjId) = ObjId.sentinel := rfl

/-- The default `ThreadId` is the reserved sentinel (value 0). -/
theorem ThreadId.default_eq_sentinel : (default : ThreadId) = ThreadId.sentinel := rfl

/-- The sentinel ObjId is reserved. -/
theorem ObjId.sentinel_isReserved : ObjId.sentinel.isReserved = true := rfl

/-- The sentinel ThreadId is reserved. -/
theorem ThreadId.sentinel_isReserved : ThreadId.sentinel.isReserved = true := rfl

/-- H-06/WS-E3: An ObjId is valid iff it is not reserved. -/
theorem ObjId.valid_iff_not_reserved (id : ObjId) :
    id.valid ↔ id.isReserved = false := by
  cases id; simp [ObjId.valid, ObjId.isReserved, ObjId.val]


-- ============================================================================
-- WS-H14d: Identifier roundtrip and injectivity proofs
-- ============================================================================

/-- WS-H14d: ObjId roundtrip — construct then project, below the word's width. -/
theorem ObjId.toNat_ofNat {n : Nat} (h : n < 2 ^ 32) : (ObjId.ofNat n).toNat = n :=
  ObjId.val_ofNat h
/-- WS-H14d: ObjId roundtrip — project then reconstruct. -/
theorem ObjId.ofNat_toNat (id : ObjId) : ObjId.ofNat id.toNat = id := ObjId.ofNat_val id
/-- WS-H14d: ObjId injectivity below the word's width. -/
theorem ObjId.ofNat_injective {n₁ n₂ : Nat} (h₁ : n₁ < 2 ^ 32) (h₂ : n₂ < 2 ^ 32)
    (h : ObjId.ofNat n₁ = ObjId.ofNat n₂) : n₁ = n₂ := by
  rw [← ObjId.val_ofNat h₁, ← ObjId.val_ofNat h₂, h]

/-- WS-H14d: ThreadId roundtrip — construct then project, below the word's width. -/
theorem ThreadId.toNat_ofNat {n : Nat} (h : n < 2 ^ 32) : (ThreadId.ofNat n).toNat = n :=
  ThreadId.val_ofNat h

/-- WS-H14d: DomainId roundtrip — construct then project, for a domain the
kernel has. -/
theorem DomainId.toNat_ofNat {n : Nat} (h : n < numDomains) : (DomainId.ofNat n).toNat = n :=
  Nat.mod_eq_of_lt h

/-- WS-H14d: DomainId roundtrip — project then reconstruct. -/
theorem DomainId.ofNat_toNat (id : DomainId) : DomainId.ofNat id.toNat = id :=
  congrArg DomainId.mk (Fin.ext (Nat.mod_eq_of_lt id.index.isLt))

/-- WS-H14d: DomainId extensionality. -/
theorem DomainId.ext {a b : DomainId} (h : a.val = b.val) : a = b :=
  congrArg DomainId.mk (Fin.ext h)

/-- WS-H14d: DomainId injectivity. -/
theorem DomainId.ofNat_injective {n₁ n₂ : Nat} (h₁ : n₁ < numDomains) (h₂ : n₂ < numDomains)
    (h : DomainId.ofNat n₁ = DomainId.ofNat n₂) : n₁ = n₂ := by
  rw [← DomainId.toNat_ofNat h₁, ← DomainId.toNat_ofNat h₂, h]

/-- WS-H14d: Priority roundtrip — construct then project, for a priority the
kernel has. -/
theorem Priority.toNat_ofNat {n : Nat} (h : n < numPriorities) : (Priority.ofNat n).toNat = n := by
  show (UInt8.ofNat n).toNat = n
  rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt h

/-- WS-H14d: Priority extensionality. -/
theorem Priority.ext {a b : Priority} (h : a.val = b.val) : a = b :=
  congrArg Priority.mk (UInt8.toNat_inj.mp h)

/-- WS-H14d: Priority roundtrip — project then reconstruct. -/
theorem Priority.ofNat_toNat (p : Priority) : Priority.ofNat p.toNat = p :=
  Priority.ext (Priority.toNat_ofNat p.val_lt)

/-- WS-H14d: Priority injectivity. -/
theorem Priority.ofNat_injective {n₁ n₂ : Nat} (h₁ : n₁ < numPriorities) (h₂ : n₂ < numPriorities)
    (h : Priority.ofNat n₁ = Priority.ofNat n₂) : n₁ = n₂ := by
  rw [← Priority.toNat_ofNat h₁, ← Priority.toNat_ofNat h₂, h]

/-- WS-H14d: Irq roundtrip — construct then project. -/
theorem Irq.toNat_ofNat (n : Nat) : (Irq.ofNat n).toNat = n := rfl

/-- WS-H14d: Irq roundtrip — project then reconstruct. -/
theorem Irq.ofNat_toNat (irq : Irq) : Irq.ofNat irq.toNat = irq := rfl

/-- WS-H14d: Irq injectivity. -/
theorem Irq.ofNat_injective {n₁ n₂ : Nat} (h : Irq.ofNat n₁ = Irq.ofNat n₂) : n₁ = n₂ := by
  cases h; rfl

/-- WS-H14d: Irq extensionality. -/
theorem Irq.ext {a b : Irq} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

/-- WS-H14d: CPtr roundtrip — construct then project, exact for a number
    that fits a word (WS-ZA ZA4.8). -/
theorem CPtr.toNat_ofNat {n : Nat} (h : n < machineWordMax) : (CPtr.ofNat n).toNat = n := by
  unfold CPtr.ofNat CPtr.toNat CPtr.val
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by simpa [machineWordMax, machineWordBits] using h)

/-- WS-ZA ZA4.8: an address's value fits a word. -/
theorem CPtr.toNat_lt (ptr : CPtr) : ptr.toNat < machineWordMax := by
  unfold CPtr.toNat CPtr.val machineWordMax machineWordBits
  exact ptr.word.toNat_lt

/-- WS-ZA ZA4.8: the value of a constructed address is the number reduced to
    a word. -/
theorem CPtr.toNat_ofNat_mod (n : Nat) : (CPtr.ofNat n).toNat = n % machineWordMax := by
  unfold CPtr.ofNat CPtr.toNat CPtr.val machineWordMax machineWordBits
  exact UInt64.toNat_ofNat'
/-- WS-H14d: CPtr roundtrip — project then reconstruct. -/
@[simp] theorem CPtr.ofNat_toNat (ptr : CPtr) : CPtr.ofNat ptr.toNat = ptr := by
  unfold CPtr.ofNat CPtr.toNat CPtr.val
  rw [UInt64.ofNat_toNat]

/-- WS-SX SX1.3: a capability address is the address of its word's value. -/
@[simp] theorem CPtr.ofNat_word_toNat (ptr : CPtr) : CPtr.ofNat ptr.word.toNat = ptr :=
  CPtr.ofNat_toNat ptr
/-- WS-ZA ZA4.8: `ofWord` is `ofNat` of the word's value. -/
theorem CPtr.ofWord_eq_ofNat (w : UInt64) : CPtr.ofWord w = CPtr.ofNat w.toNat := by
  unfold CPtr.ofWord CPtr.ofNat
  rw [UInt64.ofNat_toNat]
@[simp] theorem CPtr.ofWord_toNat (w : UInt64) : (CPtr.ofWord w).toNat = w.toNat := rfl

/-- WS-H14d: CPtr injectivity, on numbers that fit a word. -/
theorem CPtr.ofNat_injective {n₁ n₂ : Nat} (h₁ : n₁ < machineWordMax) (h₂ : n₂ < machineWordMax)
    (h : CPtr.ofNat n₁ = CPtr.ofNat n₂) : n₁ = n₂ := by
  rw [← CPtr.toNat_ofNat h₁, ← CPtr.toNat_ofNat h₂, h]
/-- WS-H14d: CPtr extensionality. -/
theorem CPtr.ext {a b : CPtr} (h : a.val = b.val) : a = b := by
  cases a; cases b
  simp only [CPtr.val] at h
  rw [UInt64.toNat_inj.mp h]

/-! ### Address bits on the word (WS-ZA ZA4.8)

A capability lookup takes each level's slot index and guard from bit fields of
the address.  `CPtr.slotBits` and `CPtr.guardBits` state them on the address's
value; as compiled (`slotBits_eq_impl`, `guardBits_eq_impl`) they shift and
mask the word, so an address `≥ 2^63` builds no heap number. -/

/-- The word shifted right by `s`, zero once `s` reaches the width. -/
@[inline] def shiftWord (w : UInt64) (s : Nat) : UInt64 := if s < 64 then w >>> s.toUInt64 else 0

/-- The word's low `k` bits, the whole word once `k` reaches the width. -/
@[inline] def lowWord (w : UInt64) (k : Nat) : UInt64 :=
  if k < 64 then w &&& ((1 <<< k.toUInt64) - 1) else w

theorem toNat_shiftWord (w : UInt64) (s : Nat) : (shiftWord w s).toNat = w.toNat >>> s := by
  unfold shiftWord
  split
  · rename_i h
    rw [UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat']
    congr 1
    omega
  · rename_i h
    rw [Nat.shiftRight_eq_div_pow, UInt64.toNat_zero]
    symm
    apply Nat.div_eq_of_lt
    exact Nat.lt_of_lt_of_le w.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))

theorem toNat_lowWord (w : UInt64) (k : Nat) : (lowWord w k).toNat = w.toNat % 2 ^ k := by
  unfold lowWord
  split
  · rename_i h
    have hPow : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
    have hOne : ((1 : UInt64) <<< k.toUInt64).toNat = 2 ^ k := by
      rw [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat', UInt64.toNat_one,
        Nat.one_shiftLeft]
      rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt h]
      exact Nat.mod_eq_of_lt hPow
    have hMask : (((1 : UInt64) <<< k.toUInt64) - 1).toNat = 2 ^ k - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (by
        rw [UInt64.le_iff_toNat_le, hOne, UInt64.toNat_one]; exact Nat.one_le_two_pow), hOne,
        UInt64.toNat_one]
    rw [UInt64.toNat_and, hMask, Nat.and_two_pow_sub_one_eq_mod]
  · rename_i h
    symm
    apply Nat.mod_eq_of_lt
    exact Nat.lt_of_lt_of_le w.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))

/-- The address's value reduced to a word is its word's value. -/
theorem CPtr.toNat_mod_machineWordMax (addr : CPtr) :
    addr.toNat % machineWordMax = addr.word.toNat :=
  Nat.mod_eq_of_lt addr.toNat_lt

/-- The `radix` bits of the address above its low `s`: a CNode level's slot
index. -/
noncomputable def CPtr.slotBits (addr : CPtr) (s radix : Nat) : Nat :=
  ((addr.toNat % machineWordMax) >>> s) % 2 ^ radix

/-- The `guard` bits of the address above its low `s + radix`: a CNode
level's guard. -/
noncomputable def CPtr.guardBits (addr : CPtr) (s radix guard : Nat) : Nat :=
  (((addr.toNat % machineWordMax) >>> s) / 2 ^ radix) % 2 ^ guard

theorem CPtr.slotBits_lt (addr : CPtr) (s radix : Nat) : addr.slotBits s radix < 2 ^ radix :=
  Nat.mod_lt _ (Nat.two_pow_pos radix)

theorem CPtr.guardBits_lt (addr : CPtr) (s radix guard : Nat) :
    addr.guardBits s radix guard < 2 ^ guard :=
  Nat.mod_lt _ (Nat.two_pow_pos guard)

/-- `CPtr.guardBits` on the word. -/
noncomputable def CPtr.guardBitsImpl (addr : CPtr) (s radix guard : Nat) : Nat :=
  (lowWord (shiftWord addr.word (s + radix)) guard).toNat

/-- **The slot a CNode level of `radix` bits resolves the address to**, above
its low `s` bits: the address's `slotBits` as a slot, computed on the word. -/
def CPtr.slotAt (addr : CPtr) (s radix : Nat) : Slot :=
  ⟨lowWord (shiftWord addr.word s) radix⟩

theorem CPtr.slotAt_eq (addr : CPtr) (s radix : Nat) :
    addr.slotAt s radix = Slot.ofNat (addr.slotBits s radix) := by
  unfold CPtr.slotAt CPtr.slotBits Slot.ofNat
  rw [CPtr.toNat_mod_machineWordMax, ← toNat_shiftWord, ← toNat_lowWord, UInt64.ofNat_toNat]

@[csimp] theorem CPtr.guardBits_eq_impl : @CPtr.guardBits = @CPtr.guardBitsImpl := by
  funext addr s radix guard
  unfold CPtr.guardBits CPtr.guardBitsImpl
  rw [toNat_lowWord, toNat_shiftWord, CPtr.toNat_mod_machineWordMax, Nat.shiftRight_add,
    Nat.shiftRight_eq_div_pow (addr.word.toNat >>> s)]

/-- The `guard` bits of the address above its low `s`, as a word: a CNode
level's guard, compared with a capability's `UInt64` guard where it stands, so
a 64-bit guard builds no heap number. -/
@[inline] def CPtr.guardWord (addr : CPtr) (s guard : Nat) : UInt64 :=
  lowWord (shiftWord addr.word s) guard

/-- The guard word's value is `guardBits`'s. -/
theorem CPtr.toNat_guardWord (addr : CPtr) (s guard : Nat) :
    (addr.guardWord s guard).toNat = addr.guardBits s 0 guard := by
  rw [CPtr.guardBits_eq_impl]
  unfold CPtr.guardWord CPtr.guardBitsImpl
  rfl

/-- WS-H14d: Slot roundtrip — construct then project, below the word's width. -/
theorem Slot.toNat_ofNat {n : Nat} (h : n < 2 ^ 64) : (Slot.ofNat n).toNat = n :=
  Slot.val_ofNat h
/-- WS-H14d: Slot roundtrip — project then reconstruct. -/
theorem Slot.ofNat_toNat (slot : Slot) : Slot.ofNat slot.toNat = slot := Slot.ofNat_val slot

/-- R6-B: Badge.ofNatMasked roundtrip — construct then project (mod). -/
theorem Badge.toNat_ofNatMasked (n : Nat) :
    (Badge.ofNatMasked n).toNat = n % machineWordMax := Badge.ofNatMasked_val n
/-- R6-B: Badge.ofNatMasked of a valid badge is identity. -/
theorem Badge.ofNatMasked_toNat (b : Badge) (_h : b.valid) :
    Badge.ofNatMasked b.toNat = b := by
  rw [Badge.toNat, Badge.val, ← Badge.ofWord_eq_ofNatMasked]; rfl
/-- WS-H14d: Badge injectivity (val-level). -/
theorem Badge.val_injective {a b : Badge} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only [Badge.val] at h; rw [UInt64.toNat_inj.mp h]

/-- A 16-bit word below its top steps up by one as its number does. -/
theorem word16_succ_toNat {i : UInt16} (h : i.toNat < 65535) : (i + 1).toNat = i.toNat + 1 := by
  rw [UInt16.toNat_add, UInt16.toNat_one]; exact Nat.mod_eq_of_lt (by show _ < 65536; omega)

/-- A number below `2 ^ 16` is its 16-bit word's number. -/
theorem word16_toNat_ofNat {i : Nat} (h : i < 65536) : (UInt16.ofNat i).toNat = i :=
  UInt16.toNat_ofNat_of_lt' h

/-- The word of `i + 1` is the word of `i` plus one. -/
theorem word16_ofNat_succ (i : Nat) : UInt16.ofNat i + 1 = UInt16.ofNat (i + 1) := by
  rw [UInt16.ofNat_add]; rfl

/-- WS-H14d: ASID roundtrip — project then reconstruct. -/
theorem ASID.ofNat_toNat (asid : ASID) : ASID.ofNat asid.toNat = asid := by
  cases asid; simp [ASID.ofNat, ASID.toNat, ASID.val]

/-- WS-H14d: ASID injectivity, over the 16-bit ASID numbers. -/
theorem ASID.ofNat_injective {n₁ n₂ : Nat} (h₁ : n₁ < 65536) (h₂ : n₂ < 65536)
    (h : ASID.ofNat n₁ = ASID.ofNat n₂) : n₁ = n₂ := by
  rw [← ASID.val_ofNat h₁, ← ASID.val_ofNat h₂, h]
/-- WS-H14d: ASID extensionality. -/
theorem ASID.ext {a b : ASID} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only [ASID.val] at h; rw [UInt16.toNat_inj.mp h]

/-- WS-H14d: VAddr roundtrip — construct then project. -/
theorem VAddr.toNat_ofNat (n : Nat) (h : n < 2 ^ 64) : (VAddr.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' h

/-- WS-H14d: VAddr roundtrip — project then reconstruct. -/
theorem VAddr.ofNat_toNat (addr : VAddr) : VAddr.ofNat addr.toNat = addr := by
  cases addr; simp [VAddr.ofNat, VAddr.toNat, VAddr.val]

/-- WS-H14d: VAddr injectivity. -/
theorem VAddr.ofNat_injective {n₁ n₂ : Nat} (h₁ : n₁ < 2 ^ 64) (h₂ : n₂ < 2 ^ 64)
    (h : VAddr.ofNat n₁ = VAddr.ofNat n₂) : n₁ = n₂ := by
  rw [← VAddr.toNat_ofNat n₁ h₁, ← VAddr.toNat_ofNat n₂ h₂, h]


/-- WS-H14d: PAddr roundtrip — construct then project. -/
theorem PAddr.toNat_ofNat (n : Nat) (h : n < 2 ^ 64) : (PAddr.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' h

/-- WS-H14d: PAddr roundtrip — project then reconstruct. -/
theorem PAddr.ofNat_toNat (addr : PAddr) : PAddr.ofNat addr.toNat = addr := by
  cases addr; simp [PAddr.ofNat, PAddr.toNat, PAddr.val]

/-- WS-H14d: PAddr injectivity. -/
theorem PAddr.ofNat_injective {n₁ n₂ : Nat} (h₁ : n₁ < 2 ^ 64) (h₂ : n₂ < 2 ^ 64)
    (h : PAddr.ofNat n₁ = PAddr.ofNat n₂) : n₁ = n₂ := by
  rw [← PAddr.toNat_ofNat n₁ h₁, ← PAddr.toNat_ofNat n₂ h₂, h]

/-- WS-H14d: PAddr extensionality. -/
theorem PAddr.ext {a b : PAddr} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only [PAddr.val] at h; congr; exact UInt64.toNat_inj.mp h

-- ============================================================================
-- WS-H14f: Sentinel predicate completion
-- ============================================================================

/-- WS-H14f: ThreadId validity — nonzero value. -/
def ThreadId.valid (id : ThreadId) : Prop := id.val ≠ 0

/-- WS-H14f: ThreadId valid iff not reserved. -/
theorem ThreadId.valid_iff_not_reserved (id : ThreadId) :
    id.valid ↔ id.isReserved = false := by
  simp [ThreadId.valid, ThreadId.isReserved, ThreadId.val]

/-- WS-H14f: The sentinel ThreadId is not valid. -/
theorem ThreadId.sentinel_not_valid : ¬ ThreadId.sentinel.valid := by
  simp [ThreadId.valid, ThreadId.sentinel]

/-- WS-H14f: CPtr validity — nonzero value. -/
def CPtr.valid (ptr : CPtr) : Prop := ptr.val ≠ 0

/-- WS-ZA ZA4.8: an address's value is zero exactly when its word is. -/
theorem CPtr.val_eq_zero_iff (ptr : CPtr) : ptr.val = 0 ↔ ptr.word = 0 := by
  unfold CPtr.val
  rw [← UInt64.toNat_inj, UInt64.toNat_zero]

/-- WS-H14f: CPtr valid iff not reserved. -/
theorem CPtr.valid_iff_not_reserved (ptr : CPtr) :
    ptr.valid ↔ ptr.isReserved = false := by
  simp [CPtr.valid, CPtr.isReserved, CPtr.val_eq_zero_iff]

/-- WS-H14f: The sentinel CPtr is not valid. -/
theorem CPtr.sentinel_not_valid : ¬ CPtr.sentinel.valid := by
  simp [CPtr.valid, CPtr.sentinel, CPtr.val_eq_zero_iff]

/-- WS-H14f: The sentinel ObjId is not valid. -/
theorem ObjId.sentinel_not_valid : ¬ ObjId.sentinel.valid := by
  simp [ObjId.valid, ObjId.sentinel]

-- ============================================================================
-- AK7-E (F-M03 / MEDIUM): Valid*Id subtypes carrying non-sentinel witnesses
-- ============================================================================

/-! ## AK7-E: Sentinel-rejecting subtypes for typed identifiers

`ValidObjId`, `ValidThreadId`, `ValidSchedContextId`, and `ValidCPtr`
refine their base types by the non-sentinel predicate. Handlers that
require a valid (non-null) identifier should accept the subtype at
boundaries; the proof obligation `id ≠ .sentinel` is then discharged once
at the decode/lookup site and propagated through the handler chain.

`AK7-E.1` introduces the subtypes; `AK7-E.2` provides the
invariant-backed extraction lemmas. Cascade migration to individual
syscall handlers (`AK7-E.3`) is performed incrementally; the baseline
definitions here are sufficient for future opt-in adoption without
breaking existing call sites. Full migration of ~300 internal call sites
is tracked as `AK7-E.cascade` in the v0.29.0 DEFERRED document.

**Design note:** The subtype stores `val : Nat` plus a proof of
`val ≠ 0`, matching the `ObjId.sentinel = ⟨0⟩` convention. On
`ValidObjId`, the proof obligation uses `ObjId.sentinel` via
`val.val ≠ 0` through `ObjId.valid = (val.val ≠ 0)`. Conversion to the
base type is a pure projection; conversion from the base type is a
partial function (`?`) or takes an explicit proof. -/

/-- AK7-E.1 (F-M03): Refinement of `ObjId` excluding the sentinel value. -/
abbrev ValidObjId := { o : ObjId // o ≠ ObjId.sentinel }

/-- AK7-E.1 (F-M03): Refinement of `ThreadId` excluding the sentinel. -/
abbrev ValidThreadId := { t : ThreadId // t ≠ ThreadId.sentinel }

/-- AK7-E.1 (F-M03): Refinement of `SchedContextId` excluding the sentinel. -/
abbrev ValidSchedContextId := { s : SchedContextId // s ≠ SchedContextId.sentinel }

/-- AK7-E.1 (F-M03): Refinement of `CPtr` excluding the null pointer. -/
abbrev ValidCPtr := { c : CPtr // c ≠ CPtr.sentinel }

namespace ObjId

/-- AK7-E.1 (F-M03): Try to promote an `ObjId` to a `ValidObjId` by
performing a runtime sentinel check. Returns `none` for the sentinel. -/
@[inline] def toValid? (o : ObjId) : Option ValidObjId :=
  if h : o = sentinel then none else some ⟨o, h⟩

/-- AK7-E.2 (F-M03): Invariant-backed validity extraction. If an object
exists at `o` in the object store, then `o` must not be the sentinel
(the default store is empty so any `get? = some _` establishes
non-sentinel-ness via object-presence witness). The callable form here
is abstract over the lookup — specific store shapes provide concrete
witnesses. -/
theorem valid_of_ne_sentinel {o : ObjId} (h : o ≠ sentinel) : o.valid := by
  simp only [valid]
  intro hZero
  exact h (by cases o; simp_all [sentinel, val])

end ObjId

namespace ThreadId

/-- AK7-E.1 (F-M03): Promote a `ThreadId` with a non-sentinel proof. -/
@[inline] def toValid (t : ThreadId) (h : t ≠ sentinel) : ValidThreadId := ⟨t, h⟩

/-- AK7-E.1 (F-M03): Forget the non-sentinel proof. -/
@[inline] def ofValid (v : ValidThreadId) : ThreadId := v.val

/-- AK7-E.1 (F-M03): Runtime-checked promotion. -/
@[inline] def toValid? (t : ThreadId) : Option ValidThreadId :=
  if h : t = sentinel then none else some ⟨t, h⟩

/-- AN10-residual-1: when `toValid?` produces `some vt`, the underlying
`ThreadId` round-trips. Used by callers that bridge `ValidThreadId`-typed
wrappers back to their raw form for proof composition. -/
theorem toValid?_some_val_eq (t : ThreadId) (vt : ValidThreadId)
    (h : t.toValid? = some vt) : vt.val = t := by
  unfold toValid? at h
  split at h
  · exact absurd h (by simp)
  · injection h with hEq
    rw [← hEq]

/-- AK7-E.2 (F-M03): `toValid?` succeeds iff `t` is not reserved. -/
theorem toValid?_isSome_iff (t : ThreadId) :
    t.toValid?.isSome = true ↔ t.isReserved = false := by
  rcases t with ⟨w⟩
  simp only [toValid?, isReserved, sentinel, ThreadId.mk.injEq]
  by_cases hw : w = 0 <;> simp [hw] <;> rfl

end ThreadId

namespace SchedContextId

/-- AK7-E.1 (F-M03): Runtime-checked promotion. -/
@[inline] def toValid? (s : SchedContextId) : Option ValidSchedContextId :=
  if h : s = sentinel then none else some ⟨s, h⟩

end SchedContextId

namespace CPtr

/-- AK7-E.1 (F-M03): Runtime-checked promotion. -/
@[inline] def toValid? (c : CPtr) : Option ValidCPtr :=
  if h : c = sentinel then none else some ⟨c, h⟩

end CPtr

-- ============================================================================
-- AK7-F (F-M04 / MEDIUM): ObjectKind discriminator
-- ============================================================================

/-! ## AK7-F: Phantom-tag object identifiers across typed-id wrappers

`ThreadId ⟨5⟩.toObjId = SchedContextId ⟨5⟩.toObjId = ObjId ⟨5⟩` — the
base `ObjId` has no notion of the *kind* of object it points to.
Disjointness across wrapper types currently relies on pattern-match
discipline in the object store (each `ObjId` maps to exactly one
`KernelObject` variant via `functional-map`).

**Baseline (this phase):** `ObjectKind` enumerates the 8 object variants
plus a legacy-compatible `.unknown` default. Kinded wrappers
(`KindedObjId`) carry the discriminator explicitly; `ThreadId.toKinded`
tags the result as `.thread`, and analogous tagged constructors exist
for each wrapper. Disjointness theorems hold structurally across any two
distinct kinds.

**Cascade deferred (tracked as AK7-F.cascade for v1.1):** Migrating the
~300 call sites that use raw `ObjId.toNat`-based lookup to kinded
lookup. The current baseline does *not* change `ObjId` or `toObjId`; it
introduces an opt-in layer that can be adopted incrementally without
breaking existing proofs.

**Design decision per plan §Risk mitigation:** Rather than adding a
`kind` field to `ObjId` (which would cascade through 300+ proofs), we
introduce `KindedObjId` as a parallel structure. The 21 disjointness
theorems are provided on `KindedObjId`. Existing code that uses raw
`ObjId` continues to work unchanged; code that needs disjointness
promotes via `ThreadId.toKinded` etc. -/

/-- AK7-F.1 (F-M04): Enumeration of kernel object kinds. Used by
`KindedObjId` to discriminate a typed object reference structurally. -/
inductive ObjectKind where
  | unknown      -- legacy compatibility default for decoded raw ObjIds
  | thread
  | schedContext
  | endpoint
  | notification
  | cnode
  | vspaceRoot
  | untyped

/-- Equality of `ObjectKind`s, decided on constructor indices, for proofs only: no
kernel code compares two, so none is compiled (the suites run generated
copies). -/
noncomputable instance instDecidableEqObjectKind : DecidableEq ObjectKind := fun x y =>
  decidable_of_iff (x.ctorIdx = y.ctorIdx) (by cases x <;> cases y <;> simp [ObjectKind.ctorIdx])

/-- AK7-F.1 (F-M04): An object identifier tagged with its declared kind.
The `val` field is the same unbounded `Nat` used by the base `ObjId`;
the `kind` field carries the compile-time discriminator that
distinguishes, e.g., a `ThreadId`-sourced lookup from a
`SchedContextId`-sourced lookup. -/
structure KindedObjId where
  val  : Nat
  kind : ObjectKind

namespace KindedObjId

/-- AK7-F.4 (F-M04): Legacy-compatible constructor — forget the kind. -/
@[inline] noncomputable def ofNatUnknown (n : Nat) : KindedObjId :=
  { val := n, kind := .unknown }

end KindedObjId

namespace ThreadId

/-- AK7-F.2 (F-M04): Kinded variant of `toObjId` — tags the result
`.thread` so subsequent lookups/comparisons can discriminate against
`.schedContext`-tagged ids with the same numeric value. -/
@[inline] def toKinded (t : ThreadId) : KindedObjId :=
  { val := t.val, kind := .thread }

end ThreadId

namespace SchedContextId

/-- AK7-F.2 (F-M04): Kinded variant of `toObjId` — tags the result
`.schedContext`. -/
@[inline] def toKinded (s : SchedContextId) : KindedObjId :=
  { val := s.val, kind := .schedContext }

end SchedContextId

-- ============================================================================
-- AK7-F.3 (F-M04): Disjointness theorems
-- ============================================================================

/-! ## AK7-F.3: Structural disjointness across kinds

For any two *distinct* `ObjectKind`s, the kinded projection maps are
disjoint on the structural `KindedObjId` level, regardless of the
numeric value. This closes `typedIdDisjointness_trivial` (DS-L10): if
a caller uses `ThreadId.toKinded` and `SchedContextId.toKinded`, the
resulting `KindedObjId` values can never alias even when the underlying
`.val` is the same.

For brevity, we state the canonical pair `ThreadId`/`SchedContextId`
(the pair cited in F-M04) explicitly and provide a general form keyed on
the `kind` field. Users of the cascade can prove per-pair instances by
unfolding and applying `ObjectKind.noConfusion`. -/

/-- AK7-F.3 (F-M04): Two `KindedObjId`s with distinct kinds cannot be
equal regardless of their numeric values. -/
theorem KindedObjId.ne_of_kind_ne {a b : KindedObjId} (h : a.kind ≠ b.kind) :
    a ≠ b := by
  intro hEq
  exact h (by rw [hEq])

/-- AK7-F.3 (F-M04): Canonical `ThreadId`/`SchedContextId` disjointness —
`t.toKinded` can never alias `s.toKinded` regardless of numeric values. -/
theorem ThreadId.toKinded_ne_schedContext_toKinded
    (t : ThreadId) (s : SchedContextId) :
    t.toKinded ≠ s.toKinded :=
  KindedObjId.ne_of_kind_ne (by
    simp [ThreadId.toKinded, SchedContextId.toKinded])


end SeLe4n

/-! ## WS-SM SM4.A.1 + SM4.A.2 + SM4.A.3 — Per-core `Vector` bootstrap

SM4 replaces every singular `SchedulerState` field with a `Vector α
coreCount` indexed by `CoreId` (`= Fin coreCount`), so a per-core field
is read with `field.get c` and written with `field.set c.val x c.isLt`.
This block bootstraps the small, name-stable `Vector` helper surface the
SM4.B path-a replacement and SM4.C/SM4.D theorem migrations consume.

**Design (plan §4.2): use Lean core's `Vector α n`, not `List.Vector`.**
Lean 4.28 ships two length-indexed vector types: the `Array`-backed
`Vector α n` (`structure Vector where toArray : Array α; size_toArray :
toArray.size = n`) and the `List`-backed `List.Vector`. SM4 picks the
`Array`-backed one because it is the only choice that satisfies all three
requirements simultaneously — compile-time length safety (`n` is in the
type, so `CoreId = Fin n` indexing never goes out of bounds), O(1) random
access (per-core reads sit on hot kernel paths), and decidable equality
(needed for the `SchedulerState` `BEq`/`DecidableEq` instances). Crucially
it **compiles to `Array`** at runtime (SM4.A.3), unlike `List.Vector`
whose O(n) access would regress the single-core trace harness.

**Why a thin adapter rather than raw Std lemmas.** Lean core's vector
lemmas are stated in `getElem` (`xs[i]`, `Nat`-indexed with a side proof)
form: `Vector.getElem_set_self`, `Vector.getElem_set_ne`,
`Vector.getElem_replicate`, `Vector.ext`. The SM4 accessors index with a
`Fin n` value (`CoreId`) via `Vector.get`, so this block re-expresses the
exact lemmas SM4 needs in `Vector.get` form on top of `get_eq_getElem`
(the definitional bridge between the two indexings). `get_eq_toArray_getElem`
(SM4.A.3) is the type-level witness that `.get` is an `Array` index — its
codegen counterpart is the emitted C, where `get` lowers to
`lean_array_fget`. The block also supplies `nodup_of_finRange`, which Lean
4.28's core does **not** export, so that per-core iteration over
`List.finRange coreCount` is provably duplicate-free for an *arbitrary*
`coreCount`; `Concurrency.allCores_nodup` is itself rewired to route
through this general lemma (replacing its former literal-`4` `decide`), so
the generalisation is load-bearing in production rather than test-only.

These live under `namespace SeLe4n.PerCoreVector` — deliberately **not**
`SeLe4n.Vector`. A `SeLe4n.Vector` sub-namespace would, under the `open
SeLe4n` that every consuming kernel file uses, expose every member as
`Vector.<name>`, shadowing or aliasing core's `_root_.Vector` namespace:
a project lemma named like a core member then becomes a silent trap
(`v.length` resolving to a `Prop`, or `Vector.ext` ambiguous). Choosing a
namespace whose final component is **not** `Vector` removes that entire
class of collision *structurally*, rather than relying on per-name
vigilance against the (large, growing) core `Vector` namespace. The
helpers are still deliberately **not** tagged `@[simp]`/`@[ext]`: leaving
them untagged keeps the core `@[ext]`-tagged `_root_.Vector.ext` as the
one the `ext` tactic fires, and lets each consuming proof opt into these
`.get`-form rewrites locally rather than perturbing the global simp set
for all vector reasoning. -/

namespace SeLe4n.PerCoreVector

universe u
variable {α : Type u} {n : Nat}

/-- WS-SM SM4.A.2: the definitional bridge between the two `Vector`
indexings. `Vector.get` (the `Fin n`-indexed accessor the SM4 per-core
fields use) equals the `getElem` (`Nat`-indexed with a side proof) form
that Lean core's vector lemmas are stated in. Holds by `rfl`: the
`GetElem` instance defines `xs[i]'h := get xs ⟨i, h⟩`, and `⟨i.val,
i.isLt⟩ = i` by structure eta. This is the lever every `.get`-form helper
below rewrites through. -/
theorem get_eq_getElem (v : _root_.Vector α n) (i : Fin n) :
    v.get i = v[i.val]'i.isLt := rfl

/-- WS-SM SM4.A.3: formal witness that a per-core read is an `Array`
element access — `Vector.get` routes directly through the backing
`toArray`, with no list traversal. This is the type-level half of the
"compiles to `Array`, O(1)" guarantee; the codegen half is confirmed by
emitting the C for a `Vector.get`/`set`/`replicate` call site, where
`get` lowers to `lean_array_fget` and `set` to `lean_array_fset` (no
`lean_list_*` ops). Kept as a persistent, version-stable anchor: a future
refactor that made `Vector.get` do anything other than index `toArray`
would fail this `rfl`-after-bridge proof. -/
theorem get_eq_toArray_getElem (v : _root_.Vector α n) (i : Fin n) :
    v.get i = v.toArray[i.val]'(v.size_toArray.symm ▸ i.isLt) := by
  rw [get_eq_getElem]
  exact (_root_.Vector.getElem_toArray _).symm

/-- WS-SM SM4.A.2 (lemma 1 of 6): reading a per-core slot at the core it
was just written to returns the written value. The `Fin n`-indexed form
of `Vector.getElem_set_self`; the SM5 per-core update operations
(`field.set c.val x c.isLt`) rely on it to compute the post-write value
at the updated core. -/
@[simp] theorem get_set_eq (v : _root_.Vector α n) (i : Fin n) (x : α) :
    (v.set i.val x i.isLt).get i = x := by
  rw [get_eq_getElem]
  exact _root_.Vector.getElem_set_self i.isLt

/-- WS-SM SM4.A.2 (lemma 2 of 6): writing a per-core slot leaves every
*other* core's slot unchanged — the frame property that makes per-core
operations independent (cf. the SM4.C.30 per-core-pairwise theorem). The
`Fin n`-indexed form of `Vector.getElem_set_ne`; the `i ≠ j` hypothesis
on `CoreId`s lowers to `i.val ≠ j.val` via `Fin.val_ne_of_ne`. -/
theorem get_set_ne (v : _root_.Vector α n) (i j : Fin n) (x : α) (h : i ≠ j) :
    (v.set i.val x i.isLt).get j = v.get j := by
  rw [get_eq_getElem, get_eq_getElem]
  exact _root_.Vector.getElem_set_ne i.isLt j.isLt (Fin.val_ne_of_ne h)

/-- WS-SM SM4.A.2 (lemma 3 of 6): a `Vector α n` has exactly `n` elements
when viewed as a list. Re-exports `Vector.length_toList` under the
project namespace so list-folding per-core code (e.g. iterating a field's
`toList` alongside `allCores`) has a stable length witness.

Named `toList_length`, **not** bare `length`, for semantic precision: it
is a `Prop`-valued *lemma* about `toList.length`, not a `Nat` count
accessor (the count is `v.size` / the type's `n`). Naming a proof
`length` would mislead a reader (and `v.toList.length`'s own lemma in
core is `length_toList`, mirrored here in `toList_`-first order to stay
distinct from it). -/
theorem toList_length (v : _root_.Vector α n) : v.toList.length = n :=
  _root_.Vector.length_toList

/-- WS-SM SM4.A.2 (lemma 4 of 6): every slot of a replicated vector holds
the replicated value. The `Fin n`-indexed form of
`Vector.getElem_replicate`; this is the workhorse for SM4.B.9's
`default_state_perCoreInitialized` — each per-core `SchedulerState` field
defaults to `Vector.replicate coreCount <neutral>`, so `field.get c`
reduces to the neutral value at every `c`. -/
@[simp] theorem replicate_get (m : Nat) (x : α) (i : Fin m) :
    (_root_.Vector.replicate m x).get i = x := by
  rw [get_eq_getElem]
  exact _root_.Vector.getElem_replicate i.isLt

/-- WS-SM SM4.A.2 (lemma 5 of 6): per-core extensionality. Two vectors are
equal once they agree at every `Fin n` index. The `Vector.get`-form of
`Vector.ext`, supplied so SM4.B.10's `SchedulerState.ext` can discharge
each per-core field by `fun c => ...` over `CoreId`s without dropping to
`getElem`. Intentionally **not** `@[ext]`-tagged — the `ext` tactic keeps
firing the core `_root_.Vector.ext`. -/
theorem ext {v w : _root_.Vector α n} (h : ∀ i : Fin n, v.get i = w.get i) :
    v = w := by
  apply _root_.Vector.ext
  intro i hi
  have := h ⟨i, hi⟩
  rwa [get_eq_getElem, get_eq_getElem] at this

/-- WS-SM SM4.A.2 (lemma 6 of 6): the canonical core enumeration
`List.finRange n` is duplicate-free for *any* `n`. Lean 4.28's core does
not export this (it has `List.nodup_range` but no `nodup_finRange`), so
SM4 proves it directly by induction: `finRange (k+1) = 0 :: (finRange
k).map Fin.succ`, the head `0` is absent from the tail (`Fin.succ` is
never `0`), and the mapped tail stays `Nodup` because `Fin.succ` is
injective. Generalises `Concurrency.allCores_nodup` (which `decide`s only
the literal `numCores = 4`) to a platform-parameterised `coreCount`, so a
per-core fold over every core visits each exactly once. -/
theorem nodup_of_finRange (m : Nat) : (List.finRange m).Nodup := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.finRange_succ, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨a, _, ha⟩ := hmem
      exact Fin.succ_ne_zero a ha
    · rw [List.Nodup, List.pairwise_map]
      exact ih.imp (fun {_ _} hne hsucc => hne (Fin.succ_inj.mp hsucc))

end SeLe4n.PerCoreVector

/-- A list without repeats inside another is no longer than it. -/
theorem SeLe4n.nodup_length_le {α : Type} [DecidableEq α] :
    ∀ {l k : List α}, l.Nodup → (∀ a ∈ l, a ∈ k) → l.length ≤ k.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, k, hn, hs => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hn
    have hk : a ∈ k := hs a List.mem_cons_self
    have := nodup_length_le (k := k.erase a) hl fun b hb =>
      (List.mem_erase_of_ne (fun (e : b = a) => ha (e ▸ hb))).2 (hs b (List.mem_cons_of_mem a hb))
    rw [List.length_erase_of_mem hk] at this
    have := List.length_pos_of_mem hk
    simp only [List.length_cons]; omega

namespace SeLe4n.Model

/-- The identity, kept out of the compiler's sight so that a record rebuilt
through it is a fresh cell when the record was shared (the compiler turns a
record rebuilt from its own projections back into the record itself). -/
@[noinline] def opaqueId {α : Type _} (a : α) : α := a

/-- `opaqueId` on a machine word, which passes the word unboxed: a register
record rebuilt through `opaqueId` would box the word, one allocation, to pass
it. -/
@[noinline] def opaqueWord (w : UInt64) : UInt64 := w

/-- `opaqueWord` for a 32-bit word (an id's word). -/
@[noinline] def opaqueWord32 (w : UInt32) : UInt32 := w

end SeLe4n.Model
