/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Model.Object.Structures

/-!
# Objects that enter the store own their cells

WS-ZA.  An object built from constant fields (a boot image's initial objects,
the default object a retype creates) is a closed term: the compiled kernel
holds it as one shared static value, so the first in-place write to it (a
signal's pending badge, a send's queue end) finds it shared and copies it.
`KernelObject.unshare` is the identity in the specification; as compiled
(`unshare_eq_impl`) it rebuilds the object's record, and the register file,
slot table or mapping and epoch tables an in-place write reaches, into cells nobody else
holds, so that copy happens once where the object enters the store and never
on a syscall.
-/

namespace SeLe4n.Model

/-- The identity, kept out of the compiler's sight so that a record rebuilt
through it is a fresh cell when the record was shared (the compiler turns a
record rebuilt from its own projections back into the record itself). -/
@[noinline] def opaqueId {α : Type _} (a : α) : α := a

/-- `opaqueId` on a machine word, which passes the word unboxed: a register
record rebuilt through `opaqueId` would box the word, one allocation, to pass
it. -/
@[noinline] def opaqueWord (w : UInt64) : UInt64 := w

/-- The identity: an object whose cells are rebuilt when shared. -/
noncomputable def KernelObject.unshare (o : KernelObject) : KernelObject := o

@[simp] theorem KernelObject.unshare_eq (o : KernelObject) : o.unshare = o := rfl

/-- A page table's slot cell, rebuilt when shared so the table owns its list
cell and its slot record (WS-ZA ZA5.4). -/
@[inline] def unshareTableSlot (s : PageTableSlot) : PageTableSlot :=
  { s with levelWord := opaqueWord s.levelWord }

/-- `KernelObject.unshare` as compiled.  Each record is rebuilt with one field
passed through `opaqueId`, so a shared record is copied and an exclusive one
written in place; a thread's register file, its saved FP/SIMD context (so the
first release of its registers captures into a context the thread owns,
`ffi_fp_capture_into`) and its slot words, a CNode's slot words, a VSpace root's top-level entries, and a
page table's slot
cell, are rebuilt the same way. -/
def KernelObject.unshareImpl : KernelObject → KernelObject
  | .tcb t => .tcb { t with
      tid := ⟨opaqueWord t.tid.word⟩
      spaceCaps := t.spaceCaps.unshare
      spaceLinks := ⟨t.spaceLinks.1.unshare, by rw [WordArray.unshare_eq]; exact t.spaceLinks.2⟩
      registerContext := { t.registerContext with x0 := opaqueWord t.registerContext.x0 }
      fpContext := { t.fpContext with v0Lo := opaqueWord t.fpContext.v0Lo } }
  | .endpoint e => .endpoint { e with sendHeadCode := opaqueWord e.sendHeadCode }
  | .notification n => .notification { n with state := opaqueId n.state }
  | .cnode c => .cnode { c with
      caps := c.caps.unshare
      links := c.links.unshare
      links_size := by rw [WordArray.unshare_eq]; exact c.links_size
      occ := c.occ.unshare
      occ_size := by rw [WordArray.unshare_eq]; exact c.occ_size
      occ_agree := by
        rw [CapArray.unshare_eq, WordArray.unshare_eq]; exact c.occ_agree }
  | .vspaceRoot v => .vspaceRoot { v with
      asid := opaqueId v.asid
      topEntries := v.topEntries.unshare }
  | .untyped u => .untyped { u with regionBase := SeLe4n.PAddr.ofWord (opaqueWord u.regionBase.word) }
  | .schedContext sc => .schedContext { sc with scId := ⟨opaqueWord sc.scId.word⟩ }
  | .reply r => .reply { r with replyId := ⟨opaqueWord r.replyId.word⟩ }
  | .frame f => .frame { f with base := SeLe4n.PAddr.ofWord (opaqueWord f.base.word) }
  | .pageTable p => .pageTable { p with
      base := SeLe4n.PAddr.ofWord (opaqueWord p.base.word)
      slotCell := Quot.lift (fun a => Squash.mk (a.map unshareTableSlot))
        (fun _ _ _ => Subsingleton.elim _ _) p.slotCell
      entries := p.entries.unshare }
  -- WS-SX SX53.2 part 8: a pool's record and its binding array.
  | .asidPool p => .asidPool { slot := opaqueId p.slot, entries := p.entries.unshare }

@[csimp] theorem KernelObject.unshare_eq_impl :
    @KernelObject.unshare = @KernelObject.unshareImpl := by
  funext o
  cases o
  case cnode c =>
    simp only [KernelObject.unshare, KernelObject.unshareImpl, CapArray.unshare_eq,
      WordArray.unshare_eq]
  case vspaceRoot v =>
    simp only [KernelObject.unshare, KernelObject.unshareImpl, opaqueId,
      TableEntries.unshare]
  case pageTable p =>
    simp only [KernelObject.unshare, KernelObject.unshareImpl, opaqueWord,
      SeLe4n.PAddr.ofWord_word, TableEntries.unshare, PageTableObject.with_slotCell]
  case tcb t =>
    simp only [KernelObject.unshare, KernelObject.unshareImpl, CapArray.unshare_eq,
      WordArray.unshare_eq, opaqueWord]
  case asidPool p =>
    simp only [KernelObject.unshare, KernelObject.unshareImpl, SeLe4n.WordVec.unshare_eq, opaqueId]
  all_goals
    simp only [KernelObject.unshare, KernelObject.unshareImpl, opaqueId, opaqueWord,
      SeLe4n.PAddr.ofWord_word]

/-- **An object built from constant fields, given its own cells where it is
built**: the identity (`unshare`).  A carve's default endpoint or notification
is a closed term, which the compiler hoists to one shared static value, and a
call of `unshare` on a closed term is itself a closed term it would hoist.
`never_extract` keeps this call where it is written, so the rebuild it compiles
to (`unshareImpl`) runs on every carve and the first in-place write to the
object finds it unshared. -/
@[noinline, never_extract] def KernelObject.unshareFresh (o : KernelObject) : KernelObject :=
  o.unshare

@[simp] theorem KernelObject.unshareFresh_eq (o : KernelObject) : o.unshareFresh = o := rfl

end SeLe4n.Model
