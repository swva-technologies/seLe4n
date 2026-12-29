-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Lifecycle.TcbRegisters.Spec

/-!
# The register operations as compiled (WS-SX SX74.1)

Each write a register operation makes, in a form that allocates nothing, and
the proof that it is the specification's:

* the read's overflow words recorded on byte counters (`readOverflowLoop`), as
  the long send copies its overflow (`overflowCopyLoop`);
* the read's reply, its buffer read in continuation form
  (`readRegistersReplyImpl`);
* the write's registers, every message word read before the target's record
  is written and each field updated in place (`writeMessageRegisters`);
* the copy's registers, each field updated in place (`copyContext`).
-/

namespace SeLe4n.Kernel.Lifecycle.TcbRegisters

open SeLe4n.Model
open SeLe4n.Kernel.Architecture.UserContext

/-! ## The read's reply -/

/-- `readOverflowStore` on byte counters: the slot index `i` and the slots
left `fuel` (`readOverflowLoop_eq`). -/
def readOverflowLoop (S : SystemState) (r : SeLe4n.ThreadId) (src : SeLe4n.RegisterFile)
    (i fuel : UInt8) : SystemState :=
  if _h : fuel = 0 then S else
  match overflowSlotOf S r i.toNat with
  | some pa => readOverflowLoop
      (S.recordPhysicalWrite (.storeUserWord pa (userRegister src (i + 4).toNat))) r src
      (i + 1) (fuel - 1)
  | none => S
  termination_by fuel.toNat
  decreasing_by
    have : fuel.toNat ≠ 0 := fun e => _h (UInt8.toNat_inj.mp e)
    rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simp; omega))]
    simp only [UInt8.reduceToNat]
    omega

/-- The store writes no slot past the last: only the slots below
`maxOverflowSlots` resolve. -/
theorem readOverflowStore_clamp (r : SeLe4n.ThreadId) (src : SeLe4n.RegisterFile) :
    ∀ (n i : Nat) (S : SystemState),
      readOverflowStore S r src i n = readOverflowStore S r src i (min n (116 - i))
  | 0, _, _ => by simp only [Nat.zero_min]
  | n + 1, i, S => by
    by_cases hi : 116 ≤ i
    · rw [show 116 - i = 0 by omega, Nat.min_zero]
      simp only [readOverflowStore, overflowSlotOf_past S r i hi]
    · rw [show min (n + 1) (116 - i) = min n (116 - (i + 1)) + 1 by omega]
      simp only [readOverflowStore]
      split
      · rw [← readOverflowStore_clamp r src n (i + 1)]
      · rfl

theorem readOverflowLoop_eq (r : SeLe4n.ThreadId) (src : SeLe4n.RegisterFile) :
    ∀ (m : Nat) (S : SystemState) (i fuel : UInt8), fuel.toNat = m → i.toNat + m + 4 < 256 →
      readOverflowLoop S r src i fuel = readOverflowStore S r src i.toNat m
  | 0, S, i, fuel, hf, _ => by
    have : fuel = 0 := UInt8.toNat_inj.mp hf
    subst this
    rw [readOverflowLoop]
    simp only [dite_true]
    rfl
  | m + 1, S, i, fuel, hf, hi => by
    have hne : fuel ≠ 0 := fun e => by subst e; simp at hf
    rw [readOverflowLoop, dite_eq_right hne]
    simp only [readOverflowStore]
    cases hS : overflowSlotOf S r i.toNat with
    | none => rfl
    | some pa =>
      have hi1 : (i + 1).toNat = i.toNat + 1 := by
        simp only [UInt8.toNat_add, UInt8.reduceToNat]; omega
      have hi4 : (i + 4).toNat = i.toNat + 4 := by
        simp only [UInt8.toNat_add, UInt8.reduceToNat]; omega
      have hf1 : (fuel - 1).toNat = m := by
        rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simp; omega))]
        simp only [UInt8.reduceToNat]; omega
      dsimp only
      rw [readOverflowLoop_eq r src m _ (i + 1) (fuel - 1) hf1 (by omega), hi1, hi4]

/-- `readOverflowStore` as compiled (`readOverflowStore_eq_loop`): past the
last slot nothing is written, and below it the store runs on bytes. -/
def readOverflowStoreImpl (S : SystemState) (r : SeLe4n.ThreadId) (src : SeLe4n.RegisterFile)
    (i n : Nat) : SystemState :=
  if 116 ≤ i then S else readOverflowLoop S r src (UInt8.ofNat i) (UInt8.ofNat (min n 116))

@[csimp] theorem readOverflowStore_eq_loop : @readOverflowStore = @readOverflowStoreImpl := by
  funext S r src i n
  unfold readOverflowStoreImpl
  split
  · rename_i hi
    rw [readOverflowStore_clamp, show 116 - i = 0 by omega, Nat.min_zero]
    rfl
  · rename_i hi
    have hI : (UInt8.ofNat i).toNat = i := by simp only [UInt8.toNat_ofNat']; omega
    have hN : (UInt8.ofNat (min n 116)).toNat = min n 116 := by
      simp only [UInt8.toNat_ofNat']; omega
    rw [readOverflowLoop_eq r src (min n 116) S _ _ hN (by omega), hI,
      readOverflowStore_clamp r src n i, readOverflowStore_clamp r src (min n 116) i]
    congr 1
    omega

/-- The reply's overflow store, from slot `0`, as the loop on bytes: the count
narrowed to a byte before the four inline registers are taken off, so no
number is subtracted. -/
theorem readOverflowStore_zero_eq_loop (S : SystemState) (r : SeLe4n.ThreadId)
    (src : SeLe4n.RegisterFile) (n : Nat) :
    readOverflowStore S r src 0 (n - 4) =
      readOverflowLoop S r src 0
        (if UInt8.ofNat (min n 120) ≤ 4 then 0 else UInt8.ofNat (min n 120) - 4) := by
  have hk : (UInt8.ofNat (min n 120)).toNat = min n 120 := by
    simp only [UInt8.toNat_ofNat']; omega
  have hF : (if UInt8.ofNat (min n 120) ≤ 4 then (0 : UInt8)
      else UInt8.ofNat (min n 120) - 4).toNat = min (n - 4) (116 - 0) := by
    split
    · rename_i h
      have := UInt8.le_iff_toNat_le.mp h
      simp only [UInt8.reduceToNat] at this ⊢; omega
    · rename_i h
      have h' : ¬ (min n 120 ≤ 4) := fun h2 =>
        h (UInt8.le_iff_toNat_le.mpr (by simp only [UInt8.reduceToNat]; omega))
      rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simp only [UInt8.reduceToNat]; omega))]
      simp only [UInt8.reduceToNat]; omega
  rw [readOverflowStore_clamp r src (n - 4) 0,
    readOverflowLoop_eq r src _ S 0 _ hF (by simp only [UInt8.reduceToNat]; omega)]
  rfl

/-- `readRegistersReply` as compiled: whether the caller has a buffer read in
continuation form, so no `Option` is built. -/
def readRegistersReplyImpl (st : SystemState) (caller : SeLe4n.ThreadId)
    (src : SeLe4n.RegisterFile) (n : Nat) : SystemState :=
  match st.getTcb? caller with
  | none => st
  | some t =>
    if !t.trappedCall then st
    else
      let len := Architecture.IpcBufferRead.bufferFrameBaseK st true t.ipcBufferCap t.ipcBuffer
        (fun _ => min n 4) (fun _ => n)
      let k : UInt8 := UInt8.ofNat (min n 120)
      let st1 := readOverflowLoop st caller src 0 (if k ≤ 4 then 0 else k - 4)
      st1.updateTcb caller fun t' =>
        { t' with registerContext := readRegistersReplyFile t'.registerContext n len src }

@[csimp] theorem readRegistersReply_eq_impl : @readRegistersReply = @readRegistersReplyImpl := by
  funext st caller src n
  unfold readRegistersReply readRegistersReplyImpl
  cases st.getTcb? caller with
  | none => rfl
  | some t =>
  dsimp only
  by_cases hC : (!t.trappedCall) = true
  · simp only [hC, ↓reduceIte]
  simp only [hC, Bool.false_eq_true, ↓reduceIte]
  rw [Architecture.IpcBufferRead.bufferFrameBaseK_eq, readOverflowStore_zero_eq_loop]
  unfold Architecture.IpcBufferRead.lookupIPCBuffer
  cases Architecture.IpcBufferRead.bufferFrameBase? st true t.ipcBufferCap t.ipcBuffer <;> rfl

/-! ## The write's registers -/

/-- Overflow word `j` of a message whose buffer is at `base`, or `0` when the
caller has none (`has`).  Out of line, so the read's branch is no join point
inside the file's update: the compiler places the file's constructor in each
branch of the last register's test, and reuses the target's file only where
that branch holds no case of its own. -/
@[noinline] def overflowWordOr (m : @& SeLe4n.MachineState) (has : Bool) (base : SeLe4n.PAddr)
    (j : Nat) : UInt64 :=
  if has then Architecture.IpcBufferRead.userWordAt m
    (Architecture.IpcBufferRead.ipcBufferWordAt base j) else 0

/-- Message word `i + 2` of a message whose words `2` and `3` are `w2`, `w3`
and whose overflow is read by `overflowWordOr`: the value `WriteRegisters`
gives user register `i`. -/
@[inline] def writeValueOf (m : SeLe4n.MachineState) (has : Bool) (base : SeLe4n.PAddr)
    (w2 w3 : UInt64) (i : Nat) : UInt64 :=
  if i = 0 then w2 else if i = 1 then w3 else overflowWordOr m has base (i - 2)

/-- `a` when `c` holds, else `b`, out of line (see `writtenFile`). -/
@[noinline, nospecialize] def wordIf (c : Prop) [Decidable c] (a b : UInt64) : UInt64 := if c then a else b

/-- Overflow word `j` when `c` holds, else `old`, out of line (see `writtenFile`). -/
@[noinline, nospecialize] def overflowOr (c : Prop) [Decidable c] (m : @& SeLe4n.MachineState) (has : Bool)
    (base : SeLe4n.PAddr) (j : Nat) (old : UInt64) : UInt64 :=
  if c then overflowWordOr m has base j else old

/-- Overflow word `0`, sanitised as a saved program status, when `c` holds, else
`old`, out of line (see `writtenFile`). -/
@[noinline, nospecialize] def pstateOr (c : Prop) [Decidable c] (m : @& SeLe4n.MachineState) (has : Bool)
    (base : SeLe4n.PAddr) (old : UInt64) : UInt64 :=
  if c then sanitiseUserPstate (overflowWordOr m has base 0) else old

/-- **`writeUserRegisters` on `writeValueOf`, field by field**: each register
updated in its cell, so an exclusively held file is written in place.  Each
register's test is a call (`wordIf`, `overflowOr`, `pstateOr`), so no join
point stands in front of the file's update, where the compiler rebuilds the
file rather than reuse it. -/
@[inline] def writtenFile (rf : SeLe4n.RegisterFile) (n : Nat) (m : SeLe4n.MachineState)
    (has : Bool) (base : SeLe4n.PAddr) (w2 w3 : UInt64) : SeLe4n.RegisterFile :=
  let fip := wordIf (0 < n) w2 rf.faultIp
  { rf with
    faultIp := fip, pc := fip,
    sp := wordIf (1 < n) w3 rf.sp,
    pstate := pstateOr (2 < n) m has base rf.pstate,
    x0 := overflowOr (3 < n) m has base 1 rf.x0,
    x1 := overflowOr (4 < n) m has base 2 rf.x1,
    x2 := overflowOr (5 < n) m has base 3 rf.x2,
    x3 := overflowOr (6 < n) m has base 4 rf.x3,
    x4 := overflowOr (7 < n) m has base 5 rf.x4,
    x5 := overflowOr (8 < n) m has base 6 rf.x5,
    x6 := overflowOr (9 < n) m has base 7 rf.x6,
    x7 := overflowOr (10 < n) m has base 8 rf.x7,
    x8 := overflowOr (11 < n) m has base 9 rf.x8,
    x16 := overflowOr (12 < n) m has base 10 rf.x16,
    x17 := overflowOr (13 < n) m has base 11 rf.x17,
    x18 := overflowOr (14 < n) m has base 12 rf.x18,
    x29 := overflowOr (15 < n) m has base 13 rf.x29,
    x30 := overflowOr (16 < n) m has base 14 rf.x30,
    x9 := overflowOr (17 < n) m has base 15 rf.x9,
    x10 := overflowOr (18 < n) m has base 16 rf.x10,
    x11 := overflowOr (19 < n) m has base 17 rf.x11,
    x12 := overflowOr (20 < n) m has base 18 rf.x12,
    x13 := overflowOr (21 < n) m has base 19 rf.x13,
    x14 := overflowOr (22 < n) m has base 20 rf.x14,
    x15 := overflowOr (23 < n) m has base 21 rf.x15,
    x19 := overflowOr (24 < n) m has base 22 rf.x19,
    x20 := overflowOr (25 < n) m has base 23 rf.x20,
    x21 := overflowOr (26 < n) m has base 24 rf.x21,
    x22 := overflowOr (27 < n) m has base 25 rf.x22,
    x23 := overflowOr (28 < n) m has base 26 rf.x23,
    x24 := overflowOr (29 < n) m has base 27 rf.x24,
    x25 := overflowOr (30 < n) m has base 28 rf.x25,
    x26 := overflowOr (31 < n) m has base 29 rf.x26,
    x27 := overflowOr (32 < n) m has base 30 rf.x27,
    x28 := overflowOr (33 < n) m has base 31 rf.x28,
    tpidr := overflowOr (34 < n) m has base 32 rf.tpidr,
    tpidrro := overflowOr (35 < n) m has base 33 rf.tpidrro }

/-- `writeUserRegisters` reads only the values of the user registers there
are. -/
theorem writeUserRegisters_congr (rf : SeLe4n.RegisterFile) (n : Nat) {v v' : Nat → UInt64}
    (h : ∀ i, i < userRegisterCount → v i = v' i) :
    writeUserRegisters rf n v = writeUserRegisters rf n v' := by
  unfold userRegisterCount frameRegisterCount gpRegisterCount at h
  cases rf
  simp only [writeUserRegisters, SeLe4n.RegisterFile.ofWords, userRegisterOfWord?,
    h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide), h 9 (by decide), h 10 (by decide), h 11 (by decide), h 12 (by decide), h 13 (by decide), h 14 (by decide), h 15 (by decide), h 16 (by decide), h 17 (by decide), h 18 (by decide), h 19 (by decide), h 20 (by decide), h 21 (by decide), h 22 (by decide), h 23 (by decide), h 24 (by decide), h 25 (by decide), h 26 (by decide), h 27 (by decide), h 28 (by decide), h 29 (by decide), h 30 (by decide), h 31 (by decide), h 32 (by decide), h 33 (by decide), h 34 (by decide), h 35 (by decide)]

theorem writeUserRegisters_writeValueOf (rf : SeLe4n.RegisterFile) (n : Nat)
    (m : SeLe4n.MachineState) (has : Bool) (base : SeLe4n.PAddr) (w2 w3 : UInt64) :
    writeUserRegisters rf n (writeValueOf m has base w2 w3) = writtenFile rf n m has base w2 w3 := by
  cases rf
  rfl

/-- **The write's registers as compiled**: the caller's message words `2`, `3`
and its buffer read first, then the target's record updated in its cell
(`writeMessageRegisters_eq`).  Nothing the update reads is the state's own
record, so the state stays exclusive. -/
def writeMessageRegisters (st : SystemState) (caller tid : SeLe4n.ThreadId) (n : Nat) :
    SystemState :=
  let m := st.machine
  match st.getTcb? caller with
  | none =>
    st.updateTcb tid fun t =>
      { t with registerContext := writtenFile t.registerContext n m false (SeLe4n.PAddr.ofWord 0) 0 0 }
  | some ct =>
    let w2 := ct.registerContext.x4
    let w3 := ct.registerContext.x5
    Architecture.IpcBufferRead.bufferFrameBaseK st false ct.ipcBufferCap ct.ipcBuffer
      (fun _ => st.updateTcb tid fun t =>
        { t with registerContext := writtenFile t.registerContext n m false (SeLe4n.PAddr.ofWord 0) w2 w3 })
      (fun base => st.updateTcb tid fun t =>
        { t with registerContext := writtenFile t.registerContext n m true base w2 w3 })

theorem writeMessageRegisters_eq (st : SystemState) (caller tid : SeLe4n.ThreadId) (n : Nat) :
    writeMessageRegisters st caller tid n =
      writeContext st tid fun rf => writeUserRegisters rf n fun i => messageWordOf st caller (i + 2) := by
  unfold writeMessageRegisters writeContext
  have hOv : ∀ j, j < 116 → overflowWordAt st caller j =
      match st.getTcb? caller with
      | some ct => Architecture.IpcBufferRead.bufferFrameBaseK st false ct.ipcBufferCap
          ct.ipcBuffer (fun _ => 0) (fun base => Architecture.IpcBufferRead.userWordAt st.machine
            (Architecture.IpcBufferRead.ipcBufferWordAt base j))
      | none => 0 := by
    intro j hj
    unfold overflowWordAt Architecture.IpcBufferRead.ipcBufferReadMrK
    have hM : Architecture.IpcBufferRead.maxOverflowSlots = 116 := by decide
    rw [hM, ite_eq_right (by omega : ¬ j ≥ 116)]
    cases st.getTcb? caller <;> rfl
  cases hC : st.getTcb? caller with
  | none =>
    dsimp only
    congr 1; funext t; congr 1
    rw [← writeUserRegisters_writeValueOf]
    apply writeUserRegisters_congr
    intro i hi
    unfold messageWordOf writeValueOf overflowWordOr
    unfold userRegisterCount frameRegisterCount gpRegisterCount at hi
    by_cases h0 : i = 0
    · subst h0; simp [hC]
    by_cases h1 : i = 1
    · subst h1; simp [hC]
    rw [ite_eq_right (by omega : ¬ i + 2 < 4), hOv _ (by omega), hC]
    simp [h0, h1]
  | some ct =>
    dsimp only
    rw [Architecture.IpcBufferRead.bufferFrameBaseK_eq]
    have hOv' := fun j hj => (hOv j hj).trans (by rw [hC])
    simp only [Architecture.IpcBufferRead.bufferFrameBaseK_eq] at hOv'
    cases hB : Architecture.IpcBufferRead.bufferFrameBase? st false ct.ipcBufferCap ct.ipcBuffer with
    | none =>
      dsimp only
      congr 1; funext t; congr 1
      rw [← writeUserRegisters_writeValueOf]
      apply writeUserRegisters_congr
      intro i hi
      unfold messageWordOf writeValueOf overflowWordOr
      unfold userRegisterCount frameRegisterCount gpRegisterCount at hi
      by_cases h0 : i = 0
      · subst h0; simp [hC]; rfl
      by_cases h1 : i = 1
      · subst h1; simp [hC]; rfl
      rw [ite_eq_right (by omega : ¬ i + 2 < 4), hOv' _ (by omega), hB]
      simp [h0, h1]
    | some base =>
      dsimp only
      congr 1; funext t; congr 1
      rw [← writeUserRegisters_writeValueOf]
      apply writeUserRegisters_congr
      intro i hi
      unfold messageWordOf writeValueOf overflowWordOr
      unfold userRegisterCount frameRegisterCount gpRegisterCount at hi
      by_cases h0 : i = 0
      · subst h0; simp [hC]; rfl
      by_cases h1 : i = 1
      · subst h1; simp [hC]; rfl
      rw [ite_eq_right (by omega : ¬ i + 2 < 4), hOv' _ (by omega), hB,
        show i + 2 - 4 = i - 2 by omega]
      simp only [h0, h1, ↓reduceIte]

/-! ## The copy's registers -/

/-- The frame registers of `d` taken from `s` (the restart PC as the program
counter too).  Out of line: inlined under `integerFrom`, the two updates fold
into one constructor whose every field is `s`'s, which the compiler builds
afresh rather than reuse `d`. -/
@[noinline] def frameFrom (s : @& SeLe4n.RegisterFile) (d : SeLe4n.RegisterFile) : SeLe4n.RegisterFile :=
  { d with
    faultIp := s.faultIp, pc := s.faultIp, sp := s.sp, pstate := s.pstate,
    x0 := s.x0, x1 := s.x1, x2 := s.x2, x3 := s.x3, x4 := s.x4, x5 := s.x5,
    x6 := s.x6, x7 := s.x7, x8 := s.x8, x16 := s.x16, x17 := s.x17,
    x18 := s.x18, x29 := s.x29, x30 := s.x30 }

/-- The general-purpose registers of `d` taken from `s`. -/
@[inline] def integerFrom (s d : SeLe4n.RegisterFile) : SeLe4n.RegisterFile :=
  { d with
    x9 := s.x9, x10 := s.x10, x11 := s.x11, x12 := s.x12, x13 := s.x13,
    x14 := s.x14, x15 := s.x15, x19 := s.x19, x20 := s.x20, x21 := s.x21,
    x22 := s.x22, x23 := s.x23, x24 := s.x24, x25 := s.x25, x26 := s.x26,
    x27 := s.x27, x28 := s.x28, tpidr := s.tpidr, tpidrro := s.tpidrro }

/-- **`copyUserRegisters`, by its two flags**: each arm updates `d` straight
through, with no test per register, so an exclusively held file is written in
place (a test per register put a join point in front of the update, where the
compiler rebuilds the file). -/
@[inline] def copiedFile (s d : SeLe4n.RegisterFile) (frame integer : Bool) :
    SeLe4n.RegisterFile :=
  match frame, integer with
  | true, true => integerFrom s (frameFrom s d)
  | true, false => frameFrom s d
  | false, true => integerFrom s d
  | false, false => d

theorem copyUserRegisters_eq_copiedFile (s d : SeLe4n.RegisterFile) (frame integer : Bool) :
    copyUserRegisters s d frame integer = copiedFile s d frame integer := by
  cases s; cases d; cases frame <;> cases integer <;> rfl

/-- A context copied onto itself changes only its program counter, set to its
restart PC when the frame is copied. -/
theorem copyUserRegisters_self (rf : SeLe4n.RegisterFile) (frame integer : Bool) :
    copyUserRegisters rf rf frame integer =
      if frame then { rf with pc := rf.faultIp } else rf := by
  cases rf; cases frame <;> cases integer <;> rfl

/-- **The copy's registers as compiled** (`copyContext_eq`): the source's file
read first and the target's record updated in its cell; a thread copied onto
itself has only its program counter rewritten, so no file is held across the
update of the one it is. -/
def copyContext (st : SystemState) (src dest : SeLe4n.ThreadId) (frame integer : Bool) :
    SystemState :=
  if src.word = dest.word then
    st.updateTcb dest fun t =>
      { t with registerContext :=
          if frame then { t.registerContext with pc := t.registerContext.faultIp }
          else t.registerContext }
  else
    let s := contextOf st src
    st.updateTcb dest fun t =>
      { t with registerContext := copiedFile s t.registerContext frame integer }

theorem copyContext_eq (st : SystemState) (src dest : SeLe4n.ThreadId) (frame integer : Bool) :
    copyContext st src dest frame integer =
      writeContext st dest fun rf => copyUserRegisters (contextOf st src) rf frame integer := by
  unfold copyContext writeContext
  by_cases hE : src.word = dest.word
  · have hS : src = dest := by cases src; cases dest; cases hE; rfl
    subst hS
    rw [ite_eq_left (rfl : src.word = src.word)]
    cases hT : st.getTcb? src with
    | none => rw [SystemState.updateTcb_eq_self_of_none hT, SystemState.updateTcb_eq_self_of_none hT]
    | some t =>
      rw [SystemState.updateTcb_eq_of_some hT, SystemState.updateTcb_eq_of_some hT]
      simp only [contextOf, hT, copyUserRegisters_self]
  · rw [ite_eq_right hE]
    dsimp only
    congr 1; funext t; congr 1
    rw [copyUserRegisters_eq_copiedFile]

/-- The bank write keeps every thread's saved registers. -/
theorem contextOf_writeRunningBank (st : SystemState) (c : Concurrency.CoreId)
    (tid : SeLe4n.ThreadId) (f : SeLe4n.RegisterFile → SeLe4n.RegisterFile) (t : SeLe4n.ThreadId) :
    contextOf (writeRunningBank st c tid f) t = contextOf st t := by
  unfold writeRunningBank
  split <;> rfl

/-- Core `c`'s bank with `s` copied into it (`copiedFile`), out of line, so the
caller hands over the machine record it owns and the copy's tests are no join
point in front of the state's update (where the compiler rebuilds the record
rather than reuse it). -/
@[noinline] def bankCopied (ms : SeLe4n.MachineState) (c : Concurrency.CoreId)
    (s : @& SeLe4n.RegisterFile) (frame integer : Bool) : SeLe4n.MachineState :=
  ms.modifyRegsOnCore c fun b => copiedFile s b frame integer

/-- **The running target's bank written as compiled** (`writeRunningBankCopied_eq`):
the core's slot compared with the target's code, and the copy written into the
file the bank's array hands over, so an exclusively held bank is written in
place. -/
@[inline] def writeRunningBankCopied (st : SystemState) (c : Concurrency.CoreId) (dest : SeLe4n.ThreadId)
    (s : SeLe4n.RegisterFile) (frame integer : Bool) : SystemState :=
  if SeLe4n.ThreadId.linkIs (st.scheduler.currentCode.get c) dest then
    { st with machine := bankCopied st.machine c s frame integer }
  else st

theorem writeRunningBankCopied_eq (st : SystemState) (c : Concurrency.CoreId) (dest : SeLe4n.ThreadId)
    (s : SeLe4n.RegisterFile) (frame integer : Bool) :
    writeRunningBankCopied st c dest s frame integer =
      writeRunningBank st c dest fun rf => copyUserRegisters s rf frame integer := by
  unfold writeRunningBankCopied writeRunningBank
  have hI := SchedulerState.currentOnCore_eq_some_iff st.scheduler c dest
  by_cases h : st.scheduler.currentOnCore c = some dest
  · rw [ite_eq_left (hI.mp h), ite_eq_left h]
    simp only [bankCopied, copyUserRegisters_eq_copiedFile]
  · rw [ite_eq_right (fun h' => h (hI.mpr h')), ite_eq_right h]

end SeLe4n.Kernel.Lifecycle.TcbRegisters
