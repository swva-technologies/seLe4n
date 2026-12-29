-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Model.State
import SeLe4n.Kernel.Architecture.PageTable
import SeLe4n.Kernel.Architecture.LittleEndianWords

/-! # AK4-A.1: IPC-buffer overflow read helper

On ARM64 the default syscall register layout (`arm64DefaultLayout`) reserves
four inline message registers (x2–x5). Syscalls whose `MessageInfo.length > 4`
must spill the remaining message registers into the caller's IPC buffer
(seL4 convention). This module provides `ipcBufferReadMr`, a pure, read-only
helper that finds the caller's IPC buffer through the frame capability in
its buffer slot (`lookupIPCBuffer`) and returns the `UInt64` stored at overflow slot `idx`.

**Key properties:**
- `ipcBufferReadMr : SystemState → ThreadId → Nat → Except IpcBufferReadError UInt64`
  is structurally read-only: the return type contains no `SystemState`, so
  Lean's type system guarantees no state modification. The function reads the
  TCB, the VSpace root, the mapping table, and the physical memory, but
  never writes.
- All failure modes surface as an abstract `IpcBufferReadError` that callers
  collapse into a single `KernelError.invalidMessageInfo` (matching seL4).
- The read scope is the caller's own IPC buffer only — every access is keyed
  on the `tid` argument, with no iteration over the object index or other
  threads' state. See `ipcBufferReadMr_reads_only_caller_tcb` for the
  formal witness of this property.

**Layout contract (seL4's `seL4_IPCBuffer`; matches
`rust/sele4n-abi/src/ipc_buffer.rs`):**
- `tcb.ipcBuffer` is the VAddr of the buffer's first word, its `tag`.
- Message register `i` is `msg[i]`, word `1 + i`; overflow slot `j`
  (0-indexed, MR[j+4] for the ARM64 4-inline-regs layout) occupies bytes
  `[(5+j)*8, (5+j)*8+8)` from that base (`ipcBufferOverflowBaseWord`).
- The buffer is found as seL4's `lookupIPCBuffer` finds it, through the frame
  capability in the thread's buffer slot (WS-SX SX6.6): the frame's base plus
  the buffer's offset in its page.  A buffer the validator admits is aligned
  to `ipcBufferAlignment` (1024 B, the buffer's size), so every word lies in
  that one frame; no word is translated through the thread's address space.

**Dependencies:** `Model.State` (TCB + FrameObject) and `Architecture.PageTable`
(for the little-endian `readUInt64` byte assembly).
-/

namespace SeLe4n.Kernel.Architecture.IpcBufferRead

open SeLe4n
open SeLe4n.Model

-- ============================================================================
-- AK4-A.1: Error type
-- ============================================================================

/-- Detailed classification of `ipcBufferReadMr` failure modes. All variants
    collapse into `KernelError.invalidMessageInfo` at the decode boundary
    (matching seL4 behaviour: caller sees a single error kind). The classification
    is retained for proof diagnostics and internal bookkeeping only. -/
inductive IpcBufferReadError where
  /-- The caller TCB was not found in the object store. -/
  | threadNotFound
  /-- The thread's buffer slot holds no frame capability the read may use
      (`lookupIPCBuffer`). -/
  | noIpcBuffer
  /-- The overflow index lies outside `[0, maxOverflowSlots)`. -/
  | overflowIndexOutOfRange

/-- Maximum supported overflow slot count.
    `maxMessageRegisters` (120) total − 4 inline = 116 overflow slots
    (matches `rust/sele4n-abi/src/ipc_buffer.rs:OVERFLOW_SLOTS`). -/
def maxOverflowSlots : Nat := maxMessageRegisters - 4

/-! The IPC buffer is seL4's `seL4_IPCBuffer` (the Rust mirror is
`sele4n_abi::ipc_buffer::IpcBuffer`), 128 words: the `tag` word, the 120
`msg` words, one `userData` word, the three `caps_or_badges` words, then the
receive path.  Message register `i` is `msg[i]`, word `1 + i`; the first four
travel in registers, so the words the kernel reads and writes start at
`msg[4]`, word `ipcBufferOverflowBaseWord`.  The indices below count from
there: overflow slot `j` is message register `4 + j`. -/

/-- The buffer word overflow slot 0 (message register 4) is: past the `tag`
word and the four `msg` words whose registers travel in x2–x5. -/
def ipcBufferOverflowBaseWord : Nat := 1 + 4

/-- Word `i` of `caps_or_badges`: on a send, the address of the sender's
`i`-th extra capability (seL4's `getExtraCPtr`, read by `lookupExtraCaps`);
on a delivery, where the kernel writes the badge of the `i`-th extra
capability it unwrapped (seL4's `setExtraBadge`). -/
def ipcBufferCapsOrBadgesWord (i : Nat) : Nat := maxOverflowSlots + 1 + i

/-- The `receiveCNode` word: the CNode capability, in the receiver's CSpace,
its receive slot is addressed in. -/
def ipcBufferReceiveCNodeWord : Nat := maxOverflowSlots + 1 + maxExtraCaps

/-- The `receiveIndex` word: the receive slot's address within that CNode. -/
def ipcBufferReceiveIndexWord : Nat := ipcBufferReceiveCNodeWord + 1

/-- The `receiveDepth` word: how many bits of the index resolve the slot. -/
def ipcBufferReceiveDepthWord : Nat := ipcBufferReceiveCNodeWord + 2

/-- The buffer's words from the overflow on: the message's overflow,
`userData`, the badges and the receive path. -/
def ipcBufferWords : Nat := ipcBufferReceiveDepthWord + 1

theorem ipcBufferWords_eq : ipcBufferWords = 123 := by decide

/-- The whole buffer, from its `tag` word to `receiveDepth`, is seL4's
128-word `seL4_IPCBuffer`: exactly the 1024-byte aligned buffer, so in one
frame. -/
theorem ipcBufferWords_within_alignment :
    (ipcBufferOverflowBaseWord + ipcBufferWords) * 8 = ipcBufferAlignment := by decide

-- ============================================================================
-- WS-SX SX6.6: seL4's `lookupIPCBuffer`
-- ============================================================================

/-- **Where a buffer slot's capability puts the buffer** — seL4's
`lookupIPCBuffer` (`tcb.c`) on the content `cell` of a thread's buffer slot
(`TCB.ipcBufferSlot`, seL4's `tcbBuffer`) and its buffer address `buf`
(`tcbIPCBuffer`): the physical address of the buffer's `tag` word, the base of
the frame the capability names plus the buffer's offset in its page.  `none`
when the slot holds no frame capability, when the frame is device memory, or
when the capability lacks the right the access needs: a receiver, which the
kernel writes, needs `.write`; a sender, which the kernel reads, needs
`.read` (seL4's `VMReadWrite`, or `VMReadOnly` for a sender).

The buffer lies in the one frame: the lookup answers only for a buffer
address aligned to the buffer's size (`ipcBufferWords_within_alignment`), so
every word of it is at a fixed offset from this address inside the frame
(`bufferFrameBase_wordWithinFrame`), and no word is looked up through the thread's
address space.  Every buffer address a thread can hold is aligned — the
validator refuses any other and boot and retype write `0` — so the alignment
check answers `none` only in states no entry reaches, and the lookup agrees
with seL4's on every reachable one. -/
@[inline] def bufferFrameBase? (st : SystemState) (isReceiver : Bool)
    (cell : Option Capability) (buf : VAddr) : Option PAddr :=
  match cell with
  | some cap =>
    match cap.target with
    | .object id =>
      match st.getFrame? id with
      | some f =>
        if !f.isDevice && cap.rights.mem (if isReceiver then .write else .read) &&
            buf.word % 1024 == 0 then
          some (PAddr.ofWord (f.base.word + buf.word % 4096))
        else none
      | none => none
    | _ => none
  | none => none

/-- **seL4's `lookupIPCBuffer`**: where thread `tcb`'s IPC buffer is, read
through the frame capability in its buffer slot (`bufferFrameBase?`). -/
@[inline] def lookupIPCBuffer (isReceiver : Bool) (st : SystemState)
    (tcb : SeLe4n.Model.TCB) : Option PAddr :=
  bufferFrameBase? st isReceiver tcb.ipcBufferCap tcb.ipcBuffer

/-- `bufferFrameBase?` handing its answer to a continuation, so a compiled
caller builds no `Option` (`bufferFrameBaseK_eq`). -/
@[inline] def bufferFrameBaseK {α : Type} (st : SystemState) (isReceiver : Bool)
    (cell : Option Capability) (buf : VAddr) (kNone : Unit → α) (k : PAddr → α) : α :=
  match cell with
  | some cap =>
    match cap.target with
    | .object id =>
      match st.getFrame? id with
      | some f =>
        if !f.isDevice && cap.rights.mem (if isReceiver then .write else .read) &&
            buf.word % 1024 == 0 then
          k (PAddr.ofWord (f.base.word + buf.word % 4096))
        else kNone ()
      | none => kNone ()
    | _ => kNone ()
  | none => kNone ()

theorem bufferFrameBaseK_eq {α : Type} (st : SystemState) (isReceiver : Bool)
    (cell : Option Capability) (buf : VAddr) (kNone : Unit → α) (k : PAddr → α) :
    bufferFrameBaseK st isReceiver cell buf kNone k =
      match bufferFrameBase? st isReceiver cell buf with
      | none => kNone ()
      | some b => k b := by
  unfold bufferFrameBaseK bufferFrameBase?
  rcases cell with _ | cap
  · rfl
  dsimp only
  cases cap.target <;> try rfl
  rename_i id
  dsimp only
  rcases st.getFrame? id with _ | f
  · rfl
  dsimp only
  split <;> split <;> rfl

/-- The lookup reads nothing of a state but its frames. -/
theorem bufferFrameBase?_congr {st st' : SystemState}
    (hF : ∀ id, st'.getFrame? id = st.getFrame? id) (isReceiver : Bool)
    (cell : Option Capability) (buf : VAddr) :
    bufferFrameBase? st' isReceiver cell buf = bufferFrameBase? st isReceiver cell buf := by
  unfold bufferFrameBase?
  simp only [hF]

/-- The physical address of overflow slot `idx` (buffer word
`ipcBufferOverflowBaseWord + idx`) of the buffer whose `tag` word is at
`base`. -/
@[inline] def ipcBufferWordAt (base : PAddr) (idx : Nat) : PAddr :=
  PAddr.ofWord (base.word + (ipcBufferOverflowBaseWord.toUInt64 + idx.toUInt64) * 8)

/-- The overflow slot's address is the buffer's base plus its byte offset,
modulo the word (`ipcBufferWordAt`, added on the word). -/
theorem ipcBufferWordAt_eq_ofNat (base : PAddr) (idx : Nat) :
    ipcBufferWordAt base idx = PAddr.ofNat (base.toNat + (ipcBufferOverflowBaseWord + idx) * 8) := by
  apply PAddr.ext
  simp only [ipcBufferWordAt, ipcBufferOverflowBaseWord, PAddr.ofNat, PAddr.ofWord, PAddr.toNat,
    PAddr.val, UInt64.toNat_ofNat', UInt64.toNat_add, UInt64.toNat_mul, Nat.toUInt64_eq]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [h8]
  omega

/-- **WS-ZA ZA5.2: the address of an entry's `i`-th word pair**
(`MachineState.entryWordBytes`). -/
@[inline] def pairAddr (b : ByteArray) (i : Nat) : Nat := (le64At b (16 * i)).toNat

/-- WS-ZA ZA5.2: the word of an entry's `i`-th word pair. -/
@[inline] def pairWord (b : ByteArray) (i : Nat) : UInt64 := le64At b (16 * i + 8)

/-- The word at `pa` among the pairs `i, i + 1, …` (`k` of them), the first
match winning.  A word no pair names reads as `0`: the kernel reads no memory
of its own (`MachineState.memory` is proof-only), and every word a decode reads
is one the entry captured (`userWordAt_captured`), so this arm is never the
answer on a word the kernel computed the address of. -/
noncomputable def syncedWordFrom (b : ByteArray) (pa : PAddr) : Nat → Nat → UInt64
  | _, 0 => 0
  | i, k + 1 =>
    if pairAddr b i = pa.toNat then pairWord b i else syncedWordFrom b pa (i + 1) k

/-- Whether pair `i`'s address word is `pa`, tested on the word: an address
`pa` beyond the word's range is no pair's, and one within it is compared as a
word, so the pair's full-width word is never made a `Nat` (a heap number at or
above `2 ^ 63`; WS-SX SX1.3). -/
@[inline] def pairAddrIs (b : ByteArray) (i : Nat) (pa : PAddr) : Bool :=
  le64At b (16 * i) == pa.word

theorem pairAddrIs_iff (b : ByteArray) (i : Nat) (pa : PAddr) :
    pairAddrIs b i pa = true ↔ pairAddr b i = pa.toNat := by
  unfold pairAddrIs pairAddr
  rw [beq_iff_eq, ← UInt64.toNat_inj]
  rfl

/-- **WS-ZA ZA5.2: a word of a thread's IPC buffer at physical address `pa`, as
the syscall decode reads it** — the word this entry read from RAM there (the
first of the entry's `n` pairs naming `pa`).  A recursion over the pairs'
bytes, so no `Option`, list or closure is built. -/
noncomputable def syncedWordAt (b : ByteArray) (n : Nat) (pa : PAddr) : UInt64 :=
  syncedWordFrom b pa 0 n

/-- `syncedWordAt` over a machine state: the word its entry captured at `pa`,
among the `entryWordCount` pairs it holds. -/
noncomputable def userWordAt (ms : MachineState) (pa : PAddr) : UInt64 :=
  syncedWordAt ms.entryWordBytes ms.entryWordCount.toNat pa

/-! #### The read as compiled: 32-bit offsets, word counters -/

/-- Byte `o + c` of `b`, the offset a word narrowed to 32 bits before it
becomes a `Nat`, so the index is a small number on every path. -/
@[inline] def byteAtW (b : ByteArray) (o c : UInt64) : UInt8 := b.get! (o + c).toUInt32.toNat

theorem byteIdx_eq {o c : UInt64} (h : o.toNat + c.toNat < 2 ^ 32) :
    (o + c).toUInt32.toNat = o.toNat + c.toNat := by
  rw [UInt64.toNat_toUInt32, UInt64.toNat_add, Nat.mod_eq_of_lt (show o.toNat + c.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt h]

/-- `le64At` at the word offset `o`, each byte read through `byteAtW`
(`le64AtW_eq`). -/
@[inline] def le64AtW (b : ByteArray) (o : UInt64) : UInt64 :=
  (byteAtW b o 0).toUInt64 ||| ((byteAtW b o 1).toUInt64 <<< 8) |||
    ((byteAtW b o 2).toUInt64 <<< 16) ||| ((byteAtW b o 3).toUInt64 <<< 24) |||
    ((byteAtW b o 4).toUInt64 <<< 32) ||| ((byteAtW b o 5).toUInt64 <<< 40) |||
    ((byteAtW b o 6).toUInt64 <<< 48) ||| ((byteAtW b o 7).toUInt64 <<< 56)

theorem le64AtW_eq (b : ByteArray) {o : UInt64} (h : o.toNat + 8 ≤ 2 ^ 32) :
    le64AtW b o = le64At b o.toNat := by
  unfold le64AtW byteAtW le64At
  rw [byteIdx_eq (c := 0) (by simp; omega), byteIdx_eq (c := 1) (by simp; omega),
    byteIdx_eq (c := 2) (by simp; omega), byteIdx_eq (c := 3) (by simp; omega),
    byteIdx_eq (c := 4) (by simp; omega), byteIdx_eq (c := 5) (by simp; omega),
    byteIdx_eq (c := 6) (by simp; omega), byteIdx_eq (c := 7) (by simp; omega)]
  simp

/-- The pairs from byte offset `o` (`k` of them), read with word counters: the
first naming the address word `paw` answers its word. -/
def syncedWordLoop (b : ByteArray) (paw o k : UInt64) : UInt64 :=
  if h : k = 0 then 0
  else if le64AtW b o == paw then le64AtW b (o + 8)
  else syncedWordLoop b paw (o + 16) (k - 1)
  termination_by k.toNat
  decreasing_by
    rw [SeLe4n.Model.SlotOccupancy.toNat_sub_one h]
    have : k.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (by simpa using e))
    omega

theorem syncedWordLoop_eq (b : ByteArray) (pa : PAddr) :
    ∀ (n : Nat) (k o : UInt64) (i : Nat), k.toNat = n → o.toNat = 16 * i →
      16 * (i + n) ≤ 2 ^ 32 → syncedWordLoop b pa.word o k = syncedWordFrom b pa i n
  | 0, k, o, i, hk, _, _ => by
    have : k = 0 := UInt64.toNat_inj.mp (by simpa using hk)
    subst this; rw [syncedWordLoop]; rfl
  | n + 1, k, o, i, hk, ho, hb => by
    have hk0 : k ≠ 0 := fun e => by subst e; simp at hk
    rw [syncedWordLoop, dite_eq_right hk0]
    unfold syncedWordFrom
    have h1 : o.toNat + 8 ≤ 2 ^ 32 := by rw [ho]; omega
    have h8 : (o + 8).toNat = 16 * i + 8 := by
      rw [UInt64.toNat_add, ho]; simp only [UInt64.reduceToNat]; omega
    have hNext : (o + 16).toNat = 16 * (i + 1) := by
      rw [UInt64.toNat_add, ho]; simp only [UInt64.reduceToNat]; omega
    have hA : le64AtW b o = le64At b (16 * i) := by rw [le64AtW_eq b h1, ho]
    have hW : le64AtW b (o + 8) = pairWord b i := by
      unfold pairWord
      rw [le64AtW_eq b (by rw [h8]; omega), h8]
    by_cases hp : pairAddr b i = pa.toNat
    · have hq : (le64AtW b o == pa.word) = true := by
        rw [hA]; exact (pairAddrIs_iff b i pa).mpr hp
      rw [ite_eq_left hq, ite_eq_left hp, hW]
    · have hq : ¬ (le64AtW b o == pa.word) = true := by
        rw [hA]; exact fun e => hp ((pairAddrIs_iff b i pa).mp e)
      rw [ite_eq_right hq, ite_eq_right hp]
      exact syncedWordLoop_eq b pa n (k - 1) (o + 16) (i + 1)
        (by rw [SeLe4n.Model.SlotOccupancy.toNat_sub_one hk0]; omega) hNext (by omega)

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- `userWordAt` as compiled: every offset a word below `2 ^ 32` (a count is a
16-bit word, so the pairs end below `2 ^ 20` bytes), every counter a word, so
the read builds no number (`userWordAt_eq_impl`).  Out of line, so its caller
has one word to box, not one per branch. -/
@[noinline] def userWordAtImpl (ms : MachineState) (pa : PAddr) : UInt64 :=
  syncedWordLoop ms.entryWordBytes pa.word 0 ms.entryWordCount.toUInt64

@[csimp] theorem userWordAt_eq_impl : @userWordAt = @userWordAtImpl := by
  funext ms pa
  unfold userWordAt userWordAtImpl syncedWordAt
  have hN : ms.entryWordCount.toUInt64.toNat = ms.entryWordCount.toNat := by simp
  have hB : ms.entryWordCount.toNat < 2 ^ 16 := ms.entryWordCount.toNat_lt
  rw [syncedWordLoop_eq ms.entryWordBytes pa _ _ 0 0 hN rfl (by omega)]

/-- Read a single overflow message register from a thread's IPC buffer.

    **Layout convention:** overflow slot `i` (0-indexed) is seL4's
    `msg[4 + i]`, at byte offset `(ipcBufferOverflowBaseWord + i) * 8` from
    the buffer's `tag` word (`ipcBufferWordAt`).

    **WS-SX SX6.6: the buffer is found as seL4 finds it**, through the frame
    capability in the thread's buffer slot (`lookupIPCBuffer`, a sender's
    read): no word is translated through the thread's address space, so a
    read consults no page table and no TLB, and every slot lies in the one
    frame the capability names.

    **Failure modes (each clamps the message to its inline words at the
    decode boundary, `clampToInline`, as seL4 clamps a message with no IPC
    buffer):**
    - Missing TCB → `threadNotFound`.
    - No readable buffer frame (`lookupIPCBuffer`) → `noIpcBuffer`.
    - `idx ≥ maxOverflowSlots` → `overflowIndexOutOfRange`.

    **Read-only:** structural — return type contains no `SystemState`, so
    Lean's type system forbids state modification. See
    `ipcBufferReadMr_reads_only_caller_tcb` for the NI witness. -/
noncomputable def ipcBufferReadMr (st : SystemState) (tid : ThreadId) (idx : Nat)
    : Except IpcBufferReadError UInt64 :=
  if idx ≥ maxOverflowSlots then
    .error .overflowIndexOutOfRange
  else
    match st.getTcb? tid with
    | some tcb =>
      match lookupIPCBuffer false st tcb with
      | some base => .ok (userWordAt st.machine (ipcBufferWordAt base idx))
      | none => .error .noIpcBuffer
    | none => .error .threadNotFound

/-- WS-ZA ZA5.2: `ipcBufferReadMr` handing its word to a continuation
(`ipcBufferReadMrK_eq`).  Inlined into a caller, the word reaches the caller's
arm as a machine word: no `Except` cell boxes it. -/
@[inline] def ipcBufferReadMrK {α : Type} (st : SystemState) (tid : ThreadId) (idx : Nat)
    (err : IpcBufferReadError → α) (ok : UInt64 → α) : α :=
  if idx ≥ maxOverflowSlots then err .overflowIndexOutOfRange
  else
    match st.getTcb? tid with
    | some tcb =>
      bufferFrameBaseK st false tcb.ipcBufferCap tcb.ipcBuffer (fun _ => err .noIpcBuffer)
        (fun base => ok (userWordAt st.machine (ipcBufferWordAt base idx)))
    | none => err .threadNotFound

theorem ipcBufferReadMrK_eq {α : Type} (st : SystemState) (tid : ThreadId) (idx : Nat)
    (err : IpcBufferReadError → α) (ok : UInt64 → α) :
    ipcBufferReadMrK st tid idx err ok =
      match ipcBufferReadMr st tid idx with
      | .ok w => ok w
      | .error e => err e := by
  unfold ipcBufferReadMrK ipcBufferReadMr
  by_cases hIdx : idx ≥ maxOverflowSlots
  · simp only [hIdx, ↓reduceIte]
  · simp only [hIdx, ↓reduceIte]
    cases st.getTcb? tid with
    | none => rfl
    | some tcb =>
      dsimp only
      rw [bufferFrameBaseK_eq]
      unfold lookupIPCBuffer
      cases bufferFrameBase? st false tcb.ipcBufferCap tcb.ipcBuffer <;> rfl

/-- **Every overflow slot reads where slot 0 reads**: the buffer is looked up
once, through its frame capability, and only the offset into it differs
(WS-SX SX6.6). -/
theorem ipcBufferOverflowReadable {st : SystemState} {tid : ThreadId} {n : Nat}
    (hn : n ≤ maxOverflowSlots) (h0 : ∃ w, ipcBufferReadMr st tid 0 = .ok w) :
    ∀ j, j < n → ∃ w, ipcBufferReadMr st tid j = .ok w := by
  intro j hj'
  have hj : j < maxOverflowSlots := Nat.lt_of_lt_of_le hj' hn
  obtain ⟨w0, h0⟩ := h0
  have hilt : ¬ (j ≥ maxOverflowSlots) := by omega
  have h0lt : ¬ (0 ≥ maxOverflowSlots) := by decide
  unfold ipcBufferReadMr at h0 ⊢
  simp only [h0lt, hilt, ↓reduceIte] at h0 ⊢
  cases hT : st.getTcb? tid with
  | none => simp only [hT] at h0; cases h0
  | some tcb =>
    simp only [hT] at h0 ⊢
    cases hB : lookupIPCBuffer false st tcb with
    | none => simp only [hB] at h0; cases h0
    | some b => exact ⟨_, rfl⟩

/-- **WS-SM SM7.F.5**: the positive characterisation — what a *successful*
    read resolves to: the word at the slot's offset from the buffer base
    `lookupIPCBuffer` answers. -/
theorem ipcBufferReadMr_ok_of_lookup
    (st : SystemState) (tid : ThreadId) (tcb : SeLe4n.Model.TCB) (idx : Nat) (base : PAddr)
    (hBound : idx < maxOverflowSlots)
    (hTcb : st.getTcb? tid = some tcb)
    (hBase : lookupIPCBuffer false st tcb = some base) :
    ipcBufferReadMr st tid idx = .ok (userWordAt st.machine (ipcBufferWordAt base idx)) := by
  unfold ipcBufferReadMr
  split
  · next hGe => exact absurd hGe (by omega)
  · simp only [hTcb, hBase]

/-- AK4-A.1: Out-of-range index — reads above `maxOverflowSlots` fail. -/
theorem ipcBufferReadMr_out_of_range
    (st : SystemState) (tid : ThreadId) (idx : Nat)
    (hGe : idx ≥ maxOverflowSlots) :
    ipcBufferReadMr st tid idx = .error .overflowIndexOutOfRange := by
  unfold ipcBufferReadMr
  split
  · rfl
  · omega

/-- AK4-A.1: Bounds — a successful read implies `idx < maxOverflowSlots`. -/
theorem ipcBufferReadMr_ok_bound
    (st : SystemState) (tid : ThreadId) (idx : Nat) (val : UInt64)
    (hOk : ipcBufferReadMr st tid idx = .ok val) :
    idx < maxOverflowSlots := by
  unfold ipcBufferReadMr at hOk
  split at hOk
  · simp at hOk
  · omega

/-- AK4-A.1: A successful read implies the caller TCB exists in the object
    store (substantive precondition — not a tautology). -/
theorem ipcBufferReadMr_ok_implies_tcb
    (st : SystemState) (tid : ThreadId) (idx : Nat) (val : UInt64)
    (hOk : ipcBufferReadMr st tid idx = .ok val) :
    ∃ tcb, st.objects[tid.toObjId]? = some (.tcb tcb) := by
  -- AN10-B: post-migration `ipcBufferReadMr` reads via `getTcb?`; bridge
  -- via the iff lemma so the existing post-condition (raw lookup) holds.
  unfold ipcBufferReadMr at hOk
  split at hOk
  · simp at hOk
  · split at hOk
    · rename_i _ tcb hTcb
      exact ⟨tcb, (SystemState.getTcb?_eq_some_iff st tid tcb).mp hTcb⟩
    · simp at hOk

/-- AK4-A.5 (NI): The read scope is exclusively the caller's own state.
    Formally, replacing any other object (one that is neither the caller's
    TCB nor the frame its buffer slot names) does not change the read result.
    This is the substantive NI property of `ipcBufferReadMr` — the decode path
    has no cross-thread information channel. -/
theorem ipcBufferReadMr_reads_only_caller_tcb
    (st st' : SystemState) (tid : ThreadId) (idx : Nat)
    (hTcb  : st'.objects[tid.toObjId]? = st.objects[tid.toObjId]?)
    (hFrame : ∀ fr : SeLe4n.ObjId,
              (st.objects[tid.toObjId]?).bind
                 (fun o => match o with
                   | .tcb t => some (TCB.spaceCellObject t.ipcBufferCap) | _ => none)
                 = some fr →
              st'.objects[fr]? = st.objects[fr]?)
    (hBytes : st'.machine.entryWordBytes = st.machine.entryWordBytes)
    (hCount : st'.machine.entryWordCount = st.machine.entryWordCount) :
    ipcBufferReadMr st' tid idx = ipcBufferReadMr st tid idx := by
  unfold ipcBufferReadMr SystemState.getTcb?
  by_cases hBound : idx ≥ maxOverflowSlots
  · simp [hBound]
  · simp only [hBound, ↓reduceIte]
    rw [hTcb]
    cases hT : st.objects[tid.toObjId]? with
    | none => rfl
    | some obj =>
      cases obj with
      | tcb tcb =>
        have hB : lookupIPCBuffer false st' tcb = lookupIPCBuffer false st tcb := by
          unfold lookupIPCBuffer bufferFrameBase?
          rcases hc : tcb.ipcBufferCap with _ | cap
          · rfl
          dsimp only
          cases hTg : cap.target <;> try rfl
          rename_i id
          have hId : TCB.spaceCellObject tcb.ipcBufferCap = id := by
            simp only [TCB.spaceCellObject, hc, hTg]
          have hEq : st'.objects[id]? = st.objects[id]? := hFrame id (by simpa [hT] using hId)
          simp only [SystemState.getFrame?, hEq]
        dsimp only
        rw [hB]
        simp only [userWordAt, hBytes, hCount]
      | endpoint _ => rfl
      | notification _ => rfl
      | cnode _ => rfl
      | vspaceRoot _ => rfl
      | untyped _ => rfl
      | schedContext _ => rfl
      | reply _ | frame _ | pageTable _ | asidPool _ => rfl

-- ============================================================================
-- WS-BP BP7.8: the slot resolver both directions share, and the RAM sync
-- ============================================================================

/-- Whether a buffer word's address is eight-byte aligned, so the word lies in
one page. -/
@[reducible] noncomputable def bufferWordAligned (pa : PAddr) : Bool := pa.toNat % 8 == 0

/-- `bufferWordAligned` as compiled: a test of the address's low bits. -/
@[inline] def bufferWordAlignedW (pa : PAddr) : Bool := pa.word % 8 == 0

@[csimp] theorem bufferWordAligned_eq_w : @bufferWordAligned = @bufferWordAlignedW := by
  funext pa
  unfold bufferWordAligned bufferWordAlignedW
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_mod]
  rfl

/-- **WS-BP BP7.8: where word `idx` of the buffer at `base` lives** — `none`
unless the word is one of the buffer's (`ipcBufferWords`) and eight-byte
aligned, so it lies in one page.  Nothing else is asked of it (WS-SX SX6.6):
seL4's `lookupIPCBuffer` answers the frame its capability names, and the word
is at a fixed offset in that frame, whatever the platform's memory map says;
a frame the lookup answers is never device memory (`bufferFrameBase?`).  The
HAL's `user_translation::user_word_admissible` stays the backstop for a word
outside RAM. -/
@[inline] def ipcBufferWordIn? (base : PAddr) (idx : Nat) : Option PAddr :=
  if idx < ipcBufferWords then
    let pa := ipcBufferWordAt base idx
    if bufferWordAligned pa then some pa else none
  else none

/-- **Word `idx` of a buffer `lookupIPCBuffer` answered**: the one resolver
both directions share.  The entry reads a sender's words from RAM at the
addresses it answers on the sender's buffer (`callerOverflowAddrs`, a lookup
with `isReceiver = false`), and a delivery writes a receiver's at the
addresses it answers on the receiver's (`isReceiver = true`), so the kernel
names no address in either direction that this function did not. -/
@[inline] def ipcBufferWordPAddrIn? (base? : Option PAddr) (idx : Nat) :
    Option PAddr :=
  match base? with
  | some base => ipcBufferWordIn? base idx
  | none => none

/-- Word `i` of a buffer's `caps_or_badges`, on machine words
(`capsWordIn?_eq`): `ipcBufferWordIn?` of `ipcBufferCapsOrBadgesWord i`, its
bound and its address word arithmetic, so no number is added. -/
@[inline] def capsWordIn? (base : PAddr) (i : Nat) : Option PAddr :=
  if i < 6 then
    let pa := PAddr.ofWord (base.word + (122 + i.toUInt64) * 8)
    if bufferWordAligned pa then some pa else none
  else none

/-- The three `caps_or_badges` words are the buffer's last words but two, and
the first is word `122` (`capsWordIn?`'s constants). -/
theorem capsOrBadgesWord_bounds (i : Nat) :
    (ipcBufferCapsOrBadgesWord i < ipcBufferWords ↔ i < 6) ∧
      ipcBufferOverflowBaseWord + ipcBufferCapsOrBadgesWord i = 122 + i := by
  unfold ipcBufferCapsOrBadgesWord ipcBufferWords maxOverflowSlots ipcBufferOverflowBaseWord
  constructor
  · show 117 + i < 123 ↔ i < 6; omega
  · show 5 + (117 + i) = 122 + i; omega

/-- A `caps_or_badges` word's address, on words. -/
theorem ipcBufferWordAt_capsOrBadges (base : PAddr) (i : Nat) :
    ipcBufferWordAt base (ipcBufferCapsOrBadgesWord i) =
      PAddr.ofWord (base.word + (122 + i.toUInt64) * 8) := by
  obtain ⟨_, hA⟩ := capsOrBadgesWord_bounds i
  unfold ipcBufferWordAt
  congr 2
  apply UInt64.toNat_inj.mp
  have h5 : ipcBufferOverflowBaseWord = 5 := rfl
  rw [h5] at hA
  simp only [UInt64.toNat_mul, UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat', h5]
  rw [show (122 : UInt64).toNat = 122 from rfl, show (8 : UInt64).toNat = 8 from rfl]
  omega

theorem capsWordIn?_eq (base : PAddr) (i : Nat) :
    ipcBufferWordIn? base (ipcBufferCapsOrBadgesWord i) = capsWordIn? base i := by
  unfold ipcBufferWordIn? capsWordIn?
  obtain ⟨hB, hA⟩ := capsOrBadgesWord_bounds i
  by_cases h : i < 6
  · simp only [hB.mpr h, h, ite_true]
    simp only [ipcBufferWordAt_capsOrBadges]
  · simp only [show ¬ ipcBufferCapsOrBadgesWord i < ipcBufferWords from fun h' => h (hB.mp h'),
      h, ite_false]

/-- `ipcBufferWordPAddrIn?` of a `caps_or_badges` word, on machine words. -/
@[inline] def capsWordPAddrIn? (base? : Option PAddr) (i : Nat) : Option PAddr :=
  match base? with
  | some base => capsWordIn? base i
  | none => none

theorem capsWordPAddrIn?_eq (base? : Option PAddr) (i : Nat) :
    ipcBufferWordPAddrIn? base? (ipcBufferCapsOrBadgesWord i) = capsWordPAddrIn? base? i := by
  unfold ipcBufferWordPAddrIn? capsWordPAddrIn?
  cases base? with
  | none => rfl
  | some base => exact capsWordIn?_eq base i

/-- **Every byte a buffer word names lies inside the buffer's frame.**  The
word the kernel stores at (or reads from) answered for slot `idx` of a buffer
the lookup found is a word of one non-device frame the buffer's capability
names, all eight of its bytes no further than a page from the frame's base:
the lookup answers only for an address aligned to the buffer's 1024 bytes, so
the buffer starts at one of the page's four 1024-byte offsets and its 128
words end inside the page. -/
theorem bufferFrameBase_wordWithinFrame {st : SystemState} {isReceiver : Bool}
    {cell : Option Capability} {buf : VAddr} {idx : Nat} {pa : PAddr}
    (h : ipcBufferWordPAddrIn? (bufferFrameBase? st isReceiver cell buf) idx = some pa) :
    ∃ (cap : Capability) (id : SeLe4n.ObjId) (f : FrameObject),
      cell = some cap ∧ cap.target = .object id ∧ st.getFrame? id = some f ∧
      f.isDevice = false ∧ (pa.word - f.base.word).toNat + 8 ≤ 4096 := by
  unfold ipcBufferWordPAddrIn? bufferFrameBase? at h
  rcases cell with _ | cap
  · cases h
  dsimp only at h
  cases hT : cap.target with
  | object id =>
    rw [hT] at h
    dsimp only at h
    cases hF : st.getFrame? id with
    | none => rw [hF] at h; cases h
    | some f =>
      rw [hF] at h
      dsimp only at h
      by_cases hC : (!f.isDevice && cap.rights.mem (if isReceiver then .write else .read) &&
          buf.word % 1024 == 0) = true
      · rw [ite_eq_left hC] at h
        dsimp only at h
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hC
        obtain ⟨⟨hD, -⟩, hA⟩ := hC
        unfold ipcBufferWordIn? at h
        by_cases hI : idx < ipcBufferWords
        · rw [ite_eq_left hI] at h
          dsimp only at h
          by_cases hW : bufferWordAligned (ipcBufferWordAt (PAddr.ofWord (f.base.word + buf.word % 4096)) idx) = true
          · rw [ite_eq_left hW] at h
            cases h
            refine ⟨cap, id, f, rfl, hT, hF, hD, ?_⟩
            rw [ipcBufferWords_eq] at hI
            have hA' : buf.word.toNat % 1024 = 0 := by
              have := congrArg UInt64.toNat hA
              rwa [UInt64.toNat_mod] at this
            have hb := f.base.word.toNat_lt_size
            have h5 : (UInt64.ofNat (1 + 4)).toNat = 5 := rfl
            have hx : (UInt64.ofNat idx).toNat = idx := by
              rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
            have h8 : (8 : UInt64).toNat = 8 := rfl
            have h4 : (4096 : UInt64).toNat = 4096 := rfl
            simp only [ipcBufferWordAt, ipcBufferOverflowBaseWord, UInt64.toNat_sub,
              UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, Nat.toUInt64,
              PAddr.ofWord, UInt64.size, h5, hx, h8, h4] at hb ⊢
            omega
          · rw [ite_eq_right hW] at h; cases h
        · rw [ite_eq_right hI] at h; cases h
      · rw [ite_eq_right hC] at h; cases h
  | _ => rw [hT] at h; cases h

/-- **Where overflow slot `idx` lives**: word `idx` of the thread's buffer,
for a slot of the message's overflow; the words past the message are not
message registers. -/
@[inline] def ipcBufferSlotPAddr? (st : SystemState) (tcb : SeLe4n.Model.TCB) (idx : Nat)
    (isReceiver : Bool) : Option PAddr :=
  if idx < maxOverflowSlots then
    ipcBufferWordPAddrIn? (lookupIPCBuffer isReceiver st tcb) idx
  else none

/-- **WS-BP BP7.8**: where the sender's resolver answers, the read reads
exactly that word — so the entry's RAM sync and the decode's read name one
address. -/
theorem ipcBufferReadMr_of_slotPAddr? (st : SystemState) (tid : ThreadId)
    (tcb : SeLe4n.Model.TCB) (idx : Nat) (pa : PAddr)
    (hTcb : st.getTcb? tid = some tcb)
    (hPa : ipcBufferSlotPAddr? st tcb idx false = some pa) :
    ipcBufferReadMr st tid idx = .ok (userWordAt st.machine pa) := by
  unfold ipcBufferSlotPAddr? at hPa
  split at hPa
  · rename_i hBound
    unfold ipcBufferWordPAddrIn? at hPa
    split at hPa
    · rename_i base hBase
      unfold ipcBufferWordIn? at hPa
      split at hPa
      · dsimp only at hPa
        split at hPa
        · cases hPa
          exact ipcBufferReadMr_ok_of_lookup st tid tcb idx base hBound hTcb hBase
        · cases hPa
      · cases hPa
    · cases hPa
  · cases hPa

/-- An answered word is eight-byte aligned. -/
theorem ipcBufferWordPAddrIn?_aligned (base? : Option PAddr)
    (idx : Nat) (pa : PAddr)
    (hPa : ipcBufferWordPAddrIn? base? idx = some pa) : pa.toNat % 8 = 0 := by
  unfold ipcBufferWordPAddrIn? ipcBufferWordIn? at hPa
  split at hPa
  · split at hPa
    · dsimp only at hPa
      split at hPa
      · rename_i hOk
        cases hPa
        simp only [beq_iff_eq] at hOk
        exact hOk
      · cases hPa
    · cases hPa
  · cases hPa

/-- An answered slot is eight-byte aligned. -/
theorem ipcBufferSlotPAddr?_aligned (st : SystemState) (tcb : SeLe4n.Model.TCB)
    (idx : Nat) (isReceiver : Bool) (pa : PAddr)
    (hPa : ipcBufferSlotPAddr? st tcb idx isReceiver = some pa) : pa.toNat % 8 = 0 := by
  unfold ipcBufferSlotPAddr? at hPa
  split at hPa
  · exact ipcBufferWordPAddrIn?_aligned _ idx pa hPa
  · cases hPa

/-- **How many overflow slots a `MessageInfo` word asks the decode to read**:
the message registers past the four inline ones, capped at the buffer's slots;
none for a word that does not decode. -/
noncomputable def overflowStop (msgInfo : UInt64) : Nat :=
  match SeLe4n.Model.MessageInfo.decode msgInfo.toNat with
  | some mi => min (mi.length - 4) maxOverflowSlots
  | none => 0

/-- `overflowStop` read off the word itself: the length clamped to 120 as
`messageInfoFromWord` clamps it. -/
theorem overflowStop_eq_clamp (w : UInt64) :
    overflowStop w =
      min ((if (w &&& 0x7F) ≤ 120 then w &&& 0x7F else 120).toNat - 4) maxOverflowSlots := by
  unfold overflowStop SeLe4n.Model.MessageInfo.decode
  have h1 : (w &&& 0x7F).toNat = w.toNat &&& 0x7F := by simp [UInt64.toNat_and]
  have hLen : (if (w &&& 0x7F) ≤ 120 then w &&& 0x7F else 120).toNat =
      min (w.toNat &&& 0x7F) maxMessageRegisters := by
    unfold maxMessageRegisters
    by_cases hc : (w &&& 0x7F) ≤ 120
    · have := UInt64.le_iff_toNat_le.mp hc
      rw [ite_eq_left hc]; simp only [UInt64.toNat_ofNat] at this; omega
    · have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hc)
      rw [ite_eq_right hc]; simp only [UInt64.toNat_ofNat] at this; show 120 = _; omega
  have hLab : w.toNat >>> 12 ≤ SeLe4n.Model.MessageInfo.maxLabel := by
    rw [Nat.shiftRight_eq_div_pow]; unfold SeLe4n.Model.MessageInfo.maxLabel
    have := UInt64.toNat_lt_size w; simp [UInt64.size] at this; omega
  simp only [ite_eq_left hLab, hLen]

/-- `overflowStop` as a word: the clamped length less the four inline
registers, at most `maxOverflowSlots` (`overflowStopW_toNat`). -/
@[inline] def overflowStopW (w : UInt64) : UInt64 :=
  let l := if (w &&& 0x7F) ≤ 120 then w &&& 0x7F else 120
  let m := if l ≤ 4 then 0 else l - 4
  if m ≤ 116 then m else 116

theorem overflowStopW_toNat (w : UInt64) : (overflowStopW w).toNat = overflowStop w := by
  rw [overflowStop_eq_clamp]
  unfold overflowStopW maxOverflowSlots maxMessageRegisters
  dsimp only
  have hl : (if (w &&& 0x7F) ≤ 120 then w &&& 0x7F else 120).toNat ≤ 120 := by
    split
    · next h => exact UInt64.le_iff_toNat_le.mp h
    · decide
  generalize (if (w &&& 0x7F) ≤ 120 then w &&& 0x7F else 120) = l at hl ⊢
  by_cases h4 : l ≤ 4
  · have := UInt64.le_iff_toNat_le.mp h4
    rw [ite_eq_left h4, ite_eq_left (by decide)]; simp at this ⊢; omega
  · have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h4)
    rw [ite_eq_right h4]
    have hs : (l - 4).toNat = l.toNat - 4 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp at this ⊢; omega))]; rfl
    have hm : l - 4 ≤ 116 := UInt64.le_iff_toNat_le.mpr (by rw [hs]; simp; omega)
    rw [ite_eq_left hm, hs]; simp at this ⊢; omega

/-- The compiled `overflowStop`: the word `overflowStopW` reads, so a word
`≥ 2^63` builds no heap number. -/
@[inline] def overflowStopImpl (w : UInt64) : Nat := (overflowStopW w).toNat

@[csimp] theorem overflowStop_eq_impl : @overflowStop = @overflowStopImpl :=
  funext fun w => (overflowStopW_toNat w).symm

/-- **WS-BP BP7.8: the addresses of the overflow words a syscall will read** —
the caller's slots `0 .. overflow` that the shared resolver answers, where
`overflow` is how many message registers past the four inline ones the
`MessageInfo` word asks for.  A slot the resolver refuses is not read, and the
decode then fails it closed exactly as before (`.invalidMessageInfo`). -/
noncomputable def callerOverflowAddrs (st : SystemState) (tid : ThreadId) (msgInfo : UInt64) : List PAddr :=
  match st.getTcb? tid with
  | some tcb =>
      (List.range (overflowStop msgInfo)).filterMap (fun i => ipcBufferSlotPAddr? st tcb i false)
  | none => []

/-- **WS-BP BP7.8: the decode reads what RAM holds** at the words the entry
read — applied in the atomic step before the decode, so the decode reads the
sender's message registers rather than the model's stale copy of its frame.

WS-ZA ZA5.2: the words are the `n` pairs of `bytes` (the core's entry-word
buffer on hardware), and they **replace** the machine's
(`MachineState.entryWordBytes`), which the read consults ahead of `memory`
(`userWordAt`); an entry that read none holds none.  The entry wrote them into
`memory` until then, and `memory` is a function: each write wrapped it in
another closure that the committed state kept, so every syscall carrying
overflow registers grew the kernel heap for good.  Now `memory` is left as it
was (`syncUserWords_memory`) and the committed state holds no words
(`clearUserWords`). -/
def syncUserWords (st : SystemState) (bytes : ByteArray) (n : Nat) : SystemState :=
  if n = 0 then
    { st with machine := { st.machine with entryWordBytes := ByteArray.empty, entryWordCount := 0 } }
  else
    { st with machine := { st.machine with entryWordBytes := bytes, entryWordCount := n.toUInt16 } }

/-- **WS-ZA ZA5.2: the committed state holds no entry words** — what the syscall
entry applies to the step's result, so the core's buffer, which the next entry
on that core rewrites, is never read after the entry that filled it. -/
@[inline] def clearUserWords (st : SystemState) : SystemState :=
  syncUserWords st ByteArray.empty 0

/-- **The kernel heap's free bytes handed to the step** — the syscall entry's
other reading of the hardware, applied right after its words
(`syncUserWords`): the HAL's count of the heap's free bytes, read as a word
before the atomic step (`Platform.FFI.ffiKernelHeapFreeBytes`), written into
the machine's field (`MachineState.kernelHeapFreeBytes`), which a retype reads
to refuse a carve the heap could not hold (`CarveRequest.heapAdmitted`).  A
write of one scalar field, as `writeResidentCode` writes its slot, so it finds
the state exclusive and boxes nothing. -/
def _root_.SeLe4n.Model.SystemState.withKernelHeapFreeBytes (st : SystemState) (free : Nat) :
    SystemState :=
  { st with machine := { st.machine with kernelHeapFreeBytes := free } }

@[simp] theorem withKernelHeapFreeBytes_kernelHeapFreeBytes (st : SystemState) (free : Nat) :
    (st.withKernelHeapFreeBytes free).machine.kernelHeapFreeBytes = free := rfl

@[simp] theorem withKernelHeapFreeBytes_objects (st : SystemState) (free : Nat) :
    (st.withKernelHeapFreeBytes free).objects = st.objects := rfl

@[simp] theorem withKernelHeapFreeBytes_scheduler (st : SystemState) (free : Nat) :
    (st.withKernelHeapFreeBytes free).scheduler = st.scheduler := rfl

@[simp] theorem withKernelHeapFreeBytes_memory (st : SystemState) (free : Nat) :
    (st.withKernelHeapFreeBytes free).machine.memory = st.machine.memory := rfl

@[simp] theorem withKernelHeapFreeBytes_residentCode (st : SystemState) (free : Nat) :
    (st.withKernelHeapFreeBytes free).machine.residentCode = st.machine.residentCode := rfl

@[simp] theorem withKernelHeapFreeBytes_fpOwnerCode (st : SystemState) (free : Nat) :
    (st.withKernelHeapFreeBytes free).machine.fpOwnerCode = st.machine.fpOwnerCode := rfl

/-- The refresh and the words' sync write disjoint fields, so either order
commits the same state: an entry-state theorem stated over
`syncUserWords st bytes n` covers the entry's refreshed state at
`st.withKernelHeapFreeBytes free`. -/
theorem withKernelHeapFreeBytes_syncUserWords (st : SystemState) (bytes : ByteArray) (n : Nat)
    (free : Nat) :
    (syncUserWords st bytes n).withKernelHeapFreeBytes free =
      syncUserWords (st.withKernelHeapFreeBytes free) bytes n := by
  unfold syncUserWords SystemState.withKernelHeapFreeBytes
  split <;> rfl

theorem byteArray_eq_empty_of_size {b : ByteArray} (h : b.size = 0) : b = ByteArray.empty := by
  cases b with
  | mk data =>
    have : data = #[] := Array.eq_empty_of_size_eq_zero (by simpa [ByteArray.size] using h)
    subst this
    rfl

/-- The empty entry-word buffer, one constant the image initialises, so
clearing the words builds no buffer. -/
@[noinline] def noEntryWords : ByteArray := ByteArray.empty

/-- A state's entry words dropped, out of line: it receives the state's only
reference and rewrites its machine record in place (inline, the entry's join
point took the record's fields apart first and built a fresh one). -/
@[noinline] def dropEntryWords (st : SystemState) : SystemState :=
  { st with machine := { st.machine with entryWordBytes := noEntryWords, entryWordCount := 0 } }

/-- The compiled `syncUserWords`: an entry with no words over a state holding
none writes nothing, so the common syscall rebuilds no record. -/
@[inline] def syncUserWordsImpl (st : SystemState) (bytes : ByteArray) (n : Nat) :
    SystemState :=
  if n = 0 ∧ st.machine.entryWordCount = 0 ∧ st.machine.entryWordBytes.size = 0 then st
  else if n = 0 then dropEntryWords st
  else
    { st with machine := { st.machine with entryWordBytes := bytes, entryWordCount := n.toUInt16 } }

@[csimp] theorem syncUserWords_eq_impl : @syncUserWords = @syncUserWordsImpl := by
  funext st bytes n
  unfold syncUserWords syncUserWordsImpl
  by_cases hN : n = 0
  · subst hN
    by_cases hS : st.machine.entryWordCount = 0 ∧ st.machine.entryWordBytes.size = 0
    · simp only [hS, and_self, ite_true]
      obtain ⟨hC, hB⟩ := hS
      have hB' := byteArray_eq_empty_of_size hB
      cases st with
      | mk machine =>
        cases machine
        simp_all
    · simp only [hS, and_false, ite_false, ite_true]; rfl
  · simp only [hN, false_and, ite_false]

/-- `clearUserWords` handing over `noEntryWords`, through the compiled sync. -/
@[inline] def clearUserWordsImpl (st : SystemState) : SystemState :=
  syncUserWordsImpl st noEntryWords 0

@[csimp] theorem clearUserWords_eq_impl : @clearUserWords = @clearUserWordsImpl := by
  funext st
  unfold clearUserWords clearUserWordsImpl
  rw [syncUserWords_eq_impl]
  unfold syncUserWordsImpl
  simp only [true_and]
  split
  · rfl
  · rfl

@[simp] theorem syncUserWords_objects (st : SystemState) (bytes : ByteArray) (n : Nat) :
    (syncUserWords st bytes n).objects = st.objects := by
  unfold syncUserWords; split <;> rfl

@[simp] theorem syncUserWords_scheduler (st : SystemState) (bytes : ByteArray) (n : Nat) :
    (syncUserWords st bytes n).scheduler = st.scheduler := by
  unfold syncUserWords; split <;> rfl

/-- **WS-ZA ZA5.2: the sync leaves memory as it was** — the property whose
absence let a thread grow the kernel heap without bound. -/
@[simp] theorem syncUserWords_memory (st : SystemState) (bytes : ByteArray) (n : Nat) :
    (syncUserWords st bytes n).machine.memory = st.machine.memory := by
  unfold syncUserWords; split <;> rfl

/-- The sync touches nothing but the entry's words. -/
theorem syncUserWords_eq_words (st : SystemState) (bytes : ByteArray) (n : Nat) :
    ∃ b c, syncUserWords st bytes n =
      { st with machine := { st.machine with entryWordBytes := b, entryWordCount := c } } := by
  unfold syncUserWords; split
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- Syncing twice keeps only the second entry's words: nothing accumulates. -/
@[simp] theorem syncUserWords_syncUserWords (st : SystemState)
    (bytes bytes' : ByteArray) (n n' : Nat) :
    syncUserWords (syncUserWords st bytes n) bytes' n' = syncUserWords st bytes' n' := by
  unfold syncUserWords
  by_cases h : n = 0 <;> by_cases h' : n' = 0 <;> simp [h, h']

/-- A 16-bit count read as a number and stored back is itself. -/
theorem count16_toNat_toUInt16 (n : UInt16) : n.toNat.toUInt16 = n :=
  UInt16.toNat_inj.mp (by simp)

/-- **WS-BP BP7.8: the sync is what the decode reads.**  After syncing words
whose first pair is `w` at the address the resolver answers for slot `idx`,
the decode's read of that slot is `w`. -/
theorem ipcBufferReadMr_syncUserWord (st : SystemState) (tid : ThreadId)
    (tcb : SeLe4n.Model.TCB) (idx : Nat) (pa : PAddr) (w : UInt64)
    (bytes : ByteArray) (n : UInt16)
    (hTcb : st.getTcb? tid = some tcb)
    (hPa : ipcBufferSlotPAddr? st tcb idx false = some pa)
    (hN : n ≠ 0) (hAddr : pairAddr bytes 0 = pa.toNat) (hWord : pairWord bytes 0 = w) :
    ipcBufferReadMr (syncUserWords st bytes n.toNat) tid idx = .ok w := by
  obtain ⟨b, c, hEq⟩ := syncUserWords_eq_words st bytes n.toNat
  have hTcb' : (syncUserWords st bytes n.toNat).getTcb? tid = some tcb := by
    rw [hEq]; simpa [SystemState.getTcb?] using hTcb
  have hPa' : ipcBufferSlotPAddr? (syncUserWords st bytes n.toNat) tcb idx false = some pa := by
    rw [hEq]; simpa [ipcBufferSlotPAddr?, ipcBufferWordPAddrIn?, ipcBufferWordIn?,
      lookupIPCBuffer, bufferFrameBase?, SystemState.getFrame?] using hPa
  rw [ipcBufferReadMr_of_slotPAddr? _ tid tcb idx pa hTcb' hPa']
  have hK : n.toNat ≠ 0 := fun e => hN (UInt16.toNat_inj.mp (by simpa using e))
  obtain ⟨k, hk⟩ : ∃ k, n.toNat = k + 1 := ⟨n.toNat - 1, by omega⟩
  simp only [syncUserWords, hK, ↓reduceIte, userWordAt, syncedWordAt, count16_toNat_toUInt16]
  simp only [hk, syncedWordFrom, hAddr, hWord, ite_true]

/-- WS-ZA ZA5.2: the pairs `entries` laid out as an entry-word buffer — what the
HAL's capture writes, built in Lean for the host suites. -/
noncomputable def encodeWordPairs (entries : List (PAddr × UInt64)) : ByteArray :=
  entries.foldl (fun b (pa, w) =>
    let le (x : UInt64) (acc : ByteArray) : ByteArray :=
      (List.range 8).foldl (fun a j => a.push (x >>> (8 * j).toUInt64).toUInt8) acc
    le w (le pa.word b)) ByteArray.empty

-- ============================================================================
-- `v0.36.47` audit — the overflow words cross the boundary in runs
-- ============================================================================

/-- The page the HAL bounds a run against: its `PAGE_BYTES`
(`rust/sele4n-hal/src/user_translation.rs`), the 4 KiB page `pageOffset` and
`ipcBufferWordIn?` already assume. -/
noncomputable def wordRunPageBytes : Nat := 4096

/-- The addresses a run names, in order. -/
noncomputable def expandRun (run : PAddr × Nat) : List PAddr :=
  (List.range run.2).map (fun i => PAddr.ofNat (run.1.toNat + 8 * i))

/-- The addresses a list of runs names, in order. -/
noncomputable def expandRuns (runs : List (PAddr × Nat)) : List PAddr := runs.flatMap expandRun

/-- **WS-ZA ZA5.2: the first slot from `i` the resolver answers**, looking at
`k` slots, or `i + k` when none does.  A scalar answer, so the entry's run loop
builds nothing. -/
noncomputable def nextResolvedSlot (st : SystemState) (tcb : SeLe4n.Model.TCB) : Nat → Nat → Nat
  | i, 0 => i
  | i, k + 1 =>
    match ipcBufferSlotPAddr? st tcb i false with
    | some _ => i
    | none => nextResolvedSlot st tcb (i + 1) k

/-- **WS-ZA ZA5.2: how long a run starting at `base` grows**: from `len` words,
each following slot (from `i`, `k` of them) that the resolver answers at the
next word of `base`'s page extends it, and the first that does not ends it. -/
noncomputable def runExtent (st : SystemState) (tcb : SeLe4n.Model.TCB) (base : Nat) :
    Nat → Nat → Nat → Nat
  | _, len, 0 => len
  | i, len, k + 1 =>
    match ipcBufferSlotPAddr? st tcb i false with
    | some pa =>
      if pa.toNat = base + 8 * len ∧ pa.toNat / wordRunPageBytes = base / wordRunPageBytes then
        runExtent st tcb base (i + 1) (len + 1) k
      else len
    | none => len

/-- The runs of the slots from `i` below `stop` (`fuel` bounds the recursion;
`stop` suffices, since every run consumes a slot). -/
noncomputable def overflowRunsFrom (st : SystemState) (tcb : SeLe4n.Model.TCB) (stop : Nat) :
    Nat → Nat → List (PAddr × Nat)
  | 0, _ => []
  | fuel + 1, i =>
    let s := nextResolvedSlot st tcb i (stop - i)
    if s < stop then
      match ipcBufferSlotPAddr? st tcb s false with
      | some pa =>
        let len := runExtent st tcb pa.toNat (s + 1) 1 (stop - (s + 1))
        (pa, len) :: overflowRunsFrom st tcb stop fuel (s + len)
      | none => []
    else []

/-- **WS-ZA ZA5.2 (the `v0.36.47` audit's runs, planned without a list): the
contiguous runs of a thread's overflow slots `0 .. stop`** that the resolver
answers — `(base, n)` names the `n` words `base, base + 8, …`, a run is
extended only by the next word of the same page, and the HAL reads each run
with one translation.  The entry's capture walks exactly this recursion
(`SyscallDispatchEntry.captureOverflowRuns`); here it is a list so the two
facts below can be stated: the runs are the slots the decode reads
(`expandRuns_overflowRuns`), and no run leaves its page
(`overflowRuns_within_page`).  The walk stops at `maxOverflowSlots`: no slot
past it resolves (`ipcBufferSlotPAddr?`). -/
noncomputable def overflowRuns (st : SystemState) (tcb : SeLe4n.Model.TCB) (stop : Nat) :
    List (PAddr × Nat) :=
  overflowRunsFrom st tcb (min stop maxOverflowSlots) (min stop maxOverflowSlots) 0

/-- What `nextResolvedSlot` skips resolves to nothing. -/
theorem nextResolvedSlot_spec (st : SystemState) (tcb : SeLe4n.Model.TCB) :
    ∀ (k i : Nat), i ≤ nextResolvedSlot st tcb i k ∧ nextResolvedSlot st tcb i k ≤ i + k ∧
      (List.range' i k).filterMap (fun j => ipcBufferSlotPAddr? st tcb j false) =
        (List.range' (nextResolvedSlot st tcb i k) (i + k - nextResolvedSlot st tcb i k)).filterMap
          (fun j => ipcBufferSlotPAddr? st tcb j false)
  | 0, i => by simp [nextResolvedSlot]
  | k + 1, i => by
    unfold nextResolvedSlot
    split
    · rename_i pa hPa
      refine ⟨Nat.le_refl _, by omega, ?_⟩
      rw [show i + (k + 1) - i = k + 1 by omega]
    · rename_i hNone
      obtain ⟨h1, h2, h3⟩ := nextResolvedSlot_spec st tcb k (i + 1)
      refine ⟨by omega, by omega, ?_⟩
      rw [List.range'_succ, List.filterMap_cons, hNone, h3,
        show i + 1 + k = i + (k + 1) by omega]

/-- The slot `nextResolvedSlot` stops at, short of its bound, resolves. -/
theorem nextResolvedSlot_resolves (st : SystemState) (tcb : SeLe4n.Model.TCB) :
    ∀ (k i : Nat), nextResolvedSlot st tcb i k < i + k →
      ∃ pa, ipcBufferSlotPAddr? st tcb (nextResolvedSlot st tcb i k) false = some pa
  | 0, i, h => by simp [nextResolvedSlot] at h
  | k + 1, i, h => by
    unfold nextResolvedSlot at h ⊢
    split
    · rename_i pa hPa; exact ⟨pa, hPa⟩
    · rename_i hNone
      rw [hNone] at h
      exact nextResolvedSlot_resolves st tcb k (i + 1) (by simp only at h; omega)

/-- What `runExtent` consumes: the slots it takes resolve, in order, to the
words after `base`'s `len`-th, all in `base`'s page; what it leaves is the
rest of the slots. -/
theorem runExtent_spec (st : SystemState) (tcb : SeLe4n.Model.TCB) (base : Nat) :
    ∀ (k i len : Nat), len ≤ runExtent st tcb base i len k ∧
      runExtent st tcb base i len k ≤ len + k ∧
      (List.range' i k).filterMap (fun j => ipcBufferSlotPAddr? st tcb j false) =
        (List.range (runExtent st tcb base i len k - len)).map
            (fun j => PAddr.ofNat (base + 8 * (len + j))) ++
          (List.range' (i + (runExtent st tcb base i len k - len))
              (k - (runExtent st tcb base i len k - len))).filterMap
            (fun j => ipcBufferSlotPAddr? st tcb j false) ∧
      ∀ j, j < runExtent st tcb base i len k - len →
        (base + 8 * (len + j)) / wordRunPageBytes = base / wordRunPageBytes
  | 0, i, len => by simp [runExtent]
  | k + 1, i, len => by
    unfold runExtent
    split
    · rename_i pa hPa
      split
      · rename_i hNext
        obtain ⟨h1, h2, h3, h4⟩ := runExtent_spec st tcb base k (i + 1) (len + 1)
        generalize hr : runExtent st tcb base (i + 1) (len + 1) k = r at h1 h2 h3 h4
        obtain ⟨m, rfl⟩ : ∃ m, r = len + 1 + m := ⟨r - (len + 1), by omega⟩
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [show len + 1 + m - len = m + 1 by omega, List.range'_succ, List.filterMap_cons, hPa,
            show len + 1 + m - (len + 1) = m by omega] at *
          rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append, h3,
            show i + (m + 1) = i + 1 + m by omega, show k + 1 - (m + 1) = k - m by omega]
          dsimp only
          have hpa : pa = PAddr.ofNat (base + 8 * (len + 0)) := by
            rw [← PAddr.ofNat_toNat pa, hNext.1, Nat.add_zero]
          rw [← hpa]
          congr 2
          apply List.map_congr_left
          intro j _
          simp only [Function.comp]
          congr 1
          omega
        · rw [show len + 1 + m - len = m + 1 by omega] at *
          rw [show len + 1 + m - (len + 1) = m by omega] at h4
          intro j hj
          cases j with
          | zero =>
            simp only [Nat.add_zero]
            rw [← hNext.1]
            exact hNext.2
          | succ j =>
            have := h4 j (by omega)
            rw [show len + (j + 1) = len + 1 + j by omega]
            exact this
      · refine ⟨Nat.le_refl _, by omega, ?_, by simp⟩
        simp
    · refine ⟨Nat.le_refl _, by omega, ?_, by simp⟩
      simp

/-- **The runs are the slots the decode reads**: from slot `i`, with enough
fuel, the runs name exactly the slots below `stop` the resolver answers, in
order. -/
theorem expandRuns_overflowRunsFrom (st : SystemState) (tcb : SeLe4n.Model.TCB) (stop : Nat) :
    ∀ (fuel i : Nat), stop - i ≤ fuel →
      expandRuns (overflowRunsFrom st tcb stop fuel i) =
        (List.range' i (stop - i)).filterMap (fun j => ipcBufferSlotPAddr? st tcb j false)
  | 0, i, h => by
    simp only [overflowRunsFrom, expandRuns, List.flatMap_nil]
    rw [show stop - i = 0 by omega]; rfl
  | fuel + 1, i, h => by
    obtain ⟨n1, n2, n3⟩ := nextResolvedSlot_spec st tcb (stop - i) i
    simp only [overflowRunsFrom]
    generalize hs : nextResolvedSlot st tcb i (stop - i) = s at n1 n2 n3
    split
    · rename_i hLt
      obtain ⟨pa, hPa⟩ := nextResolvedSlot_resolves st tcb (stop - i) i (by omega)
      rw [hs] at hPa
      rw [hPa]
      dsimp only
      obtain ⟨r1, r2, r3, -⟩ := runExtent_spec st tcb pa.toNat (stop - (s + 1)) (s + 1) 1
      generalize hlen : runExtent st tcb pa.toNat (s + 1) 1 (stop - (s + 1)) = len at r1 r2 r3
      have ih := expandRuns_overflowRunsFrom st tcb stop fuel (s + len) (by omega)
      simp only [expandRuns, List.flatMap_cons] at ih ⊢
      rw [ih, n3, show i + (stop - i) - s = (stop - (s + 1)) + 1 by omega, List.range'_succ,
        List.filterMap_cons, hPa, r3]
      obtain ⟨m, rfl⟩ : ∃ m, len = m + 1 := ⟨len - 1, by omega⟩
      simp only [expandRun, List.range_succ_eq_map, List.map_cons, List.map_map,
        Nat.mul_zero, Nat.add_zero, PAddr.ofNat_toNat, List.cons_append,
        show m + 1 - 1 = m by omega]
      congr 1
      rw [show s + 1 + m = s + (m + 1) by omega,
        show stop - (s + 1) - m = stop - (s + (m + 1)) by omega, List.append_cancel_right_eq]
      apply List.map_congr_left
      intro j _
      simp only [Function.comp]
      congr 1
      omega
    · rename_i hGe
      simp only [expandRuns, List.flatMap_nil]
      rw [n3, show i + (stop - i) - s = 0 by omega]
      rfl

/-- **The runs are the slots the decode reads**: the overflow runs of a
thread's slots `0 .. stop` name exactly the slots the resolver answers, in
order — the words `callerOverflowAddrs` names and the decode reads. -/
theorem expandRuns_overflowRuns (st : SystemState) (tcb : SeLe4n.Model.TCB) (stop : Nat) :
    expandRuns (overflowRuns st tcb stop) =
      (List.range stop).filterMap (fun j => ipcBufferSlotPAddr? st tcb j false) := by
  rw [overflowRuns, expandRuns_overflowRunsFrom st tcb _ _ 0 (by omega),
    List.range_eq_range', Nat.sub_zero]
  by_cases h : stop ≤ maxOverflowSlots
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega),
      show stop = maxOverflowSlots + (stop - maxOverflowSlots) by omega,
      ← List.range'_append, List.filterMap_append]
    suffices hN : (List.range' (0 + 1 * maxOverflowSlots) (stop - maxOverflowSlots)).filterMap
        (fun j => ipcBufferSlotPAddr? st tcb j false) = [] by rw [hN, List.append_nil]
    apply List.filterMap_eq_nil_iff.mpr
    intro j hj
    rw [List.mem_range'] at hj
    obtain ⟨i, -, rfl⟩ := hj
    unfold ipcBufferSlotPAddr?
    rw [ite_eq_right (by omega)]

/-- Each run of `overflowRunsFrom` starts at an answered slot and stays in its
page: `base % 4096 + 8 · n ≤ 4096`, with `n ≥ 1`. -/
theorem overflowRunsFrom_within_page (st : SystemState) (tcb : SeLe4n.Model.TCB) (stop : Nat) :
    ∀ (fuel i : Nat) (run : PAddr × Nat), run ∈ overflowRunsFrom st tcb stop fuel i →
      0 < run.2 ∧ run.1.toNat % wordRunPageBytes + 8 * run.2 ≤ wordRunPageBytes
  | 0, _, _, h => by simp [overflowRunsFrom] at h
  | fuel + 1, i, run, h => by
    simp only [overflowRunsFrom] at h
    split at h
    · split at h
      · rename_i pa hPa
        rcases List.mem_cons.mp h with rfl | hMem
        · obtain ⟨r1, r2, -, r4⟩ := runExtent_spec st tcb pa.toNat
            (stop - (nextResolvedSlot st tcb i (stop - i) + 1))
            (nextResolvedSlot st tcb i (stop - i) + 1) 1
          generalize runExtent st tcb pa.toNat (nextResolvedSlot st tcb i (stop - i) + 1) 1
            (stop - (nextResolvedSlot st tcb i (stop - i) + 1)) = len at r1 r2 r4
          have hAl := ipcBufferSlotPAddr?_aligned st tcb _ false pa hPa
          refine ⟨by omega, ?_⟩
          by_cases hOne : len = 1
          · subst hOne
            simp only [wordRunPageBytes] at hAl ⊢
            omega
          · have hLast := r4 (len - 2) (by omega)
            simp only [wordRunPageBytes] at hLast hAl ⊢
            rw [show 1 + (len - 2) = len - 1 by omega] at hLast
            omega
        · exact overflowRunsFrom_within_page st tcb stop fuel _ run hMem
      · simp at h
    · simp at h

/-- **The kernel never asks the HAL for a run it refuses**: every overflow run
lies within its page — `base % 4096 + 8 · n ≤ 4096`, the bound
`user_word_run_admissible` checks — and names at least one word. -/
theorem overflowRuns_within_page (st : SystemState) (tcb : SeLe4n.Model.TCB) (stop : Nat)
    (run : PAddr × Nat) (h : run ∈ overflowRuns st tcb stop) :
    0 < run.2 ∧ run.1.toNat % wordRunPageBytes + 8 * run.2 ≤ wordRunPageBytes :=
  overflowRunsFrom_within_page st tcb _ _ 0 run h

-- ============================================================================
-- The capture's walk on words
-- ============================================================================

/-- `nextResolvedSlot` on word counters (`nextResolvedSlotW_toNat`): a slot
index is read as a `Nat` through 32 bits. -/
def nextResolvedSlotW (st : SystemState) (tcb : SeLe4n.Model.TCB) (i k : UInt64) : UInt64 :=
  if _hk : k = 0 then i
  else
    match ipcBufferSlotPAddr? st tcb (wordToNatSmall i) false with
    | some _ => i
    | none => nextResolvedSlotW st tcb (i + 1) (k - 1)
  termination_by k.toNat
  decreasing_by
    all_goals
      rw [SeLe4n.Model.SlotOccupancy.toNat_sub_one _hk]
      have : k.toNat ≠ 0 := fun e => _hk (UInt64.toNat_inj.mp (by simpa using e))
      omega

theorem nextResolvedSlotW_toNat (st : SystemState) (tcb : SeLe4n.Model.TCB) :
    ∀ (n : Nat) (i k : UInt64), k.toNat = n → i.toNat + n < 2 ^ 32 →
      (nextResolvedSlotW st tcb i k).toNat = nextResolvedSlot st tcb i.toNat n
  | 0, i, k, hk, _ => by
    have : k = 0 := UInt64.toNat_inj.mp (by simpa using hk)
    subst this; rw [nextResolvedSlotW]; rfl
  | n + 1, i, k, hk, hb => by
    have hk0 : k ≠ 0 := fun e => by subst e; simp at hk
    rw [nextResolvedSlotW, dite_eq_right hk0, nextResolvedSlot, wordToNatSmall_eq (by omega)]
    split
    · rfl
    · have hi : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      rw [nextResolvedSlotW_toNat st tcb n (i + 1) (k - 1)
        (by rw [SeLe4n.Model.SlotOccupancy.toNat_sub_one hk0]; omega) (by omega), hi]

/-- `runExtent` on word counters and the run's base address word
(`runExtentW_toNat`): the next slot extends the run when it is in the base's
page, tested first, at the next word's address, both on words. -/
def runExtentW (st : SystemState) (tcb : SeLe4n.Model.TCB) (base i len k : UInt64) : UInt64 :=
  if _hk : k = 0 then len
  else
    match ipcBufferSlotPAddr? st tcb (wordToNatSmall i) false with
    | some pa =>
      if pa.word >>> 12 = base >>> 12 ∧ pa.word = base + 8 * len then
        runExtentW st tcb base (i + 1) (len + 1) (k - 1)
      else len
    | none => len
  termination_by k.toNat
  decreasing_by
    all_goals
      rw [SeLe4n.Model.SlotOccupancy.toNat_sub_one _hk]
      have : k.toNat ≠ 0 := fun e => _hk (UInt64.toNat_inj.mp (by simpa using e))
      omega

/-- The run's test on words is its test on numbers, for a run shorter than
`2 ^ 32` words: a word sum that wraps lands below the base, outside its
page. -/
theorem runStep_word_iff (base pa len : UInt64) (hl : len.toNat < 2 ^ 32) :
    (pa >>> 12 = base >>> 12 ∧ pa = base + 8 * len) ↔
      (pa.toNat = base.toNat + 8 * len.toNat ∧ pa.toNat / wordRunPageBytes = base.toNat / wordRunPageBytes) := by
  unfold wordRunPageBytes
  have hp : ∀ x : UInt64, (x >>> 12).toNat = x.toNat / 4096 := fun x => by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hs : (base + 8 * len).toNat = (base.toNat + 8 * len.toNat) % 2 ^ 64 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]
    rw [Nat.mod_eq_of_lt (show 8 * len.toNat < 2 ^ 64 by omega)]
  have hb := UInt64.toNat_lt_size base
  have hpa := UInt64.toNat_lt_size pa
  simp only [UInt64.size] at hb hpa
  constructor
  · rintro ⟨h1, h2⟩
    have e1 : pa.toNat / 4096 = base.toNat / 4096 := by rw [← hp, ← hp, h1]
    have e2 : pa.toNat = (base.toNat + 8 * len.toNat) % 2 ^ 64 := by rw [← hs, h2]
    refine ⟨?_, e1⟩
    rw [e2]; apply Nat.mod_eq_of_lt
    -- A wrapped sum is below the base by more than a page.
    rcases Nat.lt_or_ge (base.toNat + 8 * len.toNat) (2 ^ 64) with h | h
    · exact h
    · exfalso
      have : (base.toNat + 8 * len.toNat) % 2 ^ 64 = base.toNat + 8 * len.toNat - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega
  · rintro ⟨h1, h2⟩
    refine ⟨UInt64.toNat_inj.mp (by rw [hp, hp, h2]), UInt64.toNat_inj.mp ?_⟩
    rw [hs, h1, Nat.mod_eq_of_lt (by omega)]

theorem runExtentW_toNat (st : SystemState) (tcb : SeLe4n.Model.TCB) (base : UInt64) :
    ∀ (n : Nat) (i len k : UInt64), k.toNat = n → i.toNat + n < 2 ^ 32 → len.toNat + n < 2 ^ 32 →
      (runExtentW st tcb base i len k).toNat = runExtent st tcb base.toNat i.toNat len.toNat n
  | 0, i, len, k, hk, _, _ => by
    have : k = 0 := UInt64.toNat_inj.mp (by simpa using hk)
    subst this; rw [runExtentW]; rfl
  | n + 1, i, len, k, hk, hi, hl => by
    have hk0 : k ≠ 0 := fun e => by subst e; simp at hk
    rw [runExtentW, dite_eq_right hk0, runExtent, wordToNatSmall_eq (by omega)]
    split
    · rename_i pa _
      have hiff := runStep_word_iff base pa.word len (by omega)
      have hpaN : pa.toNat = pa.word.toNat := rfl
      by_cases hc : pa.word >>> 12 = base >>> 12 ∧ pa.word = base + 8 * len
      · rw [ite_eq_left hc, ite_eq_left (by rw [hpaN]; exact hiff.mp hc)]
        have hi1 : (i + 1).toNat = i.toNat + 1 := by
          rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
        have hl1 : (len + 1).toNat = len.toNat + 1 := by
          rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
        rw [runExtentW_toNat st tcb base n (i + 1) (len + 1) (k - 1)
          (by rw [SeLe4n.Model.SlotOccupancy.toNat_sub_one hk0]; omega) (by omega) (by omega), hi1, hl1]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mpr (by rw [← hpaN]; exact h)))]
    · rfl

/-- `overflowRunsFrom` on word counters: the walk the entry's capture runs
(`SyscallDispatchEntry.captureOverflowRuns`), step for step, answering the
runs as a list.  `overflowRuns` runs on it (`overflowRuns_eq_impl`), so the
suites that check the runs check this walk. -/
noncomputable def overflowRunsFromW (st : SystemState) (tcb : SeLe4n.Model.TCB) (stop fuel i : UInt64) :
    List (PAddr × Nat) :=
  if _hf : fuel = 0 then []
  else
    let s := nextResolvedSlotW st tcb i (stop - i)
    if s < stop then
      match ipcBufferSlotPAddr? st tcb (wordToNatSmall s) false with
      | some pa =>
        let len := runExtentW st tcb pa.word (s + 1) 1 (stop - (s + 1))
        (pa, len.toNat) :: overflowRunsFromW st tcb stop (fuel - 1) (s + len)
      | none => []
    else []
  termination_by fuel.toNat
  decreasing_by
    rw [SeLe4n.Model.SlotOccupancy.toNat_sub_one _hf]
    have : fuel.toNat ≠ 0 := fun e => _hf (UInt64.toNat_inj.mp (by simpa using e))
    omega

theorem overflowRunsFromW_toNat (st : SystemState) (tcb : SeLe4n.Model.TCB) (stop : UInt64)
    (hStop : stop.toNat < 2 ^ 32) :
    ∀ (n : Nat) (fuel i : UInt64), fuel.toNat = n → i.toNat ≤ stop.toNat →
      overflowRunsFromW st tcb stop fuel i = overflowRunsFrom st tcb stop.toNat n i.toNat
  | 0, fuel, i, hf, _ => by
    have : fuel = 0 := UInt64.toNat_inj.mp (by simpa using hf)
    subst this; rw [overflowRunsFromW]; rfl
  | n + 1, fuel, i, hf, hi => by
    have hf0 : fuel ≠ 0 := fun e => by subst e; simp at hf
    have hSub : (stop - i).toNat = stop.toNat - i.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hi)
    have hS := nextResolvedSlotW_toNat st tcb (stop.toNat - i.toNat) i (stop - i) hSub
      (by omega)
    rw [overflowRunsFromW, dite_eq_right hf0, overflowRunsFrom]
    dsimp only
    rw [← hS]
    generalize hs : nextResolvedSlotW st tcb i (stop - i) = s
    by_cases hlt : s < stop
    · have hlt' : s.toNat < stop.toNat := UInt64.lt_iff_toNat_lt.mp hlt
      rw [ite_eq_left hlt, ite_eq_left hlt', wordToNatSmall_eq (by omega)]
      split
      · rename_i pa _
        have hs1 : (s + 1).toNat = s.toNat + 1 := by
          rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
        have hSub1 : (stop - (s + 1)).toNat = stop.toNat - (s.toNat + 1) := by
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hs1]
        have hE := runExtentW_toNat st tcb pa.word (stop.toNat - (s.toNat + 1)) (s + 1) 1
          (stop - (s + 1)) hSub1 (by omega) (by simp only [UInt64.reduceToNat]; omega)
        have hpaN : pa.toNat = pa.word.toNat := rfl
        rw [hs1] at hE
        simp only [UInt64.reduceToNat] at hE
        obtain ⟨-, r2, -⟩ := runExtent_spec st tcb pa.toNat (stop.toNat - (s.toNat + 1))
          (s.toNat + 1) 1
        rw [hpaN, ← hE] at r2
        generalize runExtentW st tcb pa.word (s + 1) 1 (stop - (s + 1)) = len at hE r2 ⊢
        have hsl : (s + len).toNat = s.toNat + len.toNat := by
          rw [UInt64.toNat_add]; omega
        rw [hpaN, ← hE, overflowRunsFromW_toNat st tcb stop hStop n (fuel - 1) (s + len)
          (by rw [SeLe4n.Model.SlotOccupancy.toNat_sub_one hf0]; omega) (by omega), hsl]
      · rfl
    · have hge : ¬ s.toNat < stop.toNat := fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
      rw [ite_eq_right hlt, ite_eq_right hge]

/-- `overflowRuns` as compiled: the word walk to the stop clamped at
`maxOverflowSlots`. -/
@[inline] noncomputable def overflowRunsImpl (st : SystemState) (tcb : SeLe4n.Model.TCB) (stop : Nat) :
    List (PAddr × Nat) :=
  let w := UInt64.ofNat (min stop maxOverflowSlots)
  overflowRunsFromW st tcb w w 0

@[csimp] theorem overflowRuns_eq_impl : @overflowRuns = @overflowRunsImpl := by
  funext st tcb stop
  unfold overflowRuns overflowRunsImpl
  have hM : min stop maxOverflowSlots ≤ 116 := by
    unfold maxOverflowSlots maxMessageRegisters; omega
  have hS : (UInt64.ofNat (min stop maxOverflowSlots)).toNat = min stop maxOverflowSlots := by
    simp only [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  dsimp only
  rw [overflowRunsFromW_toNat st tcb _ (by omega) _ _ 0 hS (by simp), hS]
  rfl

-- ============================================================================
-- The decode reads only captured words
-- ============================================================================

/-- **The HAL's capture contract** for an entry's `n` word pairs `b` against
the machine's memory `mem`: each pair holds the word `mem` holds at the
pair's address.  The kernel names the addresses (`overflowRuns`,
`captureSenderCapAddrs`, `captureReceivePath`) and the HAL only loads them
(`ffi_capture_user_words`); this is what the load promises.  It is a
hypothesis of the theorems that read memory through a capture
(`ipcBufferReadMr_captured`), never an axiom. -/
def PairsHoldMemory (mem : GhostMemory) (b : ByteArray) (n : Nat) : Prop :=
  ∀ j, j < n → ∀ pa : PAddr, pairAddr b j = pa.toNat →
    pairWord b j = SeLe4n.Kernel.Architecture.readUInt64 mem pa

/-- Some pair of the entry's `n` names address `pa`. -/
def PairsName (b : ByteArray) (n : Nat) (pa : PAddr) : Prop :=
  ∃ j, j < n ∧ pairAddr b j = pa.toNat

/-- A scan over pairs that all hold memory, one of which names `pa`, answers
the word memory holds at `pa`. -/
theorem syncedWordFrom_of_held (mem : GhostMemory) (b : ByteArray) (pa : PAddr) :
    ∀ (k i : Nat),
      (∀ j, i ≤ j → j < i + k → ∀ q : PAddr, pairAddr b j = q.toNat →
        pairWord b j = SeLe4n.Kernel.Architecture.readUInt64 mem q) →
      (∃ j, i ≤ j ∧ j < i + k ∧ pairAddr b j = pa.toNat) →
      syncedWordFrom b pa i k = SeLe4n.Kernel.Architecture.readUInt64 mem pa
  | 0, i, _, ⟨j, h1, h2, _⟩ => by omega
  | k + 1, i, hHeld, ⟨j, h1, h2, h3⟩ => by
    unfold syncedWordFrom
    by_cases hi : pairAddr b i = pa.toNat
    · rw [ite_eq_left hi]; exact hHeld i (Nat.le_refl _) (by omega) pa hi
    · rw [ite_eq_right hi]
      have hj : j ≠ i := fun e => hi (e ▸ h3)
      exact syncedWordFrom_of_held mem b pa k (i + 1)
        (fun j' a c q hq => hHeld j' (by omega) (by omega) q hq) ⟨j, by omega, by omega, h3⟩

/-- **A captured word is memory's word**: where the entry's pairs hold memory
and one names `pa`, the decode's read at `pa` is the word memory holds
there. -/
theorem userWordAt_captured (ms : MachineState) (pa : PAddr)
    (hHeld : PairsHoldMemory ms.memory ms.entryWordBytes ms.entryWordCount.toNat)
    (hNamed : PairsName ms.entryWordBytes ms.entryWordCount.toNat pa) :
    userWordAt ms pa = SeLe4n.Kernel.Architecture.readUInt64 ms.memory pa := by
  obtain ⟨j, hj, hA⟩ := hNamed
  unfold userWordAt
  exact syncedWordFrom_of_held ms.memory _ pa _ 0
    (fun j' _ h q hq => hHeld j' (by omega) q hq) ⟨j, Nat.zero_le _, by omega, hA⟩

/-- **The resolver answers every overflow slot of a buffer the lookup
answers** at a word-aligned base, at the slot's offset: the address the
decode reads (`ipcBufferReadMr`) is the address the capture names.  The
validator admits only a buffer aligned to its size
(`IpcBufferValidation`, seL4's `checkValidIPCBuffer`), in a page-aligned
frame. -/
theorem ipcBufferSlotPAddr?_of_lookup {isReceiver : Bool} {st : SystemState} {tcb : TCB}
    {base : PAddr} {idx : Nat}
    (h : lookupIPCBuffer isReceiver st tcb = some base) (hA : base.toNat % 8 = 0)
    (hIdx : idx < maxOverflowSlots) :
    ipcBufferSlotPAddr? st tcb idx isReceiver = some (ipcBufferWordAt base idx) := by
  have hW : idx < ipcBufferWords := by
    rw [ipcBufferWords_eq]; unfold maxOverflowSlots at hIdx
    simp [maxMessageRegisters] at hIdx; omega
  unfold ipcBufferSlotPAddr? ipcBufferWordPAddrIn? ipcBufferWordIn?
  rw [ite_eq_left hIdx, h]
  -- The word wraps at `2^64`, a multiple of 8, so the sum's alignment holds.
  have : (ipcBufferWordAt base idx).toNat % 8 = 0 := by
    rw [ipcBufferWordAt_eq_ofNat]
    simp only [PAddr.toNat, PAddr.val, PAddr.ofNat, UInt64.toNat_ofNat']
    rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    simp only [PAddr.toNat, PAddr.val] at hA; omega
  simp [hW, this]

/-- The entry's words do not move a buffer. -/
theorem lookupIPCBuffer_syncUserWords (b : Bool) (st : SystemState) (bytes : ByteArray) (n : Nat)
    (tcb : TCB) : lookupIPCBuffer b (syncUserWords st bytes n) tcb = lookupIPCBuffer b st tcb := by
  unfold syncUserWords; split <;> rfl

/-- The entry's words do not move a thread. -/
theorem getTcb?_syncUserWords (st : SystemState) (bytes : ByteArray) (n : Nat) (tid : ThreadId) :
    (syncUserWords st bytes n).getTcb? tid = st.getTcb? tid := by
  unfold syncUserWords; split <;> rfl

/-- **The decode reads memory, through the entry's capture.**  Given the HAL's
capture contract (`PairsHoldMemory`: each captured pair holds the word memory
holds at its address) and that the capture named the runs of thread `tcb`'s
overflow slots below `stop` (`overflowRuns`, what the entry's capture walks),
every read of a slot below `stop` that succeeds answers the word memory holds
at the slot's address — the address the capture's resolver names.  The
thread's buffer is word-aligned (`hAligned`), as the validator admits it. -/
theorem ipcBufferReadMr_captured (st : SystemState) (tid : ThreadId) (tcb : TCB)
    (stop idx : Nat) (bytes : ByteArray) (n : UInt16)
    (hTcb : st.getTcb? tid = some tcb) (hIdx : idx < stop)
    (hAligned : ∀ base, lookupIPCBuffer false st tcb = some base → base.toNat % 8 = 0)
    (hHeld : PairsHoldMemory st.machine.memory bytes n.toNat)
    (hCover : ∀ pa ∈ expandRuns (overflowRuns st tcb stop), PairsName bytes n.toNat pa) :
    match ipcBufferReadMr (syncUserWords st bytes n.toNat) tid idx with
    | .ok w => ∃ pa, ipcBufferSlotPAddr? st tcb idx false = some pa ∧
        w = SeLe4n.Kernel.Architecture.readUInt64 st.machine.memory pa
    | .error _ => True := by
  unfold ipcBufferReadMr
  rw [getTcb?_syncUserWords, hTcb]
  by_cases hMax : idx ≥ maxOverflowSlots
  · simp only [hMax, ite_true]
  · simp only [hMax, ite_false, lookupIPCBuffer_syncUserWords]
    cases hB : lookupIPCBuffer false st tcb with
    | none => trivial
    | some base =>
      have hSlot := ipcBufferSlotPAddr?_of_lookup hB (hAligned base hB) (Nat.lt_of_not_ge hMax)
      refine ⟨_, hSlot, ?_⟩
      have hMem : ipcBufferWordAt base idx ∈ expandRuns (overflowRuns st tcb stop) := by
        rw [expandRuns_overflowRuns]
        exact List.mem_filterMap.mpr ⟨idx, List.mem_range.mpr hIdx, hSlot⟩
      obtain ⟨j, hj, hA⟩ := hCover _ hMem
      have hn : n.toNat ≠ 0 := by omega
      have hW := userWordAt_captured (syncUserWords st bytes n.toNat).machine (ipcBufferWordAt base idx)
        (by simp only [syncUserWords, hn, ite_false, count16_toNat_toUInt16]; exact hHeld)
        (by simp only [syncUserWords, hn, ite_false, count16_toNat_toUInt16]; exact ⟨j, hj, hA⟩)
      rw [hW, syncUserWords_memory]

end SeLe4n.Kernel.Architecture.IpcBufferRead
