-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n - A Lean Microkernel
  Copyright (C) 2026 Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.CrossCore.FaultAnswerInPlace
import SeLe4n.Kernel.IPC.CrossCore.ReplyRecvCapsDelivered

/-!
# A fault answered in place by a long reply

A fault handler answering with more than four words (a long `Reply` or
`ReplyRecv`) supplies its restart words past the fourth from its IPC buffer, as
seL4's `copyMRsFaultReply` reads them.  The answer is `performFaultAnswer`'s
with each reply word read by `faultReplyWordLong`: word `i` of the
replier's inline registers below four, its IPC-buffer overflow slot
`i - 4` past them, read in the state the answer runs on.  Every write
before the answer keeps every buffer read (`ipcBufferReadsAgree`), so those are
the words the specification's message holds.

Each shape the short fault answer runs in place has its long form here:

* `.reply` on every reply-stack shape, after the written pop
  (`performFaultReplyPopAnswerLong`, `LongReplyPopDelivered.lean`);
* `.replyRecv` blocking on the endpoint after any reply arm
  (`performReplyRecvArmFaultAnswerLong`, `ReplyRecvBlockComposed.lean`).

None builds the fault record, the reply's message, the outcome or a frame.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.Concurrency

/-- Reply word `i` of a long fault reply, or the faulted thread's own
`fallback` past the `len` words the reply supplied: word `i` of the
replier `s`'s message, its inline register below four and its IPC-buffer
overflow slot past them, read in `X`.  Out of line, reading `X` borrowed, so it
returns a bare machine word and the state is not held across the restart. -/
@[noinline] noncomputable def faultReplyWordLong (X : @& SystemState) (s : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (len i : Nat) (fallback : UInt64) : UInt64 :=
  if i < len then
    (if i < 4 then Architecture.regLayoutWord SeLe4n.arm64DefaultLayout rf i
     else overflowWordAt X s (i - 4))
  else fallback

/-- `faultReplyWordLong` as compiled: its overflow slot `i - 4` read on a word
(`faultReplyWordLong_eq_word`), below the last message register and `0` past
it, where the read refuses. -/
@[noinline] def faultReplyWordLongI (X : @& SystemState) (s : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (len i : Nat) (fallback : UInt64) : UInt64 :=
  if i < len then
    (if i < 4 then Architecture.regLayoutWord SeLe4n.arm64DefaultLayout rf i
     else if i < 120 then overflowWordAtW X s (UInt64.ofNat i - 4) else 0)
  else fallback

theorem overflowWordAt_sub_four (X : SystemState) (s : SeLe4n.ThreadId) (i : Nat) (h4 : ¬ i < 4) :
    (if i < 120 then overflowWordAtW X s (UInt64.ofNat i - 4) else 0) = overflowWordAt X s (i - 4) := by
  split
  · rename_i h
    have : UInt64.ofNat i - 4 = UInt64.ofNat (i - 4) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]
      simp; omega
    rw [this, overflowWordAtW_eq X s (i - 4) (by omega)]
  · rename_i h
    unfold overflowWordAt Architecture.IpcBufferRead.ipcBufferReadMrK
    have hM : Architecture.IpcBufferRead.maxOverflowSlots = 116 := by decide
    rw [ite_eq_left (by rw [hM]; omega)]

@[csimp] theorem faultReplyWordLong_eq_word : @faultReplyWordLong = @faultReplyWordLongI := by
  funext X s rf len i fb
  unfold faultReplyWordLong faultReplyWordLongI
  split
  · split
    · rfl
    · rename_i h4; rw [overflowWordAt_sub_four X s i h4]
  · rfl

/-- **The fault answer to a long reply** -- `performFaultAnswer` with each reply
word read by `faultReplyWordLong`. -/
@[noinline] def performFaultAnswerLong (X : SystemState) (c : SeLe4n.ThreadId) (kind label : Nat)
    (ip sp lr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64) (s : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (len : Nat) : SystemState :=
  if kind == 1 || kind == 2 then
    applyFaultRestart X c
      { pc := ip, sp := sp, lr := lr, x0 := x0, x1 := x1, x2 := x2, x3 := x3,
        x4 := x4, x5 := x5, x6 := x6, x7 := x7 }
  else if label != 0 then faultAbandonOnCore X c (faultAbandonCore X c)
  else if kind == 3 then
    applyFaultRestart X c
      { pc := faultReplyWordLong X s rf len 8 ip,
        sp := faultReplyWordLong X s rf len 9 sp,
        lr := faultReplyWordLong X s rf len 10 lr,
        x0 := faultReplyWordLong X s rf len 0 x0, x1 := faultReplyWordLong X s rf len 1 x1,
        x2 := faultReplyWordLong X s rf len 2 x2, x3 := faultReplyWordLong X s rf len 3 x3,
        x4 := faultReplyWordLong X s rf len 4 x4, x5 := faultReplyWordLong X s rf len 5 x5,
        x6 := faultReplyWordLong X s rf len 6 x6, x7 := faultReplyWordLong X s rf len 7 x7 }
  else if kind == 4 then
    applyFaultRestart X c
      { pc := faultReplyWordLong X s rf len 0 ip, sp := faultReplyWordLong X s rf len 1 sp,
        lr := lr, x0 := x0, x1 := x1, x2 := x2, x3 := x3,
        x4 := x4, x5 := x5, x6 := x6, x7 := x7 }
  else
    -- WS-SX SX69.1: the timeout reply, as `performFaultAnswer`'s.
    applyFaultRestart X c
      { pc := faultReplyWordLong X s rf len 0 ip, sp := faultReplyWordLong X s rf len 1 sp,
        lr := lr,
        x0 := faultReplyWordLong X s rf len 3 x0, x1 := faultReplyWordLong X s rf len 4 x1,
        x2 := faultReplyWordLong X s rf len 5 x2, x3 := faultReplyWordLong X s rf len 6 x3,
        x4 := faultReplyWordLong X s rf len 7 x4, x5 := faultReplyWordLong X s rf len 8 x5,
        x6 := faultReplyWordLong X s rf len 9 x6, x7 := faultReplyWordLong X s rf len 10 x7 }

/-- **The long fault answer read from words is the decoded one**: for a caller
`ct` carrying fault `tf`, and a reply whose words, past the faulted thread's
own, are `faultReplyWordLong`'s (`hR`), applying the decoded outcome is
`performFaultAnswerLong` of the caller's fault words and the reply's label. -/
theorem faultReplyApplyOnCore_decode_eq_performFaultAnswerLong (X : SystemState)
    (c : SeLe4n.ThreadId) (ct : TCB) (tf : ThreadFault) (hPF : ct.pendingFault = some tf)
    (mi : MessageInfo) (regs : Array SeLe4n.RegValue) (s : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (len : Nat)
    (hR : ∀ i fb, Architecture.replyWordOr mi regs i fb = faultReplyWordLong X s rf len i fb) :
    faultReplyApplyOnCore X c (Architecture.decodeFaultReply tf.fault tf.context mi regs) =
      performFaultAnswerLong X c ct.faultKind mi.label ct.faultIp ct.faultSp ct.faultLr
        ct.faultX0 ct.faultX1 ct.faultX2 ct.faultX3 ct.faultX4 ct.faultX5 ct.faultX6
        ct.faultX7 s rf len := by
  obtain ⟨f, ctx⟩ := tf
  have hC : ctx = ct.faultWords.context := ThreadFaultWords.decode_context hPF
  subst hC
  simp only [TCB.pendingFault, ThreadFaultWords.decode, ThreadFaultWords.fault?] at hPF
  unfold performFaultAnswerLong
  rcases hk : ct.faultKind with _ | _ | _ | _ | _ | k
  · simp only [TCB.faultWords, hk] at hPF; cases hPF
  · simp only [TCB.faultWords, hk] at hPF
    cases hPF
    rfl
  · simp only [TCB.faultWords, hk] at hPF
    cases hPF
    rfl
  · simp only [TCB.faultWords, hk] at hPF
    cases hPF
    by_cases hl : mi.label = 0
    · simp only [Architecture.decodeFaultReply, hl, ne_eq, not_true_eq_false, ↓reduceIte, hR,
        faultReplyApplyOnCore, Architecture.faultRestartFrameOfContext, ThreadFaultWords.context,
        FaultContext.gprAt]
      rfl
    · simp only [Architecture.decodeFaultReply, hl, ne_eq, not_false_eq_true, ↓reduceIte,
        faultReplyApplyOnCore]
      simp [hl]
  · simp only [TCB.faultWords, hk] at hPF
    cases hPF
    by_cases hl : mi.label = 0
    · simp only [Architecture.decodeFaultReply, hl, ne_eq, not_true_eq_false, ↓reduceIte, hR,
        faultReplyApplyOnCore, Architecture.faultRestartFrameOfContext, ThreadFaultWords.context,
        FaultContext.gprAt]
      simp
    · simp only [Architecture.decodeFaultReply, hl, ne_eq, not_false_eq_true, ↓reduceIte,
        faultReplyApplyOnCore]
      simp [hl]
  · simp only [TCB.faultWords, hk] at hPF
    cases hPF
    by_cases hl : mi.label = 0
    · simp only [Architecture.decodeFaultReply, hl, ne_eq, not_true_eq_false, ↓reduceIte, hR,
        faultReplyApplyOnCore, Architecture.faultRestartFrameOfContext, ThreadFaultWords.context,
        FaultContext.gprAt]
      simp
    · simp only [Architecture.decodeFaultReply, hl, ne_eq, not_false_eq_true, ↓reduceIte,
        faultReplyApplyOnCore]
      simp [hl]

/-! ## The long reply's words -/

theorem overflowRegsFrom_getElem? (S : SystemState) (s : SeLe4n.ThreadId) (i n j : Nat) :
    (overflowRegsFrom S s i n)[j]? =
      if j < n then some (⟨overflowWordAt S s (i + j)⟩ : SeLe4n.RegValue) else none := by
  rw [overflowRegsFrom_eq_map, List.getElem?_map]
  by_cases h : j < n
  · rw [ite_eq_left h]
    simp [h]
  · rw [List.getElem?_eq_none (by simp only [List.length_range']; omega), ite_eq_right h]
    rfl

/-- Word `i` of a long reply's words (`longSendMessage`'s registers) is the replier's inline
register below four and its overflow slot `i - 4` past them. -/
theorem wordAt_longSendRegs (S : SystemState) (s : SeLe4n.ThreadId) (rf : SeLe4n.RegisterFile)
    (len i : Nat) (hi : i < len) :
    Architecture.wordAt (Architecture.regMessageRegs SeLe4n.arm64DefaultLayout rf ++
      (overflowRegsFrom S s 0 (len - 4)).toArray) i =
      if i < 4 then Architecture.regLayoutWord SeLe4n.arm64DefaultLayout rf i
      else overflowWordAt S s (i - 4) := by
  have hSz : (Architecture.regMessageRegs SeLe4n.arm64DefaultLayout rf).size = 4 := by
    simp only [Architecture.regMessageRegs, Array.size_map]; rfl
  split
  · next h4 =>
    rw [← wordAt_regMessageRegs SeLe4n.arm64DefaultLayout rf i]
    unfold Architecture.wordAt
    rw [Array.getElem?_append_left (by omega)]
  · next h4 =>
    unfold Architecture.wordAt
    rw [Array.getElem?_append_right (by omega), hSz, List.getElem?_toArray,
      overflowRegsFrom_getElem?, ite_eq_left (by omega)]
    simp only [Option.map_some, Option.getD_some, Architecture.wordOf, Nat.zero_add]

/-- Within a long reply of `len` words, more than four, its reply words are
`faultReplyWordLong`'s on any state `X` reading the replier's buffer as `S`
does. -/
theorem replyWordOr_longSendRegs (S X : SystemState) (s : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (len extraCaps label : Nat) (hLen : 4 ≤ len)
    (hW : ipcWordReadsAgree X S) (i : Nat) (fb : UInt64) :
    Architecture.replyWordOr { length := len, extraCaps := extraCaps, label := label }
        (Architecture.regMessageRegs SeLe4n.arm64DefaultLayout rf ++
          (overflowRegsFrom S s 0 (len - 4)).toArray) i fb =
      faultReplyWordLong X s rf len i fb := by
  have hSz : (Architecture.regMessageRegs SeLe4n.arm64DefaultLayout rf ++
      (overflowRegsFrom S s 0 (len - 4)).toArray).size = len := by
    simp only [Array.size_append, Architecture.regMessageRegs, Array.size_map,
      List.size_toArray, overflowRegsFrom_length]
    have : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
    omega
  unfold Architecture.replyWordOr faultReplyWordLong
  simp only [hSz, Nat.min_self]
  split
  · next hi => rw [wordAt_longSendRegs S s rf len i hi, hW.overflowWordAt]
  · rfl

/-- The same for a long reply-receive's words (`longReplyRecvRegs`), the
reply's length the words it holds. -/
theorem replyWordOr_longReplyRecvRegs (S X : SystemState) (s : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (len label : Nat) (hLen : 4 ≤ len)
    (hW : ipcWordReadsAgree X S) (i : Nat) (fb : UInt64) :
    Architecture.replyWordOr
        { length := (longReplyRecvRegs rf S s len).size, extraCaps := 0, label := label }
        (longReplyRecvRegs rf S s len) i fb = faultReplyWordLong X s rf len i fb := by
  rw [longReplyRecvRegs_size rf S s len hLen]
  exact replyWordOr_longSendRegs S X s rf len 0 label hLen hW i fb

/-- The fault reply's writes keep every buffer read. -/
theorem ipcBufferReadsAgree_storeFaultReplyLeg (st : SystemState)
    (c : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) :
    ipcBufferReadsAgree (storeFaultReplyLeg st c rid) st := by
  rw [storeFaultReplyLeg_eq, storeReplyLeg_eq_hold _ _ _ _]
  exact (ipcBufferReadsAgree_mapTcbInPlace _ c (holdMessage IpcMessage.empty)
    (fun _ => ⟨rfl, rfl⟩)).trans (ipcBufferReadsAgree_storeReplyLegReady st c rid)

/-! ## The long fault reply -/

end SeLe4n.Kernel
