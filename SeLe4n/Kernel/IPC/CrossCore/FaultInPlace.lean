-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n - A Lean Microkernel
  Copyright (C) 2026 Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.CrossCore.Fault
import SeLe4n.Kernel.IPC.CrossCore.DeliveredInPlace
import SeLe4n.Kernel.IPC.CrossCore.EndpointCallInPlace
import SeLe4n.Kernel.IPC.CrossCore.CallNoReplyInPlace
import SeLe4n.Kernel.IPC.CrossCore.EndpointCallDonatingInPlace
import SeLe4n.Kernel.IPC.CrossCore.ReplyLegFrame

/-!
# Fault delivery, carried as words

WS-ZA ZA6.31.  seL4's `handleFault` writes the fault into the faulting TCB
(`tcbFault`, two words) and sends it to the handler in the message registers
(`sendFaultIPC`).  The specification here (`faultDeliverOnCoreChecked`) is
handed the fault and its context as records, and its handler lookup builds a
target record; this module is the same delivery handed **words**: the fault's
own words (`ThreadFaultWords`'s kind, flag, two words and lookup failure) and
its context's twelve, as scalars, with the handler resolved in continuation
form (`resolveFaultHandlerK`), so no fault, context, target or result record
is built.  Each form is proven equal to the specification it stands for
(`faultDeliverCheckedWords_eq`).
-/

namespace SeLe4n.Kernel

open SeLe4n
open SeLe4n.Model
open SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency

section IpcStateCarried


theorem ipcStateCarried_refl (s : SystemState) : ipcStateCarried s s :=
  fun _ x hx => ⟨x, hx, rfl⟩

theorem ipcStateCarried_modifyObject (s : SystemState) (k : SeLe4n.ObjId)
    (F : KernelObject → KernelObject)
    (hF : ∀ t, F (.tcb t) = .tcb t) : ipcStateCarried s (s.modifyObject k F) := by
  intro t x hx
  refine ⟨x, (SystemState.getTcb?_eq_some_iff _ _ _).mpr ?_, rfl⟩
  have hx' := (SystemState.getTcb?_eq_some_iff _ _ _).mp hx
  by_cases e : t.toObjId = k
  · rw [← e, objects_modifyObject_self _ _ _, hx']
    simp only [Option.map_some, hF]
  · rw [objects_modifyObject_ne _ _ _ _ e]; exact hx'

theorem ipcStateCarried_updateSchedContext (s : SystemState) (scId : SeLe4n.SchedContextId)
    (f : SchedContext → SchedContext) :
    ipcStateCarried s (s.updateSchedContext scId f) := by
  rw [SystemState.updateSchedContext_eq_impl]
  unfold SystemState.updateSchedContextImpl
  split
  · exact ipcStateCarried_modifyObject _ _ _ (fun _ => rfl)
  · exact ipcStateCarried_refl s

theorem ipcStateCarried_updateTcb (s : SystemState) (t : SeLe4n.ThreadId) (g : TCB → TCB)
    (hg : ∀ x, (g x).ipcState = x.ipcState) :
    ipcStateCarried s (s.updateTcb t g) := by
  rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _]
  exact ipcStateCarried_mapTcbInPlace _ _ _ hg

/-- The donation's scheduler marks write no object. -/
theorem ipcStateCarried_donationMarks (X : SystemState) (c srv : SeLe4n.ThreadId)
    (ce se : Bool) (cp sp : SeLe4n.Priority)
    (cdom sdom : SeLe4n.DomainId) :
    ipcStateCarried X (markKeyChangeParts (markCandidacyGainFor (markKeyChangeParts
      (markCandidacyGainFor X c ce) c cp cdom) srv se) srv sp sdom) :=
  ipcStateCarried_of_objects_eq (by
    rw [markKeyChangeParts_objects, markCandidacyGainFor_objects, markKeyChangeParts_objects,
      markCandidacyGainFor_objects])

/-- **The in-place donation moves no thread's IPC state**: it rewrites
bindings, the context and the reply frames, and marks the scheduler. -/
theorem donateSchedContextInPlace_ipcStateCarried (st : SystemState)
    (client server : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId) :
    ipcStateCarried st (donateSchedContextInPlace st client server scId) := by
  unfold donateSchedContextInPlace
  split
  · exact ipcStateCarried_refl st
  split
  · exact ipcStateCarried_refl st
  rename_i donor _
  dsimp only
  by_cases hk : donor.replyObjectCode = 0
  · rw [ite_eq_left hk]; exact ipcStateCarried_refl st
  rw [ite_eq_right hk]
  split
  · exact ipcStateCarried_refl st
  split
  · exact ipcStateCarried_refl st
  refine ipcStateCarried.trans ?_ (ipcStateCarried_donationMarks _ _ _ _ _ _ _ _ _)
  refine ipcStateCarried.trans (ipcStateCarried.trans ?_
    (ipcStateCarried_updateTcb _ client _ ?_))
    (ipcStateCarried_updateTcb _ server _ ?_)
  · split
    · exact (ipcStateCarried_updateSchedContext _ _ _).trans
        (ipcStateCarried_modifyObject _ _ _
          (fun _ => rfl))
    · exact ((ipcStateCarried_updateSchedContext _ _ _).trans
        (ipcStateCarried_modifyObject _ _ _
          (fun _ => rfl))).trans
        (ipcStateCarried_modifyObject _ _ _ (fun _ => rfl))
  all_goals (intro _; rfl)

end IpcStateCarried

/-- Thread `r` is present in `X` and its IPC state satisfies `P`. -/
def ipcStateHolds (X : SystemState) (r : SeLe4n.ThreadId) (P : ThreadIpcState → Prop) : Prop :=
  ∃ t, X.getTcb? r = some t ∧ P t.ipcState

/-- A thread whose IPC state holds `P` has it in every record the state reads
for it. -/
theorem ipcStateHolds.forall {X : SystemState} {r : SeLe4n.ThreadId}
    {P : ThreadIpcState → Prop} (h : ipcStateHolds X r P) :
    ∀ t, X.getTcb? r = some t → P t.ipcState := fun t ht => by
  obtain ⟨x, hx, hp⟩ := h
  rw [hx] at ht; cases ht; exact hp

theorem ipcStateHolds.of_carried {s s' : SystemState} {r : SeLe4n.ThreadId}
    {P : ThreadIpcState → Prop} (h : ipcStateCarried s s') (hP : ipcStateHolds s r P) :
    ipcStateHolds s' r P := by
  obtain ⟨t, ht, hp⟩ := hP
  obtain ⟨t', ht', e⟩ := h r t ht
  exact ⟨t', ht', e ▸ hp⟩

theorem ipcStateHolds.updateTcb_ne {s : SystemState} {r t : SeLe4n.ThreadId}
    {P : ThreadIpcState → Prop} (g : TCB → TCB)
    (hNe : t ≠ r) (hP : ipcStateHolds s r P) : ipcStateHolds (s.updateTcb t g) r P := by
  rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _]
  obtain ⟨x, hx, hp⟩ := hP
  refine ⟨x, ?_, hp⟩
  rw [SystemState.mapTcbInPlace_getTcb?_ne _ _ _ _
    (fun e => hNe (SeLe4n.ThreadId.toObjId_injective _ _ e))]
  exact hx

theorem ipcStateHolds_updateTcb_self {s : SystemState} {r : SeLe4n.ThreadId} {x : TCB}
    {P : ThreadIpcState → Prop} (g : TCB → TCB)
    (hx : s.getTcb? r = some x) (hg : P (g x).ipcState) :
    ipcStateHolds (s.updateTcb r g) r P := by
  rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _]
  exact ⟨g x, by rw [SystemState.mapTcbInPlace_getTcb?_self, hx]; rfl, hg⟩

/-- The replenishment migration writes no thread. -/
theorem ipcStateCarried_migrateSchedContextReplenishment (s : SystemState)
    (scId : SeLe4n.SchedContextId) (a b : CoreId) :
    ipcStateCarried s (migrateSchedContextReplenishment s scId a b) := fun t x hx =>
  ⟨x, by rw [(migrateSchedContextReplenishment_agree s scId a b).getTcb? t]; exact hx, rfl⟩

-- ============================================================================
-- §1  The handler lookup, in continuation form
-- ============================================================================

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **`resolveFaultHandler` in continuation form**: the capability in the
thread's fault-handler slot, the refusal to `onErr`, the handler's endpoint and
capability to `onOk`, so a caller that matches the result at once builds no
target and no `Except` (`resolveFaultHandlerK_eq`).  Every gate is the
specification's: a filled fault-handler slot holding a capability with send and
a grant right, naming an endpoint. -/
@[inline] def resolveFaultHandlerK {α : Type} (st : SystemState) (tid : SeLe4n.ThreadId)
    (onErr : Unit → α) (onOk : SeLe4n.ObjId → Capability → α) : α :=
  match st.getTcb? tid with
  | none => onErr ()
  | some tcb =>
    match tcb.faultHandlerCap with
    | none => onErr ()
    | some cap =>
      if faultHandlerCapAuthorized cap then
        match cap.target with
        | .object epId =>
          match st.getEndpoint? epId with
          | some _ => onOk epId cap
          | none => onErr ()
        | _ => onErr ()
      else onErr ()

theorem resolveFaultHandlerK_eq {α : Type} (st : SystemState) (tid : SeLe4n.ThreadId)
    (onErr : Unit → α) (onOk : SeLe4n.ObjId → Capability → α) :
    resolveFaultHandlerK st tid onErr onOk =
      (match resolveFaultHandler st tid with
       | .error _ => onErr ()
       | .ok tgt => onOk tgt.endpoint tgt.cap) := by
  unfold resolveFaultHandlerK resolveFaultHandler
  cases st.getTcb? tid with
  | none => rfl
  | some tcb =>
    simp only
    cases tcb.faultHandlerCap with
    | none => rfl
    | some cap =>
      simp only
      cases faultHandlerCapAuthorized cap
      · rfl
      · simp only [↓reduceIte]
        cases cap.target with
        | object epId =>
          rcases hE : st.getEndpoint? epId with _ | _ <;> simp only [hE]
        | _ => rfl

-- ============================================================================
-- §2  The fault recorded and the delivery, handed words
-- ============================================================================

/-- **The fault recorded as words** (`recordPendingFault` of the record they
encode, `recordPendingFault_eq_words`): the faulting thread's fault fields
written in its own cell, and its message marked as the fault. -/
@[inline] def recordFaultWords (st : SystemState) (tid : SeLe4n.ThreadId)
    (w : ThreadFaultWords) : SystemState :=
  st.updateTcb tid fun tcb => { tcb.withFaultWords w with ipcFaultSend := true }

theorem recordPendingFault_eq_words (st : SystemState) (tid : SeLe4n.ThreadId)
    (tf : ThreadFault) :
    recordPendingFault st tid tf =
      recordFaultWords st tid (ThreadFaultWords.ofFault tf.fault tf.context) := rfl

/-- The words a fault and its context are stored as, field by field. -/
@[inline] def faultWordsOf (k : Nat) (flag : Bool) (w0 w1 : UInt64) (lk : UInt64)
    (ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64) : ThreadFaultWords :=
  { kind := k, flag := flag, word0 := w0, word1 := w1, lookup := lk, ip := ip, sp := sp,
    lr := lr, spsr := spsr, x0 := x0, x1 := x1, x2 := x2, x3 := x3, x4 := x4, x5 := x5,
    x6 := x6, x7 := x7 }

theorem faultWordsOf_fields (w : ThreadFaultWords) :
    faultWordsOf w.kind w.flag w.word0 w.word1 w.lookup w.ip w.sp w.lr w.spsr w.x0 w.x1 w.x2
      w.x3 w.x4 w.x5 w.x6 w.x7 = w := rfl

-- ============================================================================
-- §2a  The delivered fault, written into the handler's registers
-- ============================================================================

/-- **The call rendezvous's delivery is the held message's stage**: the
receiver woken without the message, then the specification's
stage of the message held in the receiver's TCB. -/
theorem stageWokenDelivery_performCallRendezvous_held (st : SystemState)
    (endpointId : SeLe4n.ObjId) (caller r : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (msg : IpcMessage) (core : CoreId)
    (hNe : caller ≠ r) :
    Architecture.stageWokenDelivery
        (performCallRendezvous st endpointId caller r rid msg core) (some r) 0 =
      Architecture.stageDeliveredMessage
        ((storeCallRendezvousReady st endpointId caller r rid core).mapTcbInPlace r (holdMessage msg)) r 0 := by
  unfold performCallRendezvous
  rw [storeCallRendezvous_eq_hold (hNe := hNe), Architecture.stageWokenDelivery_some]

/-- The message length of the fault a kind code names (`faultMessageLength`). -/
@[inline] def faultLengthOfKind (k : Nat) (lk : UInt64) : Nat :=
  match k with
  | 1 => 4
  | 2 => 3 + LookupFault.storedWordCount lk
  | 3 => 13
  | 4 => 5
  | _ => 2

/-- The label of the fault a kind code names (`faultLabel`). -/
@[inline] def faultLabelOfKind : Nat → Nat
  | 1 => FaultLabel.vmFault
  | 2 => FaultLabel.capFault
  | 3 => FaultLabel.unknownSyscall
  | 4 => FaultLabel.userException
  | _ => FaultLabel.timeout

/-- The message-info word a delivered fault's frame carries, `overflow` words
written past the frame.  Out of line, as `regMessageInfoWord`, so the
`MessageInfo` it encodes is never built. -/
@[noinline] noncomputable def faultInfoWord (k : Nat) (lk : UInt64) (overflow : Nat) : UInt64 :=
  (({ length := min (min (faultLengthOfKind k lk) (4 + overflow)) maxMessageRegisters
      extraCaps := 0 % 4
      label := min (faultLabelOfKind k) (errorLabelBase - 1)
      capsUnwrapped := 0 / 4 % 8 } : MessageInfo).encode).toUInt64

/-- `LookupFault.storedWordCount` as a word. -/
@[inline] def storedWordCountW (lk : UInt64) : UInt64 :=
  if LookupFault.storedType lk = 2 then 2 else if LookupFault.storedType lk = 3 then 3
  else if LookupFault.storedType lk = 4 then 4 else 1

/-- `faultLengthOfKind` as a word. -/
@[inline] def faultLengthOfKindW (k : Nat) (lk : UInt64) : UInt64 :=
  match k with
  | 1 => 4
  | 2 => 3 + storedWordCountW lk
  | 3 => 13
  | 4 => 5
  | _ => 2

/-- `faultLabelOfKind` as a word. -/
@[inline] def faultLabelOfKindW : Nat → UInt64
  | 1 => 6
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | _ => 5

/-- `faultInfoWord` on words (`faultInfoWord_eq_word`). -/
@[noinline] def faultInfoWordW (k : Nat) (lk : UInt64) (overflow : Nat) : UInt64 :=
  (if overflow < 9 then min (faultLengthOfKindW k lk) (UInt64.ofNat overflow + 4)
   else faultLengthOfKindW k lk) ||| (faultLabelOfKindW k <<< 12)

theorem faultInfoEncode_eq (len lab : Nat) (h : len < 128) (hl : lab < 8) :
    (({ length := len, extraCaps := 0 % 4, label := lab,
        capsUnwrapped := 0 / 4 % 8 } : MessageInfo).encode).toUInt64 =
      UInt64.ofNat len ||| (UInt64.ofNat lab <<< 12) := by
  apply UInt64.toNat_inj.mp
  simp only [MessageInfo.encode, Nat.zero_mod, Nat.zero_div, Nat.zero_shiftLeft, Nat.or_zero,
    UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', Nat.toUInt64_eq,
    UInt64.reduceToNat, Nat.reduceMod]
  have e0 : len % 2 ^ 64 = len := Nat.mod_eq_of_lt (by omega)
  have e1 : lab % 2 ^ 64 = lab := Nat.mod_eq_of_lt (by omega)
  have e2 : (lab <<< 12) % 2 ^ 64 = lab <<< 12 := Nat.mod_eq_of_lt (by
    rw [Nat.shiftLeft_eq]; omega)
  have hT : (len ||| lab <<< 12) < 2 ^ 64 := by
    apply Nat.or_lt_two_pow
    · omega
    · rw [Nat.shiftLeft_eq]; omega
  rw [e0, e1, e2, Nat.mod_eq_of_lt hT]

theorem faultLengthOfKindW_eq (k : Nat) (lk : UInt64) :
    faultLengthOfKindW k lk = UInt64.ofNat (faultLengthOfKind k lk) ∧
      faultLengthOfKind k lk ≤ 13 := by
  unfold faultLengthOfKindW faultLengthOfKind storedWordCountW
    LookupFault.storedWordCount
  match k with
  | 0 | 1 | 3 | 4 | _ + 5 => exact ⟨rfl, by simp⟩
  | 2 =>
    simp only
    by_cases h2 : LookupFault.storedType lk = 2 <;> by_cases h3 : LookupFault.storedType lk = 3 <;>
      by_cases h4 : LookupFault.storedType lk = 4 <;> simp [h2, h3, h4] <;> rfl

theorem faultLabelOfKindW_eq (k : Nat) :
    faultLabelOfKindW k = UInt64.ofNat (min (faultLabelOfKind k) (errorLabelBase - 1)) ∧
      min (faultLabelOfKind k) (errorLabelBase - 1) < 8 := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => exact ⟨rfl, Nat.lt_of_le_of_lt (Nat.min_le_left _ _)
      (by simp [faultLabelOfKind, FaultLabel.vmFault, FaultLabel.capFault,
        FaultLabel.unknownSyscall, FaultLabel.userException, FaultLabel.timeout])⟩

@[csimp] theorem faultInfoWord_eq_word : @faultInfoWord = @faultInfoWordW := by
  funext k lk o
  obtain ⟨hLW, hL⟩ := faultLengthOfKindW_eq k lk
  obtain ⟨hBW, hB⟩ := faultLabelOfKindW_eq k
  unfold faultInfoWord faultInfoWordW
  rw [faultInfoEncode_eq _ _ (by unfold Model.maxMessageRegisters; omega) hB, hLW, hBW]
  congr 1
  generalize faultLengthOfKind k lk = L at hL ⊢
  apply UInt64.toNat_inj.mp
  have hM : Model.maxMessageRegisters = 120 := rfl
  have hOL : ∀ n : Nat, n < 2 ^ 64 → (UInt64.ofNat n).toNat = n := fun n hn => by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hn
  split
  · rename_i h1
    have hS : (UInt64.ofNat o + 4).toNat = o + 4 := by
      rw [UInt64.toNat_add, hOL o (by omega)]; simp; omega
    rw [UInt64.min_def]
    split
    · rename_i hc
      rw [UInt64.le_iff_toNat_le, hS, hOL L (by omega)] at hc
      rw [hOL _ (by rw [hM]; omega), hOL L (by omega), hM]; omega
    · rename_i hc
      rw [UInt64.le_iff_toNat_le, hS, hOL L (by omega)] at hc
      rw [hOL _ (by rw [hM]; omega), hS, hM]; omega
  · rename_i h1
    rw [hOL _ (by rw [hM]; omega), hOL L (by omega), hM]; omega

/-- The frame's `MR0` for a fault of kind `k`.  Each register word is chosen
out of line, so the frame is a straight run of words and never built. -/
@[noinline] def faultFrameMR0 (k : Nat) (ip x0 w0 : UInt64) : UInt64 :=
  if k == 3 then x0 else if k == 1 || k == 2 || k == 4 then ip else w0

/-- The frame's `MR1` for a fault of kind `k`. -/
@[noinline] def faultFrameMR1 (k : Nat) (w0 w1 x1 sp : UInt64) : UInt64 :=
  if k == 1 || k == 2 then w0 else if k == 3 then x1 else if k == 4 then sp else w1

/-- The frame's `MR2` for a fault of kind `k`. -/
@[noinline] def faultFrameMR2 (k : Nat) (flag : Bool) (x2 spsr : UInt64) : UInt64 :=
  if k == 1 || k == 2 then encodeFlag flag else if k == 3 then x2 else if k == 4 then spsr
  else 0

/-- The frame's `MR3` for a fault of kind `k`. -/
@[noinline] def faultFrameMR3 (k : Nat) (w0 w1 : UInt64) (lk : UInt64) (x3 : UInt64) :
    UInt64 :=
  if k == 1 then w1
  else if k == 2 then LookupFault.storedMessageWord lk w1 0
  else if k == 3 then x3 else if k == 4 then w0 else 0

/-- **The frame a delivered fault writes**, word by word from the fault's words
(`encodeFault`'s layout: `MR0`-`MR3` in `x2`-`x5`), the badge in `x0`
(`faultFrameW_eq`). -/
@[inline] def faultFrameW (k : Nat) (flag : Bool) (w0 w1 : UInt64) (lk : UInt64)
    (ip sp spsr x0 x1 x2 x3 : UInt64) (overflow : Nat) (badgeWord : SeLe4n.Badge)
    (badged : Bool) : SyscallReturnFrame :=
  { x0 := badgeWordIf badgeWord badged
    x1 := faultInfoWord k lk overflow
    x2 := faultFrameMR0 k ip x0 w0
    x3 := faultFrameMR1 k w0 w1 x1 sp
    x4 := faultFrameMR2 k flag x2 spsr
    x5 := faultFrameMR3 k w0 w1 lk x3 }

/-- **A capability fault's frame is its message's**, for any two stored
lookup-failure words: the fault they decode to (`LookupFault.ofStored`). -/
theorem faultFrameW_capFault (flag : Bool) (w0 g lk : UInt64) (ctx : FaultContext)
    (overflow : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool) :
    faultFrameW 2 flag w0 g lk ctx.faultIP ctx.sp ctx.spsr ctx.x0 ctx.x1 ctx.x2 ctx.x3
        overflow badgeWord badged =
      Architecture.returnFrameOfMessage
        (faultMessage (.capFault w0 flag (LookupFault.ofStored lk g)) ctx
          (SeLe4n.Badge.opt badgeWord badged)) 0 overflow := by
  have hB : badgeWordIf badgeWord badged =
      ((SeLe4n.Badge.opt badgeWord badged).map SeLe4n.Badge.word).getD 0 := by
    rw [← badgeWordOrZero_opt]; rfl
  have hW : LookupFault.storedMessageWord lk g 0 = (LookupFault.ofStored lk g).word 0 :=
    (LookupFault.word_ofStored lk g 0).symm
  have hC : LookupFault.storedWordCount lk = (LookupFault.ofStored lk g).wordCount :=
    (LookupFault.wordCount_ofStored lk g).symm
  simp only [faultFrameW, faultFrameMR3, faultInfoWord, faultLengthOfKind, hW, hC]
  generalize LookupFault.ofStored lk g = lf
  cases lf <;>
    simp only [faultFrameMR0, faultFrameMR1, faultFrameMR2, 
      Architecture.returnFrameOfMessage, faultMessage, encodeFault, hB,
      Architecture.returnMessageInfo, faultLabelOfKind,
      faultMessageLength, faultLabel, regOf,
      List.size_toArray, List.length_cons, List.length_nil,
      List.getElem?_toArray, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.map_some, Option.getD_some, Nat.toUInt64_eq] <;> simp only [Nat.reduceBEq, Bool.or_true,
        Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- **The fault's frame is its message's.** -/
theorem faultFrameW_eq (f : Fault) (ctx : FaultContext) (overflow : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) :
    faultFrameW (ThreadFaultWords.ofFault f {}).kind (ThreadFaultWords.ofFault f {}).flag
        (ThreadFaultWords.ofFault f {}).word0 (ThreadFaultWords.ofFault f {}).word1
        (ThreadFaultWords.ofFault f {}).lookup ctx.faultIP ctx.sp ctx.spsr ctx.x0 ctx.x1 ctx.x2
        ctx.x3 overflow badgeWord badged =
      Architecture.returnFrameOfMessage
        (faultMessage f ctx (SeLe4n.Badge.opt badgeWord badged)) 0 overflow := by
  have hB : badgeWordIf badgeWord badged =
      ((SeLe4n.Badge.opt badgeWord badged).map SeLe4n.Badge.word).getD 0 := by
    rw [← badgeWordOrZero_opt]; rfl
  cases f with
  | capFault a r lf =>
    have h := faultFrameW_capFault r a lf.guardWord lf.storedWord ctx overflow badgeWord badged
    rw [LookupFault.ofStored_stored] at h
    exact h
  | _ =>
      simp only [faultFrameW, faultFrameMR0, faultFrameMR1, faultFrameMR2, faultFrameMR3,
        Architecture.returnFrameOfMessage, faultMessage, encodeFault, hB,
        faultInfoWord, Architecture.returnMessageInfo, faultLengthOfKind, faultLabelOfKind,
        faultMessageLength, faultLabel, ThreadFaultWords.ofFault, Fault.kindCode, regOf,
        FaultContext.gprAt, List.size_toArray, List.length_cons, List.length_nil,
        List.getElem?_toArray, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.map_some, Option.getD_some, Nat.toUInt64_eq] <;> simp only [Nat.reduceBEq, Bool.or_false, 
          Bool.false_eq_true, ↓reduceIte] <;> rfl

-- ============================================================================
-- §2b  The words past the fourth, written into the handler's IPC buffer
-- ============================================================================

theorem getFrame?_mapTcbInPlace (X : SystemState) (r : SeLe4n.ThreadId) (g : TCB → TCB)
    (id : SeLe4n.ObjId) : (X.mapTcbInPlace r g).getFrame? id = X.getFrame? id := by
  unfold SystemState.getFrame?
  rw [SystemState.objects_mapTcbInPlace]
  by_cases h : (r.toObjId == id) = true
  · rw [ite_eq_left h]
    cases X.objects[id]? with
    | none => rfl
    | some o => cases o <;> rfl
  · rw [ite_eq_right h]

/-- **A slot's address is the thread's space's, not its registers'**: a TCB
write that keeps the thread's buffer slot and IPC buffer resolves every slot
where it was. -/
theorem ipcBufferSlotPAddr?_mapTcbInPlace (X : SystemState) (r : SeLe4n.ThreadId)
    (g : TCB → TCB) (t t' : TCB) (idx : Nat) (needWrite : Bool)
    (hV : t'.ipcBufferCap = t.ipcBufferCap) (hB : t'.ipcBuffer = t.ipcBuffer) :
    Architecture.IpcBufferRead.ipcBufferSlotPAddr? (X.mapTcbInPlace r g) t' idx needWrite =
      Architecture.IpcBufferRead.ipcBufferSlotPAddr? X t idx needWrite := by
  unfold Architecture.IpcBufferRead.ipcBufferSlotPAddr? Architecture.IpcBufferRead.lookupIPCBuffer
  rw [hV, hB, Architecture.IpcBufferRead.bufferFrameBase?_congr (getFrame?_mapTcbInPlace X r g)]

/-- …so a delivery's overflow writes are where they were. -/
theorem overflowDeliveryWrites_mapTcbInPlace (X : SystemState) (r : SeLe4n.ThreadId)
    (g : TCB → TCB) (t t' : TCB) (hV : t'.ipcBufferCap = t.ipcBufferCap)
    (hB : t'.ipcBuffer = t.ipcBuffer) :
    ∀ (ws : List SeLe4n.RegValue) (i : Nat),
      Architecture.overflowDeliveryWrites (X.mapTcbInPlace r g) t' ws i =
        Architecture.overflowDeliveryWrites X t ws i
  | [], _ => rfl
  | w :: rest, i => by
    unfold Architecture.overflowDeliveryWrites
    rw [ipcBufferSlotPAddr?_mapTcbInPlace X r g t t' i true hV hB]
    split
    · rw [overflowDeliveryWrites_mapTcbInPlace X r g t t' hV hB rest (i + 1)]
    · rfl

theorem recordPhysicalWrites_cons (S : SystemState) (w : Architecture.PhysicalWrite)
    (ws : List Architecture.PhysicalWrite) :
    Architecture.recordPhysicalWrites S (w :: ws) =
      Architecture.recordPhysicalWrites (S.recordPhysicalWrite w) ws := by
  cases ws <;> rfl

/-- **Staging a held message is writing its frame and its words past the
fourth** (`stageDeliveredMessage_holdMessage` for a message of any length): a
ready thread holding a message stages the frame
whose length counts the overflow words its IPC buffer takes, then those words,
resolved against the thread as it was before the message was held. -/
theorem stageDeliveredMessage_holdMessage_overflow (X : SystemState) (r : SeLe4n.ThreadId)
    (msg : IpcMessage) (ws : List SeLe4n.RegValue) (capInfo : Nat)
    (hTail : msg.registers.toList.drop 4 = ws) :
    Architecture.stageDeliveredMessage (X.mapTcbInPlace r (holdMessage msg)) r capInfo =
      match X.getTcb? r with
      | some t =>
        if t.ipcState = .ready then
          Architecture.recordPhysicalWrites
            (X.mapTcbInPlace r (withFrameWords
              (Architecture.returnFrameOfMessage msg capInfo
                (Architecture.overflowDeliveryWrites X t ws 0).length).x0
              (Architecture.returnFrameOfMessage msg capInfo
                (Architecture.overflowDeliveryWrites X t ws 0).length).x1
              (Architecture.returnFrameOfMessage msg capInfo
                (Architecture.overflowDeliveryWrites X t ws 0).length).x2
              (Architecture.returnFrameOfMessage msg capInfo
                (Architecture.overflowDeliveryWrites X t ws 0).length).x3
              (Architecture.returnFrameOfMessage msg capInfo
                (Architecture.overflowDeliveryWrites X t ws 0).length).x4
              (Architecture.returnFrameOfMessage msg capInfo
                (Architecture.overflowDeliveryWrites X t ws 0).length).x5))
            (Architecture.overflowDeliveryWrites X t ws 0)
        else X.mapTcbInPlace r (holdMessage msg)
      | none => X := by
  unfold Architecture.stageDeliveredMessage
  rw [SystemState.getTcb?_mapTcbInPlace, ite_eq_left rfl]
  cases hT : X.getTcb? r with
  | none => exact mapTcbInPlace_eq_self_of_getTcb?_none X r _ hT
  | some t =>
    simp only [Option.map_some, TCB.withMessageSlots_ipcState, TCB.withMessageSlots_pendingMessage]
    by_cases hReady : t.ipcState = .ready
    · simp only [hReady, ↓reduceIte]
      have hW : Architecture.messageOverflowWrites (X.mapTcbInPlace r (holdMessage msg))
          (holdMessage msg t) msg = Architecture.overflowDeliveryWrites X t ws 0 := by
        unfold Architecture.messageOverflowWrites
        rw [hTail]
        exact overflowDeliveryWrites_mapTcbInPlace X r _ t (holdMessage msg t) rfl rfl ws 0
      rw [hW]
      unfold Architecture.writeDeliveredFrameToTcb
      rw [SystemState.updateTcb_eq_mapTcbInPlace (X.mapTcbInPlace r (holdMessage msg)) _ _,
        SystemState.mapTcbInPlace_mapTcbInPlace]
      rfl
    · simp only [hReady, ↓reduceIte]

/-- The address of overflow slot `i` of thread `r`'s IPC buffer, writable, read
off the thread where it stands (`ipcBufferSlotPAddr?`); `none` for a key that
holds no thread. -/
@[inline] def overflowSlotOf (S : SystemState) (r : SeLe4n.ThreadId) (i : Nat) : Option PAddr :=
  match S.getTcb? r with
  | some t => Architecture.IpcBufferRead.ipcBufferSlotPAddr? S t i true
  | none => none

/-- How many of the `n` overflow slots from `i` on resolve, up to the first
that does not: the length of the prefix a delivery writes
(`overflowDeliveryWrites`). -/
noncomputable def overflowSlotsFrom (S : SystemState) (r : SeLe4n.ThreadId) : Nat → Nat → Nat
  | _, 0 => 0
  | i, n + 1 =>
    match overflowSlotOf S r i with
    | some _ => overflowSlotsFrom S r (i + 1) n + 1
    | none => 0

/-- No overflow slot at or past `maxOverflowSlots` resolves. -/
theorem overflowSlotOf_past (S : SystemState) (r : SeLe4n.ThreadId) (j : Nat)
    (h : 116 ≤ j) : overflowSlotOf S r j = none := by
  unfold overflowSlotOf
  split
  · unfold Architecture.IpcBufferRead.ipcBufferSlotPAddr?
    rw [ite_eq_right (show ¬ j < Architecture.IpcBufferRead.maxOverflowSlots by
      unfold Architecture.IpcBufferRead.maxOverflowSlots maxMessageRegisters; omega)]
  · rfl

/-- The count reads no slot past the last: only the slots below
`maxOverflowSlots` count. -/
theorem overflowSlotsFrom_clamp (S : SystemState) (r : SeLe4n.ThreadId) :
    ∀ (n i : Nat), overflowSlotsFrom S r i n = overflowSlotsFrom S r i (min n (116 - i))
  | 0, _ => by simp only [Nat.zero_min]
  | n + 1, i => by
    by_cases hi : 116 ≤ i
    · rw [show 116 - i = 0 by omega, Nat.min_zero]
      simp only [overflowSlotsFrom, overflowSlotOf_past S r i hi]
    · rw [show min (n + 1) (116 - i) = min n (116 - (i + 1)) + 1 by omega]
      simp only [overflowSlotsFrom]
      rw [← overflowSlotsFrom_clamp S r n (i + 1)]

/-- `overflowSlotsFrom` on byte counters: the slot index `i`, the slots left
`fuel` and the count so far `acc`, so no step adds a number.  Its bounds keep
every counter below a byte's range (`overflowSlotsCount_toNat`). -/
def overflowSlotsCount (S : SystemState) (r : SeLe4n.ThreadId) (i fuel acc : UInt8) : UInt8 :=
  if _h : fuel = 0 then acc else
  match overflowSlotOf S r i.toNat with
  | some _ => overflowSlotsCount S r (i + 1) (fuel - 1) (acc + 1)
  | none => acc
  termination_by fuel.toNat
  decreasing_by
    have : fuel.toNat ≠ 0 := fun e => _h (UInt8.toNat_inj.mp e)
    rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simp; omega))]
    simp only [UInt8.reduceToNat]
    omega

theorem overflowSlotsCount_toNat (S : SystemState) (r : SeLe4n.ThreadId) :
    ∀ (m : Nat) (i fuel acc : UInt8), fuel.toNat = m → i.toNat + m < 256 →
      acc.toNat + m < 256 →
      (overflowSlotsCount S r i fuel acc).toNat = acc.toNat + overflowSlotsFrom S r i.toNat m
  | 0, i, fuel, acc, hf, _, _ => by
    have : fuel = 0 := UInt8.toNat_inj.mp hf
    subst this
    rw [overflowSlotsCount]
    simp only [dite_true]
    rfl
  | m + 1, i, fuel, acc, hf, hi, ha => by
    have hne : fuel ≠ 0 := fun e => by subst e; simp at hf
    rw [overflowSlotsCount, dite_eq_right hne]
    simp only [overflowSlotsFrom]
    split
    · have hi1 : (i + 1).toNat = i.toNat + 1 := by
        simp only [UInt8.toNat_add, UInt8.reduceToNat]; omega
      have ha1 : (acc + 1).toNat = acc.toNat + 1 := by
        simp only [UInt8.toNat_add, UInt8.reduceToNat]; omega
      have hf1 : (fuel - 1).toNat = m := by
        rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simp; omega))]
        simp only [UInt8.reduceToNat]; omega
      rw [overflowSlotsCount_toNat S r m (i + 1) (fuel - 1) (acc + 1) hf1 (by omega) (by omega),
        ha1, hi1]
      omega
    · simp

/-- `overflowSlotsFrom` as compiled (`overflowSlotsFrom_eq_count`): past the
last slot nothing counts, and below it the count runs on bytes. -/
def overflowSlotsFromImpl (S : SystemState) (r : SeLe4n.ThreadId) (i n : Nat) : Nat :=
  if 116 ≤ i then 0 else
    (overflowSlotsCount S r (UInt8.ofNat i) (UInt8.ofNat (min n 116)) 0).toNat

@[csimp] theorem overflowSlotsFrom_eq_count : @overflowSlotsFrom = @overflowSlotsFromImpl := by
  funext S r i n
  unfold overflowSlotsFromImpl
  split
  · rename_i hi
    rw [overflowSlotsFrom_clamp, show 116 - i = 0 by omega, Nat.min_zero]
    rfl
  · rename_i hi
    have hI : (UInt8.ofNat i).toNat = i := by simp only [UInt8.toNat_ofNat']; omega
    have hN : (UInt8.ofNat (min n 116)).toNat = min n 116 := by
      simp only [UInt8.toNat_ofNat']; omega
    rw [overflowSlotsCount_toNat S r (min n 116) _ _ 0 hN (by omega) (by simp; omega), hI,
      overflowSlotsFrom_clamp S r n i, overflowSlotsFrom_clamp S r (min n 116) i]
    simp only [UInt8.reduceToNat, Nat.zero_add]
    congr 1
    omega

/-- The overflow words a long message of `len` words carries past the four
inline ones, as many as the buffer's slots take: `len - 4`, clamped to
`maxOverflowSlots` (`overflowWordsOf_eq_impl`), which is all a count or copy
over the slots reads (`overflowSlotsFrom_overflowWordsOf`). -/
noncomputable def overflowWordsOf (len : Nat) : Nat := min (len - 4) 116

/-- `overflowWordsOf` as compiled: comparisons, then a byte subtraction. -/
def overflowWordsOfImpl (len : Nat) : Nat :=
  if len ≤ 4 then 0 else if 120 ≤ len then 116 else (UInt8.ofNat len - 4).toNat

@[csimp] theorem overflowWordsOf_eq_impl : @overflowWordsOf = @overflowWordsOfImpl := by
  funext len
  unfold overflowWordsOf overflowWordsOfImpl
  split
  · omega
  · split
    · omega
    · rename_i h1 h2
      rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by
        simp only [UInt8.toNat_ofNat', UInt8.reduceToNat]; omega))]
      simp only [UInt8.toNat_ofNat', UInt8.reduceToNat]
      omega

theorem overflowSlotsFrom_overflowWordsOf (S : SystemState) (r : SeLe4n.ThreadId) (len : Nat) :
    overflowSlotsFrom S r 0 (overflowWordsOf len) = overflowSlotsFrom S r 0 (len - 4) := by
  unfold overflowWordsOf
  rw [overflowSlotsFrom_clamp S r (min (len - 4) 116), overflowSlotsFrom_clamp S r (len - 4)]
  congr 1
  omega

/-- The number of message registers past the fourth a fault of kind `k`
carries (`encodeFault`'s layout): nine for an unknown syscall, one for a user
exception, none for a VM fault or a timeout, and a capability fault's
lookup-failure words past its type word (none to three). -/
@[inline] def faultOverflowLength (k : Nat) (lk : UInt64) : Nat :=
  if k == 1 then 0 else if k == 2 then LookupFault.storedWordCount lk - 1
  else if k == 3 then 9 else if k == 4 then 1 else 0

/-- Overflow word `i` of a fault of kind `k` (`encodeFault`'s `MR4` on): a
capability fault's lookup-failure fields, an unknown syscall's `x4`-`x7`,
restart PC, `SP`, `LR`, `SPSR` and number, a user exception's code. -/
@[noinline] noncomputable def faultOverflowWord (k i : Nat) (w0 w1 lk ip sp lr spsr x4 x5 x6 x7 : UInt64) :
    UInt64 :=
  if k == 2 then LookupFault.storedMessageWord lk w1 (i + 1)
  else if k == 3 then
    match i with
    | 0 => x4 | 1 => x5 | 2 => x6 | 3 => x7 | 4 => ip | 5 => sp | 6 => lr | 7 => spsr
    | _ => w0
  else w1

/-- The overflow registers `faultOverflowWord` names, `n` of them from `i`. -/
noncomputable def faultOverflowRegs (k : Nat) (w0 w1 lk ip sp lr spsr x4 x5 x6 x7 : UInt64) :
    Nat → Nat → List SeLe4n.RegValue
  | _, 0 => []
  | i, n + 1 => regOf (faultOverflowWord k i w0 w1 lk ip sp lr spsr x4 x5 x6 x7) ::
      faultOverflowRegs k w0 w1 lk ip sp lr spsr x4 x5 x6 x7 (i + 1) n

theorem faultOverflowRegs_length (k : Nat) (w0 w1 lk ip sp lr spsr x4 x5 x6 x7 : UInt64) :
    ∀ (i n : Nat), (faultOverflowRegs k w0 w1 lk ip sp lr spsr x4 x5 x6 x7 i n).length = n
  | _, 0 => rfl
  | i, n + 1 => by
    simp only [faultOverflowRegs, List.length_cons,
      faultOverflowRegs_length k w0 w1 lk ip sp lr spsr x4 x5 x6 x7 (i + 1) n]

/-- **The fault's words past the fourth, written in place**: each recorded as a
user-word store at its slot's address, word by word, up to the first slot that
does not resolve (`faultOverflowStore_eq`). -/
noncomputable def faultOverflowStore (S : SystemState) (r : SeLe4n.ThreadId) (k : Nat)
    (w0 w1 lk ip sp lr spsr x4 x5 x6 x7 : UInt64) : Nat → Nat → SystemState
  | _, 0 => S
  | i, n + 1 =>
    match overflowSlotOf S r i with
    | some pa => faultOverflowStore
        (S.recordPhysicalWrite (.storeUserWord pa
          (faultOverflowWord k i w0 w1 lk ip sp lr spsr x4 x5 x6 x7)))
        r k w0 w1 lk ip sp lr spsr x4 x5 x6 x7 (i + 1) n
    | none => S

/-- `LookupFault.storedMessageWord lk g (i + 1)`, the word index on a machine word. -/
@[inline] def storedMessageWordNextW (lk g : UInt64) (i : UInt64) : UInt64 :=
  if i == 0 then LookupFault.storedMessageWord lk g 1
  else if i == 1 then LookupFault.storedMessageWord lk g 2
  else if i == 2 then LookupFault.storedMessageWord lk g 3 else 0

/-- `faultOverflowWord` with its word index on a machine word
(`faultOverflowWordW_eq`). -/
@[noinline] def faultOverflowWordW (k : Nat) (i : UInt64) (w0 w1 lk ip sp lr spsr x4 x5 x6 x7 : UInt64) :
    UInt64 :=
  if k == 2 then storedMessageWordNextW lk w1 i
  else if k == 3 then
    if i == 0 then x4 else if i == 1 then x5 else if i == 2 then x6 else if i == 3 then x7
    else if i == 4 then ip else if i == 5 then sp else if i == 6 then lr
    else if i == 7 then spsr else w0
  else w1

theorem faultOverflowWordW_eq (k : Nat) (i : Nat) (hi : i < 2 ^ 64)
    (w0 w1 lk ip sp lr spsr x4 x5 x6 x7 : UInt64) :
    faultOverflowWordW k (UInt64.ofNat i) w0 w1 lk ip sp lr spsr x4 x5 x6 x7 =
      faultOverflowWord k i w0 w1 lk ip sp lr spsr x4 x5 x6 x7 := by
  have hE : ∀ m : Nat, m < 2 ^ 64 → (UInt64.ofNat i == UInt64.ofNat m) = (i == m) := by
    intro m hm
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_ofNat',
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hm]
  unfold faultOverflowWordW faultOverflowWord storedMessageWordNextW
  have h0 := hE 0 (by decide); have h1 := hE 1 (by decide); have h2 := hE 2 (by decide)
  have h3 := hE 3 (by decide); have h4 := hE 4 (by decide); have h5 := hE 5 (by decide)
  have h6 := hE 6 (by decide); have h7 := hE 7 (by decide)
  simp only [UInt64.reduceOfNat] at h0 h1 h2 h3 h4 h5 h6 h7
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | n + 8 => simp [LookupFault.storedMessageWord]

/-- `overflowSlotOf` with the slot index on a machine word (`overflowSlotOfW_eq`):
the slot's bound and its address are word arithmetic. -/
@[inline] def overflowSlotOfW (S : SystemState) (r : SeLe4n.ThreadId) (i : UInt64) :
    Option PAddr :=
  match S.getTcb? r with
  | some t =>
    if i < IpcBufferRead.maxOverflowSlots.toUInt64 then
      match IpcBufferRead.lookupIPCBuffer true S t with
      | some base =>
        let pa := PAddr.ofWord (base.word + (IpcBufferRead.ipcBufferOverflowBaseWord.toUInt64 + i) * 8)
        if IpcBufferRead.bufferWordAligned pa then some pa else none
      | none => none
    else none
  | none => none

theorem overflowSlotOfW_eq (S : SystemState) (r : SeLe4n.ThreadId) (i : Nat) (hi : i < 2 ^ 64) :
    overflowSlotOfW S r (UInt64.ofNat i) = overflowSlotOf S r i := by
  unfold overflowSlotOfW overflowSlotOf IpcBufferRead.ipcBufferSlotPAddr?
    IpcBufferRead.ipcBufferWordPAddrIn? IpcBufferRead.ipcBufferWordIn?
    IpcBufferRead.ipcBufferWordAt
  have hM : IpcBufferRead.maxOverflowSlots = 116 := by decide
  have hW : IpcBufferRead.ipcBufferWords = 123 := by decide
  have hL : (UInt64.ofNat i < IpcBufferRead.maxOverflowSlots.toUInt64) ↔ i < IpcBufferRead.maxOverflowSlots := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hi, hM]; exact Iff.rfl
  cases S.getTcb? r with
  | none => rfl
  | some t =>
    dsimp only
    by_cases h : i < IpcBufferRead.maxOverflowSlots
    · rw [ite_eq_left (hL.mpr h), ite_eq_left h]
      cases IpcBufferRead.lookupIPCBuffer true S t with
      | none => rfl
      | some base =>
        dsimp only
        have hw : i < IpcBufferRead.ipcBufferWords := by rw [hW]; rw [hM] at h; omega
        simp only [hw, ite_true]
    · rw [ite_eq_right (fun h' => h (hL.mp h')), ite_eq_right h]

/-- `faultOverflowStore` on machine words: the slot index and the count are
words, so a step adds and subtracts no number (`faultOverflowStore_eq_word`). -/
def faultOverflowStoreLoop (S : SystemState) (r : SeLe4n.ThreadId) (k : Nat)
    (w0 w1 lk ip sp lr spsr x4 x5 x6 x7 : UInt64) (i n : UInt64) : SystemState :=
  if n = 0 then S
  else
    match overflowSlotOfW S r i with
    | some pa => faultOverflowStoreLoop
        (S.recordPhysicalWrite (.storeUserWord pa
          (faultOverflowWordW k i w0 w1 lk ip sp lr spsr x4 x5 x6 x7)))
        r k w0 w1 lk ip sp lr spsr x4 x5 x6 x7 (i + 1) (n - 1)
    | none => S
  termination_by n.toNat
  decreasing_by
    have h0 : n.toNat ≠ 0 := fun h => ‹¬ n = 0› (UInt64.toNat_inj.mp (by simp [h]))
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]
    simp; omega

theorem faultOverflowStoreLoop_eq (r : SeLe4n.ThreadId) (k : Nat)
    (w0 w1 lk ip sp lr spsr x4 x5 x6 x7 : UInt64) :
    ∀ (n i : Nat) (S : SystemState), i + n < 2 ^ 64 →
      faultOverflowStoreLoop S r k w0 w1 lk ip sp lr spsr x4 x5 x6 x7
          (UInt64.ofNat i) (UInt64.ofNat n) =
        faultOverflowStore S r k w0 w1 lk ip sp lr spsr x4 x5 x6 x7 i n
  | 0, i, S, _ => by
    unfold faultOverflowStoreLoop faultOverflowStore; rfl
  | n + 1, i, S, h => by
    unfold faultOverflowStoreLoop
    have hn : ¬ UInt64.ofNat (n + 1) = 0 := by
      intro h0; have := congrArg UInt64.toNat h0
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this; simp at this
    rw [ite_eq_right hn, overflowSlotOfW_eq S r i (by omega)]
    unfold faultOverflowStore
    cases overflowSlotOf S r i with
    | none => rfl
    | some pa =>
      dsimp only
      have hi1 : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := by
        apply UInt64.toNat_inj.mp; simp <;> omega
      have hn1 : UInt64.ofNat (n + 1) - 1 = UInt64.ofNat n := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]
        simp; omega
      rw [hi1, hn1, faultOverflowWordW_eq k i (by omega)]
      exact faultOverflowStoreLoop_eq r k w0 w1 lk ip sp lr spsr x4 x5 x6 x7 n (i + 1) _ (by omega)

/-- Past the overflow slots no slot resolves, so the store stops there. -/
theorem faultOverflowStore_past (S : SystemState) (r : SeLe4n.ThreadId) (k : Nat)
    (w0 w1 lk ip sp lr spsr x4 x5 x6 x7 : UInt64) (i n : Nat)
    (hi : IpcBufferRead.maxOverflowSlots ≤ i) :
    faultOverflowStore S r k w0 w1 lk ip sp lr spsr x4 x5 x6 x7 i n = S := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold faultOverflowStore
    have : overflowSlotOf S r i = none := by
      unfold overflowSlotOf IpcBufferRead.ipcBufferSlotPAddr?
      split
      · rw [ite_eq_right (by omega)]
      · rfl
    rw [this]

/-- The store runs at most to the last overflow slot, so a count past the slots
left stops where that count does. -/
theorem faultOverflowStore_clip (r : SeLe4n.ThreadId) (k : Nat)
    (w0 w1 lk ip sp lr spsr x4 x5 x6 x7 : UInt64) :
    ∀ (n i : Nat) (S : SystemState), i ≤ IpcBufferRead.maxOverflowSlots →
      faultOverflowStore S r k w0 w1 lk ip sp lr spsr x4 x5 x6 x7 i n =
        faultOverflowStore S r k w0 w1 lk ip sp lr spsr x4 x5 x6 x7 i
          (min n (IpcBufferRead.maxOverflowSlots - i))
  | 0, i, S, _ => by simp only [Nat.zero_min]
  | n + 1, i, S, hi => by
    by_cases he : i = IpcBufferRead.maxOverflowSlots
    · rw [faultOverflowStore_past (hi := Nat.le_of_eq he.symm),
        faultOverflowStore_past (hi := Nat.le_of_eq he.symm)]
    · have hm : min (n + 1) (IpcBufferRead.maxOverflowSlots - i) =
          min n (IpcBufferRead.maxOverflowSlots - (i + 1)) + 1 := by omega
      rw [hm]
      unfold faultOverflowStore
      cases overflowSlotOf S r i with
      | none => rfl
      | some pa =>
        dsimp only
        exact faultOverflowStore_clip r k w0 w1 lk ip sp lr spsr x4 x5 x6 x7 n (i + 1) _ (by omega)

/-- `faultOverflowStore` as compiled: from a slot below the last, the count
clipped to the slot count, on words (`faultOverflowStoreLoop`). -/
@[inline] def faultOverflowStoreW (S : SystemState) (r : SeLe4n.ThreadId) (k : Nat)
    (w0 w1 lk ip sp lr spsr x4 x5 x6 x7 : UInt64) (i n : Nat) : SystemState :=
  if i < IpcBufferRead.maxOverflowSlots then
    faultOverflowStoreLoop S r k w0 w1 lk ip sp lr spsr x4 x5 x6 x7 (UInt64.ofNat i)
      (UInt64.ofNat (min n IpcBufferRead.maxOverflowSlots))
  else S

@[csimp] theorem faultOverflowStore_eq_word : @faultOverflowStore = @faultOverflowStoreW := by
  funext S r k w0 w1 lk ip sp lr spsr x4 x5 x6 x7 i n
  unfold faultOverflowStoreW
  have hM : IpcBufferRead.maxOverflowSlots = 116 := by decide
  split
  · rename_i hi
    rw [faultOverflowStoreLoop_eq r k w0 w1 lk ip sp lr spsr x4 x5 x6 x7
        (min n IpcBufferRead.maxOverflowSlots) i S (by rw [hM] at hi ⊢; omega),
      faultOverflowStore_clip r k w0 w1 lk ip sp lr spsr x4 x5 x6 x7
        (min n IpcBufferRead.maxOverflowSlots) i S (by omega),
      faultOverflowStore_clip r k w0 w1 lk ip sp lr spsr x4 x5 x6 x7 n i S (by omega)]
    congr 1; omega
  · rename_i hi
    exact faultOverflowStore_past S r k w0 w1 lk ip sp lr spsr x4 x5 x6 x7 i n (by omega)

theorem overflowSlotsFrom_eq (S : SystemState) (r : SeLe4n.ThreadId) (X : SystemState) (t : TCB)
    (hS : ∀ j, overflowSlotOf S r j = Architecture.IpcBufferRead.ipcBufferSlotPAddr? X t j true)
    (ws : List SeLe4n.RegValue) (i : Nat) :
    overflowSlotsFrom S r i ws.length = (Architecture.overflowDeliveryWrites X t ws i).length := by
  induction ws generalizing i with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.length_cons, overflowSlotsFrom, hS]
    unfold Architecture.overflowDeliveryWrites
    split
    · next pa hPa => rw [hPa, ih, List.length_cons]
    · next hPa => rw [hPa]; rfl

theorem faultOverflowStore_eq (r : SeLe4n.ThreadId) (X : SystemState) (t : TCB) (k : Nat)
    (w0 w1 lk ip sp lr spsr x4 x5 x6 x7 : UInt64) :
    ∀ (n i : Nat) (S : SystemState),
      (∀ j, overflowSlotOf S r j = Architecture.IpcBufferRead.ipcBufferSlotPAddr? X t j true) →
      faultOverflowStore S r k w0 w1 lk ip sp lr spsr x4 x5 x6 x7 i n =
        Architecture.recordPhysicalWrites S (Architecture.overflowDeliveryWrites X t
          (faultOverflowRegs k w0 w1 lk ip sp lr spsr x4 x5 x6 x7 i n) i)
  | 0, _, S, _ => (Architecture.recordPhysicalWrites_nil S).symm
  | n + 1, i, S, hS => by
    simp only [faultOverflowStore, faultOverflowRegs, hS]
    unfold Architecture.overflowDeliveryWrites
    split
    · next pa hPa =>
      rw [hPa, recordPhysicalWrites_cons]
      have hReg : (regOf (faultOverflowWord k i w0 w1 lk ip sp lr spsr x4 x5 x6 x7)).word =
          faultOverflowWord k i w0 w1 lk ip sp lr spsr x4 x5 x6 x7 := rfl
      rw [hReg]
      exact faultOverflowStore_eq r X t k w0 w1 lk ip sp lr spsr x4 x5 x6 x7 n (i + 1) _
        (fun j => hS j)
    · next hPa => rw [hPa]; exact (Architecture.recordPhysicalWrites_nil S).symm

/-- A capability fault's registers past the fourth, for any two stored
lookup-failure words, are `faultOverflowRegs`'s: its lookup failure's fields. -/
theorem faultMessage_overflowRegs_capFault (flag : Bool) (w0 g lk : UInt64)
    (ctx : FaultContext) (b : Option SeLe4n.Badge) :
    (faultMessage (.capFault w0 flag (LookupFault.ofStored lk g)) ctx b).registers.toList.drop 4 =
      faultOverflowRegs 2 w0 g lk ctx.faultIP ctx.sp ctx.lr ctx.spsr ctx.x4 ctx.x5 ctx.x6
        ctx.x7 0 (faultOverflowLength 2 lk) := by
  have hW : ∀ i, LookupFault.storedMessageWord lk g i = (LookupFault.ofStored lk g).word i :=
    fun i => (LookupFault.word_ofStored lk g i).symm
  have hC : LookupFault.storedWordCount lk = (LookupFault.ofStored lk g).wordCount :=
    (LookupFault.wordCount_ofStored lk g).symm
  have hO : ∀ i, faultOverflowWord 2 i w0 g lk ctx.faultIP ctx.sp ctx.lr ctx.spsr ctx.x4
      ctx.x5 ctx.x6 ctx.x7 = (LookupFault.ofStored lk g).word (i + 1) := fun i => by
    simp only [faultOverflowWord, Nat.reduceBEq, ↓reduceIte, hW]
  simp only [faultOverflowLength, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hC]
  generalize LookupFault.ofStored lk g = lf at hO ⊢
  cases lf <;> simp only [faultOverflowRegs, hO, LookupFault.wordCount] <;> rfl

/-- A fault message's registers past the fourth are `faultOverflowRegs`'s. -/
theorem faultMessage_overflowRegs (f : Fault) (ctx : FaultContext) (b : Option SeLe4n.Badge) :
    (faultMessage f ctx b).registers.toList.drop 4 =
      faultOverflowRegs (ThreadFaultWords.ofFault f ctx).kind
        (ThreadFaultWords.ofFault f ctx).word0 (ThreadFaultWords.ofFault f ctx).word1
        (ThreadFaultWords.ofFault f ctx).lookup
        ctx.faultIP ctx.sp ctx.lr ctx.spsr ctx.x4 ctx.x5 ctx.x6 ctx.x7 0
        (faultOverflowLength (ThreadFaultWords.ofFault f ctx).kind
          (ThreadFaultWords.ofFault f ctx).lookup) := by
  cases f with
  | capFault a r lf =>
    have h := faultMessage_overflowRegs_capFault r a lf.guardWord lf.storedWord ctx b
    rw [LookupFault.ofStored_stored] at h
    exact h
  | _ => rfl

/-- **A fault's delivery to a woken thread, in place**: the fault's frame
written into the thread's saved registers (`faultFrameW`), its length counting
the words past the fourth the thread's IPC buffer takes, and those words
recorded as user-word stores (`faultOverflowStore`).  Every delivery hands it
a thread its rendezvous has just made ready (`storeCallRendezvousReady_ready_of_tcb`,
`storeReceiveCallReady_ready_of_tcb`), so it asks no readiness and builds no message
(`deliverFaultFrame_eq`).  Each step reads the words it needs before it
writes. -/
@[inline] def deliverFaultFrame (X : SystemState) (r : SeLe4n.ThreadId)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (k : Nat) (flag : Bool) (w0 w1 : UInt64)
    (lk : UInt64) (ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64) : SystemState :=
  match X.getTcb? r with
  | some _ =>
    let n := overflowSlotsFrom X r 0 (faultOverflowLength k lk)
    faultOverflowStore
      (X.mapTcbInPlace r (withFrameWords (badgeWordIf badgeWord badged)
        (faultInfoWord k lk n) (faultFrameMR0 k ip x0 w0) (faultFrameMR1 k w0 w1 x1 sp)
        (faultFrameMR2 k flag x2 spsr) (faultFrameMR3 k w0 w1 lk x3)))
      r k w0 w1 lk ip sp lr spsr x4 x5 x6 x7 0 (faultOverflowLength k lk)
  | none => X

/-- Every kind code from `5` up names a timeout's frame. -/
theorem faultFrameW_of_timeout (k : Nat) (h1 : k ≠ 1) (h2 : k ≠ 2) (h3 : k ≠ 3) (h4 : k ≠ 4)
    (flag : Bool) (w0 w1 : UInt64) (lk : UInt64) (ip sp spsr x0 x1 x2 x3 : UInt64)
    (overflow : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool) :
    faultFrameW k flag w0 w1 lk ip sp spsr x0 x1 x2 x3 overflow badgeWord badged =
      faultFrameW 5 flag w0 w1 lk ip sp spsr x0 x1 x2 x3 overflow badgeWord badged := by
  have e1 : (k == 1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact h1
  have e2 : (k == 2) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact h2
  have e3 : (k == 3) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact h3
  have e4 : (k == 4) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact h4
  have hl : faultLengthOfKind k = faultLengthOfKind 5 := by
    unfold faultLengthOfKind; split <;> simp_all
  have hb : faultLabelOfKind k = faultLabelOfKind 5 := by
    unfold faultLabelOfKind; split <;> simp_all
  simp only [faultFrameW, faultFrameMR0, faultFrameMR1, faultFrameMR2, faultFrameMR3,
    faultInfoWord, hl, hb, e1, e2, e3, e4, Nat.reduceBEq, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte]

/-- And its words past the fourth: none. -/
theorem faultOverflowRegs_of_timeout (k : Nat) (h1 : k ≠ 1) (h2 : k ≠ 2) (h3 : k ≠ 3)
    (h4 : k ≠ 4) (w0 w1 lk ip sp lr spsr x4 x5 x6 x7 : UInt64) :
    faultOverflowRegs k w0 w1 lk ip sp lr spsr x4 x5 x6 x7 0 (faultOverflowLength k lk) =
      faultOverflowRegs 5 w0 w1 lk ip sp lr spsr x4 x5 x6 x7 0 (faultOverflowLength 5 lk) := by
  have e1 : (k == 1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact h1
  have e2 : (k == 2) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact h2
  have e3 : (k == 3) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact h3
  have e4 : (k == 4) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact h4
  simp only [faultOverflowLength, faultOverflowRegs, e1, e2, e3, e4,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]

section
attribute [local irreducible] LookupFault.ofStored

/-- The frame a thread's fault words name is the message's of the fault they
decode to. -/
theorem faultFrameW_eq_words (w : ThreadFaultWords) (f : Fault) (hf : w.fault? = some f)
    (overflow : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool) :
    faultFrameW w.kind w.flag w.word0 w.word1 w.lookup w.ip w.sp w.spsr w.x0 w.x1 w.x2 w.x3
        overflow badgeWord badged =
      Architecture.returnFrameOfMessage
        (faultMessage f w.context (SeLe4n.Badge.opt badgeWord badged)) 0 overflow := by
  have hLk : ∀ k, k ≠ 2 → faultFrameW k w.flag w.word0 w.word1 w.lookup w.ip w.sp w.spsr w.x0
      w.x1 w.x2 w.x3 overflow badgeWord badged =
      faultFrameW k w.flag w.word0 w.word1 0 w.ip w.sp w.spsr w.x0 w.x1 w.x2 w.x3 overflow
        badgeWord badged := fun k hk2 => by
    have e2 : (k == 2) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact hk2
    have hl : faultLengthOfKind k w.lookup = faultLengthOfKind k 0 := by
      unfold faultLengthOfKind; split <;> simp_all
    simp only [faultFrameW, faultFrameMR3, faultInfoWord, hl, e2, Bool.false_eq_true,
      ↓reduceIte]
  rcases hk : w.kind with _ | _ | _ | _ | _ | n <;>
    simp only [ThreadFaultWords.fault?, hk, reduceCtorEq, Option.some.injEq] at hf <;> subst hf
  · rw [hLk 1 (by decide)]; exact faultFrameW_eq (.vmFault _ _ _) w.context _ _ _
  · exact faultFrameW_capFault w.flag w.word0 w.word1 w.lookup w.context overflow badgeWord badged
  · rw [hLk 3 (by decide)]; exact faultFrameW_eq (.unknownSyscall _) w.context _ _ _
  · rw [hLk 4 (by decide)]; exact faultFrameW_eq (.userException _ _) w.context _ _ _
  · rw [hLk _ (by omega), faultFrameW_of_timeout _ (by omega) (by omega) (by omega) (by omega)]
    exact faultFrameW_eq (.timeout _ _) w.context _ _ _

/-- And its words past the fourth are the message's. -/
theorem faultMessage_overflowRegs_words (w : ThreadFaultWords) (f : Fault)
    (hf : w.fault? = some f) (b : Option SeLe4n.Badge) :
    (faultMessage f w.context b).registers.toList.drop 4 =
      faultOverflowRegs w.kind w.word0 w.word1 w.lookup w.ip w.sp w.lr w.spsr w.x4 w.x5 w.x6 w.x7 0
        (faultOverflowLength w.kind w.lookup) := by
  rcases hk : w.kind with _ | _ | _ | _ | _ | n <;>
    simp only [ThreadFaultWords.fault?, hk, reduceCtorEq, Option.some.injEq] at hf <;> subst hf
  · exact faultMessage_overflowRegs (.vmFault _ _ _) w.context b
  · exact faultMessage_overflowRegs_capFault w.flag w.word0 w.word1 w.lookup w.context b
  · exact faultMessage_overflowRegs (.unknownSyscall _) w.context b
  · exact faultMessage_overflowRegs (.userException _ _) w.context b
  · rw [faultOverflowRegs_of_timeout _ (by omega) (by omega) (by omega) (by omega)]
    exact faultMessage_overflowRegs (.timeout _ _) w.context b

end

/-- **The in-place delivery is the specification's stage** of the message the
fault the words decode to encodes. -/
theorem deliverFaultFrame_eq (X : SystemState) (r : SeLe4n.ThreadId) (w : ThreadFaultWords)
    (f : Fault) (hf : w.fault? = some f) (badgeWord : SeLe4n.Badge) (badged : Bool)
    (hReady : ipcStateHolds X r (· = .ready)) :
    deliverFaultFrame X r badgeWord badged w.kind w.flag w.word0 w.word1 w.lookup w.ip w.sp
        w.lr w.spsr w.x0 w.x1 w.x2 w.x3 w.x4 w.x5 w.x6 w.x7 =
      Architecture.stageDeliveredMessage (X.mapTcbInPlace r (holdMessage
        (faultMessage f w.context (SeLe4n.Badge.opt badgeWord badged)))) r 0 := by
  rw [stageDeliveredMessage_holdMessage_overflow _ r _ _ 0
    (faultMessage_overflowRegs_words w f hf _)]
  unfold deliverFaultFrame
  cases hT : X.getTcb? r with
  | none => rfl
  | some t =>
    obtain ⟨t0, h0, hR⟩ := hReady
    rw [hT, Option.some.injEq] at h0
    subst h0
    simp only [hR, ↓reduceIte]
    · have hX : ∀ j, overflowSlotOf X r j =
          Architecture.IpcBufferRead.ipcBufferSlotPAddr? X t j true := fun j => by
        simp only [overflowSlotOf, hT]
      have hS : ∀ (a b c d e g : UInt64) j,
          overflowSlotOf (X.mapTcbInPlace r (withFrameWords a b c d e g)) r j =
            Architecture.IpcBufferRead.ipcBufferSlotPAddr? X t j true := fun a b c d e g j => by
        simp only [overflowSlotOf, SystemState.getTcb?_mapTcbInPlace, hT, Option.map_some]
        exact ipcBufferSlotPAddr?_mapTcbInPlace X r _ t _ j true rfl rfl
      have hLen := faultOverflowRegs_length w.kind w.word0 w.word1 w.lookup w.ip w.sp w.lr w.spsr w.x4
        w.x5 w.x6 w.x7 0 (faultOverflowLength w.kind w.lookup)
      have hC := overflowSlotsFrom_eq X r X t hX (faultOverflowRegs w.kind w.word0 w.word1 w.lookup w.ip
        w.sp w.lr w.spsr w.x4 w.x5 w.x6 w.x7 0 (faultOverflowLength w.kind w.lookup)) 0
      rw [hLen] at hC
      rw [faultOverflowStore_eq r X t _ _ _ _ _ _ _ _ _ _ _ _ _ 0 _ (hS _ _ _ _ _ _), hC,
        ← faultFrameW_eq_words w f hf _ badgeWord badged]
      rfl

/-- **The fault's call that links no reply, delivered**: the handler woken
without the message, the faulting thread descheduled and `Inactive` (keeping
its `pendingFault`), then the fault delivered in place (`deliverFaultFrame`,
`performFaultCallNoReplyDelivered_eq`).  seL4's `sendFaultIPC` through a
handler capability with neither `Grant` nor `GrantReply`, or to a handler that
stashed no reply object. -/
@[noinline] def performFaultCallNoReplyDelivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId)
    (badgeWord : SeLe4n.Badge) (badged : Bool)
    (k : Nat) (flag : Bool) (w0 w1 : UInt64) (lk : UInt64)
    (ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64) (core : CoreId) : SystemState :=
  deliverFaultFrame (storeCallNoReplyReady st endpointId caller r false core) r
    badgeWord badged k flag w0 w1 lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7

/-- **The delivered no-reply fault is the specification's delivery** of the
message the fault and its context encode. -/
theorem performFaultCallNoReplyDelivered_eq (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId)
    (cap : Capability) (f : Fault) (ctx : FaultContext) (core : CoreId)
    (hReady : ipcStateHolds (storeCallNoReplyReady st endpointId caller r false
      core) r (· = .ready)) :
    performFaultCallNoReplyDelivered st endpointId caller r cap.badgeWord cap.badged
        (ThreadFaultWords.ofFault f ctx).kind (ThreadFaultWords.ofFault f ctx).flag
        (ThreadFaultWords.ofFault f ctx).word0 (ThreadFaultWords.ofFault f ctx).word1
        (ThreadFaultWords.ofFault f ctx).lookup (ThreadFaultWords.ofFault f ctx).ip
        (ThreadFaultWords.ofFault f ctx).sp (ThreadFaultWords.ofFault f ctx).lr
        (ThreadFaultWords.ofFault f ctx).spsr (ThreadFaultWords.ofFault f ctx).x0
        (ThreadFaultWords.ofFault f ctx).x1 (ThreadFaultWords.ofFault f ctx).x2
        (ThreadFaultWords.ofFault f ctx).x3 (ThreadFaultWords.ofFault f ctx).x4
        (ThreadFaultWords.ofFault f ctx).x5 (ThreadFaultWords.ofFault f ctx).x6
        (ThreadFaultWords.ofFault f ctx).x7 core =
      Architecture.stageWokenDelivery
        (descheduleInactive (wakeThread (storeSendRendezvous st endpointId r
          (faultMessage f ctx cap.badge)) r core).1 caller false core) (some r) 0 := by
  rw [storeCallNoReply_eq_hold, Architecture.stageWokenDelivery_some]
  unfold performFaultCallNoReplyDelivered
  have h := deliverFaultFrame_eq _ r (ThreadFaultWords.ofFault f ctx) f
    (ThreadFaultWords.fault?_ofFault f ctx) cap.badgeWord cap.badged hReady
  rw [ThreadFaultWords.context_ofFault] at h
  exact h

/-- **The fault's call rendezvous, delivered**: the handler woken without the
message, then the fault delivered in place
(`deliverFaultFrame`).  Each step reads the words it needs before it writes
(`performFaultCallDelivered_eq`). -/
@[noinline] def performFaultCallDelivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (badgeWord : SeLe4n.Badge) (badged : Bool)
    (k : Nat) (flag : Bool) (w0 w1 : UInt64) (lk : UInt64)
    (ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64) (core : CoreId) : SystemState :=
  deliverFaultFrame (storeCallRendezvousReady st endpointId caller r rid core) r
    badgeWord badged k flag w0 w1 lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7

/-- The context words of a fault's words are its context's, whichever the fault. -/
theorem ofFault_ip (f : Fault) (ctx : FaultContext) :
    (ThreadFaultWords.ofFault f ctx).ip = ctx.faultIP := by cases f <;> rfl

theorem ofFault_sp (f : Fault) (ctx : FaultContext) :
    (ThreadFaultWords.ofFault f ctx).sp = ctx.sp := by cases f <;> rfl

theorem ofFault_lr (f : Fault) (ctx : FaultContext) :
    (ThreadFaultWords.ofFault f ctx).lr = ctx.lr := by cases f <;> rfl

theorem ofFault_spsr (f : Fault) (ctx : FaultContext) :
    (ThreadFaultWords.ofFault f ctx).spsr = ctx.spsr := by cases f <;> rfl

theorem ofFault_x0 (f : Fault) (ctx : FaultContext) :
    (ThreadFaultWords.ofFault f ctx).x0 = ctx.x0 := by cases f <;> rfl

theorem ofFault_x1 (f : Fault) (ctx : FaultContext) :
    (ThreadFaultWords.ofFault f ctx).x1 = ctx.x1 := by cases f <;> rfl

theorem ofFault_x2 (f : Fault) (ctx : FaultContext) :
    (ThreadFaultWords.ofFault f ctx).x2 = ctx.x2 := by cases f <;> rfl

theorem ofFault_x3 (f : Fault) (ctx : FaultContext) :
    (ThreadFaultWords.ofFault f ctx).x3 = ctx.x3 := by cases f <;> rfl

theorem ofFault_x4 (f : Fault) (ctx : FaultContext) :
    (ThreadFaultWords.ofFault f ctx).x4 = ctx.x4 := by cases f <;> rfl

theorem ofFault_x5 (f : Fault) (ctx : FaultContext) :
    (ThreadFaultWords.ofFault f ctx).x5 = ctx.x5 := by cases f <;> rfl

theorem ofFault_x6 (f : Fault) (ctx : FaultContext) :
    (ThreadFaultWords.ofFault f ctx).x6 = ctx.x6 := by cases f <;> rfl

theorem ofFault_x7 (f : Fault) (ctx : FaultContext) :
    (ThreadFaultWords.ofFault f ctx).x7 = ctx.x7 := by cases f <;> rfl

/-- **The delivered fault is the specification's delivery** of the message the
fault and its context encode. -/
theorem performFaultCallDelivered_eq (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (cap : Capability) (f : Fault) (ctx : FaultContext) (core : CoreId)
    (hNe : caller ≠ r)
    (hReady : ipcStateHolds (storeCallRendezvousReady st endpointId caller r
      rid core) r (· = .ready)) :
    performFaultCallDelivered st endpointId caller r rid cap.badgeWord cap.badged
        (ThreadFaultWords.ofFault f ctx).kind (ThreadFaultWords.ofFault f ctx).flag
        (ThreadFaultWords.ofFault f ctx).word0 (ThreadFaultWords.ofFault f ctx).word1
        (ThreadFaultWords.ofFault f ctx).lookup (ThreadFaultWords.ofFault f ctx).ip
        (ThreadFaultWords.ofFault f ctx).sp (ThreadFaultWords.ofFault f ctx).lr
        (ThreadFaultWords.ofFault f ctx).spsr (ThreadFaultWords.ofFault f ctx).x0
        (ThreadFaultWords.ofFault f ctx).x1 (ThreadFaultWords.ofFault f ctx).x2
        (ThreadFaultWords.ofFault f ctx).x3 (ThreadFaultWords.ofFault f ctx).x4
        (ThreadFaultWords.ofFault f ctx).x5 (ThreadFaultWords.ofFault f ctx).x6
        (ThreadFaultWords.ofFault f ctx).x7 core =
      Architecture.stageWokenDelivery
        (performCallRendezvous st endpointId caller r rid
          (faultMessage f ctx cap.badge) core) (some r) 0 := by
  rw [stageWokenDelivery_performCallRendezvous_held (hNe := hNe)]
  unfold performFaultCallDelivered
  have h := deliverFaultFrame_eq _ r (ThreadFaultWords.ofFault f ctx) f
    (ThreadFaultWords.fault?_ofFault f ctx) cap.badgeWord cap.badged
    (ipcStateHolds.of_carried (ipcStateCarried_refl _) hReady)
  rw [ThreadFaultWords.context_ofFault] at h
  exact h

/-- **The donating call rendezvous's delivery is the held message's stage**:
the receiver woken without the message, the donation, the replenishment
migration, then the specification's stage of the message
held in the receiver's TCB. -/
theorem stageWokenDelivery_performCallDonating_held (st : SystemState)
    (endpointId : SeLe4n.ObjId) (caller r : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId) (donorHome doneeHome : CoreId)
    (msg : IpcMessage) (core : CoreId) (hNe : caller ≠ r) :
    Architecture.stageWokenDelivery
        (performCallDonating st endpointId caller r rid scId donorHome doneeHome msg core)
        (some r) 0 =
      Architecture.stageDeliveredMessage
        ((migrateSchedContextReplenishment
            (donateSchedContextInPlace
              (storeCallRendezvousReady st endpointId caller r rid core)
              caller r scId) scId donorHome doneeHome).mapTcbInPlace r
          (holdMessage msg)) r 0 := by
  unfold performCallDonating
  rw [storeCallRendezvous_eq_hold (hNe := hNe),
    donateSchedContextInPlace_msg _ _ _ _ _ _ _ _ (Ne.symm hNe),
    migrateSchedContextReplenishment_mapTcbInPlace, Architecture.stageWokenDelivery_some]

/-- **The fault's donating call rendezvous, delivered**: the handler woken
without the message, the faulting thread's SchedContext donated to the passive
handler and its replenishments migrated between the two home cores (read off
the pre-state), then the fault delivered in place
(`deliverFaultFrame`, `performFaultCallDonatingDelivered_eq`). -/
@[noinline] def performFaultCallDonatingDelivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (scId : SeLe4n.SchedContextId) (donorHome doneeHome : CoreId)
    (badgeWord : SeLe4n.Badge) (badged : Bool)
    (k : Nat) (flag : Bool) (w0 w1 : UInt64) (lk : UInt64)
    (ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64) (core : CoreId) : SystemState :=
  deliverFaultFrame (migrateSchedContextReplenishment
        (donateSchedContextInPlace (storeCallRendezvousReady st endpointId caller r rid
          core) caller r scId) scId donorHome doneeHome) r
    badgeWord badged k flag w0 w1 lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7

/-- **The delivered donating fault is the specification's delivery** of the
message the fault and its context encode. -/
theorem performFaultCallDonatingDelivered_eq (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (scId : SeLe4n.SchedContextId) (donorHome doneeHome : CoreId)
    (cap : Capability) (f : Fault) (ctx : FaultContext) (core : CoreId)
    (hNe : caller ≠ r)
    (hReady : ipcStateHolds (storeCallRendezvousReady st endpointId caller r
      rid core) r (· = .ready)) :
    performFaultCallDonatingDelivered st endpointId caller r rid scId
        donorHome doneeHome cap.badgeWord cap.badged
        (ThreadFaultWords.ofFault f ctx).kind (ThreadFaultWords.ofFault f ctx).flag (ThreadFaultWords.ofFault f ctx).word0 (ThreadFaultWords.ofFault f ctx).word1
        (ThreadFaultWords.ofFault f ctx).lookup (ThreadFaultWords.ofFault f ctx).ip (ThreadFaultWords.ofFault f ctx).sp (ThreadFaultWords.ofFault f ctx).lr
        (ThreadFaultWords.ofFault f ctx).spsr (ThreadFaultWords.ofFault f ctx).x0 (ThreadFaultWords.ofFault f ctx).x1 (ThreadFaultWords.ofFault f ctx).x2
        (ThreadFaultWords.ofFault f ctx).x3 (ThreadFaultWords.ofFault f ctx).x4 (ThreadFaultWords.ofFault f ctx).x5 (ThreadFaultWords.ofFault f ctx).x6
        (ThreadFaultWords.ofFault f ctx).x7 core =
      Architecture.stageWokenDelivery
        (performCallDonating st endpointId caller r rid scId donorHome doneeHome
          (faultMessage f ctx cap.badge) core) (some r) 0 := by
  rw [stageWokenDelivery_performCallDonating_held (hNe := hNe)]
  have hR := ipcStateHolds.of_carried (ipcStateCarried_refl _)
    (ipcStateHolds.of_carried
      (ipcStateCarried_migrateSchedContextReplenishment _ scId donorHome doneeHome)
      (ipcStateHolds.of_carried (donateSchedContextInPlace_ipcStateCarried _ caller r scId)
        hReady))
  unfold performFaultCallDonatingDelivered
  have h := deliverFaultFrame_eq _ r (ThreadFaultWords.ofFault f ctx) f
    (ThreadFaultWords.fault?_ofFault f ctx) cap.badgeWord cap.badged hR
  rw [ThreadFaultWords.context_ofFault] at h
  exact h

/-- The blocking call's writes, each in its slot: the caller joined to the
endpoint's ring on the send side, by priority (`storeEndpointEnqueue`, `headCode`
the ring's head as read before), then blocked on the call holding no message
(`storeSendBlock` for a call). -/
@[noinline] def storeCallBlock (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (headCode : UInt64) : SystemState :=
  (storeEndpointEnqueue st endpointId false caller headCode).updateTcb caller
    (fun t => TCB.setIpcState { t with pendingMessage := none } (.blockedOnCall endpointId))

/-- **The fault's blocking call, in place**: the faulting thread joined to the
handler endpoint's ring on the send side and blocked on the call, descheduled, its
capability's badge recorded (`recordSendCapWords`); the fault is recorded after,
as the specification's delivery does. -/
@[noinline] def performFaultCallBlock (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (headCode : UInt64)
    (badgeWord : SeLe4n.Badge) (badged link : Bool) (core : CoreId) : SystemState :=
  recordSendCapWords (removeRunnableOnCore (storeCallBlock st endpointId caller headCode)
    caller core) caller badgeWord badged false link

/-- The kind code of the fault a syndrome names: `1` for an abort, `4` for an
alignment fault or an unmodelled class, `0` where `faultOfExceptionContext`
names none (`faultOfExceptionContext_words`). -/
@[inline] def faultKindOfEsr (esr : UInt64) : Nat :=
  match classifySynchronousExceptionOfEsr esr with
  | .dataAbort | .instrAbort => 1
  | .pcAlignment | .spAlignment | .unknownReason => 4
  | .svc | .kernelAbort | .fpAccess => 0

/-- The first word of that fault: an abort's address, any other's class. -/
@[inline] def faultWord0OfEsr (esr far : UInt64) : UInt64 :=
  match classifySynchronousExceptionOfEsr esr with
  | .dataAbort | .instrAbort => far
  | _ => extractExceptionClass esr

/-- Its flag: set for an instruction abort. -/
@[inline] def faultFlagOfEsr (esr : UInt64) : Bool :=
  match classifySynchronousExceptionOfEsr esr with
  | .instrAbort => true
  | _ => false

theorem faultOfExceptionContext_none_iff_kind (ectx : ExceptionContext) :
    faultOfExceptionContext ectx = none ↔ faultKindOfEsr ectx.esr = 0 := by
  unfold faultOfExceptionContext faultKindOfEsr classifySynchronousException
  cases classifySynchronousExceptionOfEsr ectx.esr <;> simp

/-- **A fault the syndrome names is stored as the syndrome's words.** -/
theorem faultOfExceptionContext_words (ectx : ExceptionContext) (f : Fault)
    (h : faultOfExceptionContext ectx = some f) :
    (ThreadFaultWords.ofFault f {}).kind = faultKindOfEsr ectx.esr ∧
    (ThreadFaultWords.ofFault f {}).flag = faultFlagOfEsr ectx.esr ∧
    (ThreadFaultWords.ofFault f {}).word0 = faultWord0OfEsr ectx.esr ectx.far ∧
    (ThreadFaultWords.ofFault f {}).word1 = ectx.esr ∧
    (ThreadFaultWords.ofFault f {}).lookup = 0 := by
  unfold faultOfExceptionContext classifySynchronousException at h
  unfold faultKindOfEsr faultFlagOfEsr faultWord0OfEsr
  cases hc : classifySynchronousExceptionOfEsr ectx.esr <;> rw [hc] at h <;> cases h <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- §4  The fault reply, in place
-- ============================================================================

/-- The answered thread a fault reply wakes: ready, its message the empty one
(`callReceiverTcb IpcMessage.empty`).  A function of its own, so the TCB write
that applies it holds the empty message as a constant rather than taking it as
an argument and building its `some` cell. -/
def faultReplyReceiverTcb (t : TCB) : TCB := callReceiverTcb IpcMessage.empty t

/-- The reply's writes with no message (`storeReplyLeg` at
`IpcMessage.empty`), written out so the empty message the woken thread holds is
the one constant cell, never a `some` built per reply
(`storeFaultReplyLeg_eq`). -/
@[noinline] def storeFaultReplyLeg (st : SystemState) (c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) : SystemState :=
  let s1 := st.updateTcb c faultReplyReceiverTcb
  let s2 := enqueueRunnableOnCore s1 (determineTargetCore s1 c) c
  ((cutReplyFrameOutOrSelfInPlace s2 rid).modifyObject rid.toObjId replyConsumedObject).updateTcb c
    (fun t => { t with replyObjectCode := 0 })

theorem storeFaultReplyLeg_eq (st : SystemState) (c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) :
    storeFaultReplyLeg st c rid =
      storeReplyLeg st c rid IpcMessage.empty := rfl

/-- Reply word `i` of a fault reply, or the faulted thread's own `fallback` past
the `n` words the reply supplied (`replyWordOr`): word `i` of the layout's
message registers.  Out of line, so it returns a bare machine word and a restart frame
built from such words is built after every branch. -/
@[noinline] def faultReplyWord (layout : SeLe4n.SyscallRegisterLayout)
    (rf : SeLe4n.RegisterFile) (n i : Nat) (fallback : UInt64) : UInt64 :=
  if i < n then Architecture.regLayoutWord layout rf i else fallback

/-- **The fault answer, in place** — the one both the `.reply` arm and the
`.replyRecv` arm apply to a faulted caller once their legs have run on `X`:
`faultReplyApplyOnCore` of `decodeFaultReply`
(`faultReplyApplyOnCore_decode_eq_performFaultAnswer`), read from words alone.
The fault's kind and saved context are the caller's fault words (`kind`, `ip`
… `x7`), read off the pre-state by the arm; the reply is its `label` and the
first `n` words of the layout's message registers, read from the
register file.  A VM or capability fault restarts from its saved context; an
unknown syscall or user exception abandons on a nonzero label and otherwise
restarts with the reply's words over the context's (`faultReplyWord`).  No
fault record, message, outcome or frame record is built. -/
@[noinline] def performFaultAnswer (X : SystemState) (c : SeLe4n.ThreadId) (kind label : Nat)
    (ip sp lr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64) (layout : SeLe4n.SyscallRegisterLayout)
    (rf : SeLe4n.RegisterFile) (n : Nat) : SystemState :=
  if kind == 1 || kind == 2 then
    applyFaultRestart X c
      { pc := ip, sp := sp, lr := lr, x0 := x0, x1 := x1, x2 := x2, x3 := x3,
        x4 := x4, x5 := x5, x6 := x6, x7 := x7 }
  else if label != 0 then faultAbandonOnCore X c (faultAbandonCore X c)
  else if kind == 3 then
    applyFaultRestart X c
      { pc := faultReplyWord layout rf n 8 ip, sp := faultReplyWord layout rf n 9 sp,
        lr := faultReplyWord layout rf n 10 lr,
        x0 := faultReplyWord layout rf n 0 x0, x1 := faultReplyWord layout rf n 1 x1,
        x2 := faultReplyWord layout rf n 2 x2, x3 := faultReplyWord layout rf n 3 x3,
        x4 := faultReplyWord layout rf n 4 x4, x5 := faultReplyWord layout rf n 5 x5,
        x6 := faultReplyWord layout rf n 6 x6, x7 := faultReplyWord layout rf n 7 x7 }
  else if kind == 4 then
    applyFaultRestart X c
      { pc := faultReplyWord layout rf n 0 ip, sp := faultReplyWord layout rf n 1 sp,
        lr := lr, x0 := x0, x1 := x1, x2 := x2, x3 := x3,
        x4 := x4, x5 := x5, x6 := x6, x7 := x7 }
  else
    -- WS-SX SX69.1: the timeout reply (`seL4_TimeoutReply_*`): the restart pc
    -- at word 0, the stack pointer at 1, `x0`..`x7` at words 3..10.
    applyFaultRestart X c
      { pc := faultReplyWord layout rf n 0 ip, sp := faultReplyWord layout rf n 1 sp,
        lr := lr,
        x0 := faultReplyWord layout rf n 3 x0, x1 := faultReplyWord layout rf n 4 x1,
        x2 := faultReplyWord layout rf n 5 x2, x3 := faultReplyWord layout rf n 6 x3,
        x4 := faultReplyWord layout rf n 7 x4, x5 := faultReplyWord layout rf n 8 x5,
        x6 := faultReplyWord layout rf n 9 x6, x7 := faultReplyWord layout rf n 10 x7 }

/-- **The fault answer read from words is the decoded one**: for a caller `ct`
carrying fault `tf`, and a reply whose first `n` supplied words are the layout's, applying the decoded outcome is `performFaultAnswer` of the
caller's fault words, the reply's label and those words. -/
theorem faultReplyApplyOnCore_decode_eq_performFaultAnswer (X : SystemState)
    (c : SeLe4n.ThreadId) (ct : TCB) (tf : ThreadFault) (hPF : ct.pendingFault = some tf)
    (mi : MessageInfo) (regs : Array SeLe4n.RegValue)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (n : Nat)
    (hn : min mi.length regs.size = n)
    (hw : ∀ i, i < n → wordAt regs i = Architecture.regLayoutWord layout rf i) :
    faultReplyApplyOnCore X c (decodeFaultReply tf.fault tf.context mi regs) =
      performFaultAnswer X c ct.faultKind mi.label ct.faultIp ct.faultSp ct.faultLr
        ct.faultX0 ct.faultX1 ct.faultX2 ct.faultX3 ct.faultX4 ct.faultX5 ct.faultX6
        ct.faultX7 layout rf n := by
  have hR : ∀ i fb, replyWordOr mi regs i fb = faultReplyWord layout rf n i fb := by
    intro i fb
    unfold replyWordOr faultReplyWord
    rw [hn]
    split
    · next h => rw [hw i h]
    · rfl
  obtain ⟨f, ctx⟩ := tf
  have hC : ctx = ct.faultWords.context := ThreadFaultWords.decode_context hPF
  subst hC
  simp only [TCB.pendingFault, ThreadFaultWords.decode, ThreadFaultWords.fault?] at hPF
  unfold performFaultAnswer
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
    · simp only [decodeFaultReply, hl, ne_eq, not_true_eq_false, ↓reduceIte, hR,
        faultReplyApplyOnCore, faultRestartFrameOfContext, ThreadFaultWords.context,
        FaultContext.gprAt]
      rfl
    · simp only [decodeFaultReply, hl, ne_eq, not_false_eq_true, ↓reduceIte,
        faultReplyApplyOnCore]
      simp [hl]
  · simp only [TCB.faultWords, hk] at hPF
    cases hPF
    by_cases hl : mi.label = 0
    · simp only [decodeFaultReply, hl, ne_eq, not_true_eq_false, ↓reduceIte, hR,
        faultReplyApplyOnCore, faultRestartFrameOfContext, ThreadFaultWords.context,
        FaultContext.gprAt]
      simp
    · simp only [decodeFaultReply, hl, ne_eq, not_false_eq_true, ↓reduceIte,
        faultReplyApplyOnCore]
      simp [hl]
  · simp only [TCB.faultWords, hk] at hPF
    cases hPF
    by_cases hl : mi.label = 0
    · simp only [decodeFaultReply, hl, ne_eq, not_true_eq_false, ↓reduceIte, hR,
        faultReplyApplyOnCore, faultRestartFrameOfContext, ThreadFaultWords.context,
        FaultContext.gprAt]
      simp
    · simp only [decodeFaultReply, hl, ne_eq, not_false_eq_true, ↓reduceIte,
        faultReplyApplyOnCore]
      simp [hl]

/-- A reply's words are the layout's message registers: word `i` of
`regMessageRegs` is the layout's word `i`. -/
theorem wordAt_regMessageRegs (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile)
    (i : Nat) : wordAt (Architecture.regMessageRegs layout rf) i =
      Architecture.regLayoutWord layout rf i := by
  rw [← Architecture.regMessageRegs_word]
  unfold wordAt wordOf
  cases (Architecture.regMessageRegs layout rf)[i]? <;> rfl

end SeLe4n.Kernel
