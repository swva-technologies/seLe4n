-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.API
import SeLe4n.Kernel.IPC.CrossCore.DeliveredInPlace
import SeLe4n.Kernel.IPC.Invariant.SignalWakeLinkFrame
import SeLe4n.Kernel.Architecture.InterruptMask
import SeLe4n.Kernel.Concurrency.Runtime

/-!
# WS-ZA ZA6.32 — a device interrupt, delivered on a core

seL4's `handleInterrupt` (`src/kernel/interrupt.c`, GICv2 build) on a line the
interrupt controller acknowledged:

* `IRQSignal` — a handler is bound: the handler's notification is signalled
  (`sendSignal`), then the line is masked (`maskInterrupt(true, irq)`) until the
  handler acknowledges it (`invokeIRQHandler_AckIRQ`, `Architecture.irqHandlerAck`);
* `IRQInactive` — no handler is bound: the line is masked, so a line nobody
  serves stops interrupting.

The step here is that function on core `c` (`handleInterruptOnCore`): the
line's interrupt node slot names the notification and its badge
(`Architecture.irqBinding?`: the line at `IRQSignal`, `SystemState.irqSignalLines`,
and a notification capability with the send right in its node slot), and
the signal is the one the `.notificationSignal` syscall's arm performs
(`interruptSignal`): the per-core bound-aware signal
(`notificationSignalBoundOnCore`), so a waiter on another core is woken there,
then the woken bound receiver's reply stash cleared; the wake itself writes the
badge into the badge register of the thread it wakes, as seL4's `sendSignal`
does.  A signal the notification cannot take
(no notification at the bound object) leaves the state as it was, as seL4
prints `Undelivered IRQ` and delivers nothing, and the line is masked either
way.

The entry's raw form (`interruptEntryStep`) decodes the core and the line the
HAL passes: an id naming no core, or a line that is no device line of this
board (`Architecture.deviceInterruptLine`: an SPI below the board's line count,
`MachineState.interruptLineCount`, as seL4's `Arch_checkIRQ` bounds a line by
`maxIRQ`), enters nothing and writes nothing.  The HAL never passes a
spurious INTID (`≥ 1020`, seL4's `handleSpuriousIRQ`, no EOI) or one past the
distributor's lines (EOI'd without dispatch); the decode makes either inert
if it did.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

/-- **The interrupt's signal**, as the `.notificationSignal` syscall's arm
leaves the state (`dispatchWithCapChecked`): seL4-MCS `sendSignal`
(`sendSignalOnCore`), the bound-aware per-core signal and then the donation of
the notification's scheduling context to the thread it woke, under seL4's
guard (`maybeDonateSchedContext`), as seL4's `handleInterrupt` signals through
`sendSignal`.  The wake writes the badge into the woken thread's badge register
and drops a woken bound receiver's reply stash itself (`TCB.signalWoken`,
`TCB.signalBoundWoken`).  A signal the notification refuses leaves the state as
the signal does, unchanged. -/
noncomputable def interruptSignal (ntfn : SeLe4n.ObjId) (badge : SeLe4n.Badge)
    (c : CoreId) (st : SystemState) : SystemState :=
  (sendSignalOnCore ntfn badge c st).1

/-- **The unbound signal's state, written** (`signalOnCoreK` without its
answer): the head waiter woken in place, or the badge stored, each success
handed to `k`; a refused signal leaves the state as it was. -/
@[inline] def signalOnCoreS (k : SystemState → SystemState) (notificationId : SeLe4n.ObjId)
    (badge : SeLe4n.Badge) (executingCore : CoreId) (st : SystemState) : SystemState :=
  match st.getNotification? notificationId with
  | some ntfn =>
      match ntfn.waitHead with
      | some waiter =>
          if signalWakesInPlace st notificationId waiter then
            k (performSignalWoken st notificationId waiter (ntfnSuccessorCode st waiter) badge
                executingCore)
          else st
      | none => k (storeSignalPending st notificationId badge)
  | none => st

/-- **The bound-aware signal's state, written** (`signalBoundK` without its
answer): a delivery to the bound thread by the written removal
(`storeQueueRemove`), refused as `queueRemoveRefusal` reads; otherwise the
unbound signal (`signalOnCoreS`).  A refused signal leaves the state as it was. -/
@[inline] def signalBoundS (k : SystemState → SystemState) (notificationId : SeLe4n.ObjId)
    (badge : SeLe4n.Badge) (executingCore : CoreId) (st : SystemState) : SystemState :=
  match boundDeliveryTarget? st notificationId with
  | some (t, epId) =>
      match st.getObject? epId with
      | some (.endpoint ep) =>
          match st.getTcb? t with
          | some tcb =>
              if queueRemoveRefusal st true t ep tcb = 0 then
                k (performSignalBoundDelivered executingCore t epId ep tcb badge st)
              else st
          | none => st
      | _ => st
  | none => signalOnCoreS k notificationId badge executingCore st

/-- The written state is the refusal-carrying step's, success or refusal. -/
theorem signalBoundS_eq (k : SystemState → SystemState) (notificationId : SeLe4n.ObjId)
    (badge : SeLe4n.Badge) (executingCore : CoreId) (st : SystemState) :
    signalBoundS k notificationId badge executingCore st =
      match signalBoundK k notificationId badge executingCore st with
      | .ok ((), s) => s
      | .error (_, s) => s := by
  unfold signalBoundS signalBoundK
  cases boundDeliveryTarget? st notificationId with
  | some p =>
      obtain ⟨t, epId⟩ := p
      dsimp only
      cases st.getObject? epId with
      | none => rfl
      | some o =>
          cases o with
          | endpoint ep =>
              dsimp only
              cases st.getTcb? t with
              | none => rfl
              | some tcb => dsimp only; split <;> rfl
          | _ => rfl
  | none =>
      dsimp only
      unfold signalOnCoreS signalOnCoreK
      cases st.getNotification? notificationId with
      | none => dsimp only; by_cases h : (st.getObject? notificationId).isSome = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true]
      | some ntfn =>
          dsimp only
          cases ntfn.waitHead with
          | none => rfl
          | some w =>
              dsimp only; simp only [performSignalWoken_successorCode]; split <;> rfl

/-- `interruptSignal` written: the bound-aware signal (`signalBoundS`) with the
woken thread's donation handed in as the success continuation, as the
`.notificationSignal` arm's general form does (`interruptSignalGeneral_eq`). -/
def interruptSignalGeneral (ntfn : SeLe4n.ObjId)
    (badge : SeLe4n.Badge) (c : CoreId) (st : SystemState) : SystemState :=
  match signalWokenThread? st ntfn with
  | none => signalBoundS id ntfn badge c st
  | some t => signalBoundS (fun s => maybeDonateSchedContextFast s ntfn.word t.word) ntfn badge c st

/-- The written interrupt signal is the specification's. -/
theorem interruptSignalGeneral_eq (ntfn : SeLe4n.ObjId) (badge : SeLe4n.Badge) (c : CoreId)
    (st : SystemState) : interruptSignalGeneral ntfn badge c st = interruptSignal ntfn badge c st := by
  unfold interruptSignalGeneral interruptSignal
  rw [sendSignalOnCore_eq_impl]
  unfold sendSignalOnCoreImpl
  cases signalWokenThread? st ntfn with
  | none =>
      dsimp only; rw [signalBoundS_eq, signalBoundK_eq]
      rcases notificationSignalBoundOnCore ntfn badge c st with ⟨s, r⟩
      cases r <;> rfl
  | some t =>
      dsimp only; rw [signalBoundS_eq, signalBoundK_eq]
      rcases notificationSignalBoundOnCore ntfn badge c st with ⟨s, r⟩
      cases r <;> rfl

/-- **The interrupt's signal as compiled**: a signal that wakes its
notification's head waiter, with no bound receiver and every write in its slot
(`signalWakesInPlace`), makes its writes in place (`performSignalWoken`), as the
`.notificationSignal` syscall's arm does (`notificationSignalCheckedArmR`); a
signal whose bound thread is blocked receiving wakes that thread with the badge
in its badge register (`performSignalBoundDelivered`) after the written removal
(`storeQueueRemove`), or leaves the state as it was when the removal refuses
(`queueRemoveRefusal`); each wake is followed by the compiled donation to the
thread it woke (`maybeDonateSchedContextFast`).  Every other signal takes the
written general form (`interruptSignalGeneral`), so no shape runs the
specification. -/
@[inline] def interruptSignalImpl (ntfn : SeLe4n.ObjId)
    (badge : SeLe4n.Badge) (c : CoreId) (st : SystemState) : SystemState :=
  if (boundDeliveryTarget? st ntfn).isNone then
    match st.getNotification? ntfn with
    | some n =>
        let k := n.waitHeadCode
        if k = 0 then interruptSignalGeneral ntfn badge c st
        else if signalWakesInPlace st ntfn ⟨k⟩ then
          maybeDonateSchedContextFast
            (performSignalWoken st ntfn ⟨k⟩ (ntfnSuccessorCode st ⟨k⟩) badge c) ntfn.word k
        else interruptSignalGeneral ntfn badge c st
    | none => interruptSignalGeneral ntfn badge c st
  else
    -- No waiter: a bound thread blocked receiving takes the badge.
    match st.getNotification? ntfn with
    | some n =>
        let k := n.boundTCBCode
        if n.waitHeadCode ≠ 0 ∨ k = 0 then interruptSignalGeneral ntfn badge c st
        else
            match st.getTcb? ⟨k⟩ with
            | some tcb =>
                if tcb.ipcStateCode = 1 then
                  match st.getEndpoint? ⟨tcb.ipcObjectCode⟩ with
                  | some ep =>
                      if queueRemoveRefusal st true ⟨k⟩ ep tcb = 0 then
                        maybeDonateSchedContextFast
                          (performSignalBoundDelivered c ⟨k⟩ ⟨tcb.ipcObjectCode⟩ ep tcb badge st)
                          ntfn.word k
                      else st
                  | _ => interruptSignalGeneral ntfn badge c st
                else interruptSignalGeneral ntfn badge c st
            | _ => interruptSignalGeneral ntfn badge c st
    | none => interruptSignalGeneral ntfn badge c st

@[csimp] theorem interruptSignal_eq_impl : @interruptSignal = @interruptSignalImpl := by
  funext ntfn badge c st
  have hG : interruptSignal ntfn badge c st = interruptSignalGeneral ntfn badge c st :=
    (interruptSignalGeneral_eq ntfn badge c st).symm
  unfold interruptSignalImpl
  split
  · next hBound =>
    simp only [Option.isNone_iff_eq_none] at hBound
    split
    · next n hN =>
      dsimp only
      generalize hKw : n.waitHeadCode = k
      split
      · exact hG
      · next hK =>
        split
        · next hW =>
          have hHead : n.waitHead = some ⟨k⟩ := by
            rw [← Notification.ofLinkCode_waitHeadCode, hKw]
            simp [SeLe4n.ThreadId.ofLinkCode, hK]
          have hWk : signalWokenThread? st ntfn = some ⟨k⟩ := by
            simp only [signalWokenThread?, hBound, hN, Option.bind_some, hHead]
          simp only [interruptSignal, sendSignalOnCore, notificationSignalBoundOnCore, hBound,
            notificationSignalOnCore_eq_impl, notificationSignalOnCoreImpl, hN, hHead, hW,
            ↓reduceIte, donateToSignalled, hWk]
          rw [← linkCode_ntfnSuccessor?, ← signalWoken_eq_perform _ _ _ _ _ _ (ntfnSuccessor?_ne_reserved _ _),
            maybeDonateSchedContextFast_eq]
        · exact hG
    · exact hG
  · split
    · next n hN =>
      dsimp only
      generalize hB : n.boundTCBCode = k
      split
      · exact hG
      · next hKK =>
        have hK0 : n.waitHeadCode = 0 := Classical.byContradiction fun h => hKK (Or.inl h)
        have hk : k ≠ 0 := fun h => hKK (Or.inr h)
        split
        · next tcb hTT0 =>
          have hTT := (SystemState.getTcb?_eq_some_iff _ _ _).mp hTT0
          split
          · next hSt =>
            split
            · next ep hE0 =>
              have hE := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE0
              have hBT := boundDeliveryTarget?_of_codes st ntfn n k tcb hN hK0 hB hk hTT hSt
              have hS := notificationSignalBoundOnCore_bound_written ntfn badge c st ⟨k⟩
                ⟨tcb.ipcObjectCode⟩ ep tcb hBT hE hTT0
              have hWk : signalWokenThread? st ntfn = some ⟨k⟩ := by
                simp only [signalWokenThread?, hBT]
              by_cases h0 : queueRemoveRefusal st true ⟨k⟩ ep tcb = 0
              · simp only [interruptSignal, sendSignalOnCore, hS, h0, ↓reduceIte, donateToSignalled,
                  hWk]
                rw [maybeDonateSchedContextFast_eq]; rfl
              · simp only [interruptSignal, sendSignalOnCore, hS, h0, ↓reduceIte]
            all_goals exact hG
          · exact hG
        all_goals exact hG
    · exact hG

/-- **seL4's `handleInterrupt` on core `c`**: the bound handler's notification
signalled (`interruptSignal`, the badge written into the thread it wakes) and
the line masked, or, with no handler bound, the line masked. -/
def handleInterruptOnCore (st : SystemState) (c : CoreId) (line : Nat) :
    SystemState :=
  match Architecture.irqBinding? st line with
  | some (ntfn, badge) =>
      Architecture.setInterruptLineMask (interruptSignal ntfn badge c st) line true
  | none => Architecture.setInterruptLineMask st line true

/-- **The interrupt entry's step**, over the raw core id and INTID the HAL
passes: inert unless the id names a core and the INTID a device line. -/
noncomputable def interruptEntryStep (st : SystemState) (coreId intId : UInt64) :
    SystemState :=
  match Concurrency.coreIdOfUInt64? coreId with
  | none => st
  | some c =>
      if Architecture.deviceInterruptLine st intId.toNat then
        handleInterruptOnCore st c intId.toNat
      else st

/-- `interruptEntryStep` as it runs: a line at or past the model's last is no
device line (`deviceInterruptLineUnder`), so the step leaves the state as it
is, and a line below it is read off its word without a `Nat` made of the full
word. Out of line, as the step it computes. -/
def interruptEntryStepImpl (st : SystemState) (coreId intId : UInt64) :
    SystemState :=
  match Concurrency.coreIdOfUInt64? coreId with
  | none => st
  | some c =>
      if intId < 320 then
        if Architecture.deviceInterruptLine st (wordToNatSmall intId) then
          handleInterruptOnCore st c (wordToNatSmall intId)
        else st
      else st

@[csimp] theorem interruptEntryStep_eq_impl : @interruptEntryStep = @interruptEntryStepImpl := by
  funext st coreId intId
  unfold interruptEntryStep interruptEntryStepImpl
  cases Concurrency.coreIdOfUInt64? coreId with
  | none => rfl
  | some c =>
    simp only
    by_cases h : intId < 320
    · have hn : intId.toNat < 320 := by rw [UInt64.lt_iff_toNat_lt] at h; simpa using h
      rw [ite_eq_left h, wordToNatSmall_eq (by omega)]
    · have hn : ¬ intId.toNat < 320 := by rw [UInt64.lt_iff_toNat_lt] at h; simpa using h
      have hd : Architecture.deviceInterruptLine st intId.toNat = false := by
        unfold Architecture.deviceInterruptLine Architecture.deviceInterruptLineUnder
          Architecture.modelInterruptLineCount
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact Or.inr hn
      rw [ite_eq_right h, hd]
      rfl

/-! ### The step's shape -/

/-- An id naming no core enters nothing. -/
theorem interruptEntryStep_invalid_core (st : SystemState) (coreId intId : UInt64)
    (h : Concurrency.coreIdOfUInt64? coreId = none) : interruptEntryStep st coreId intId = st := by
  simp [interruptEntryStep, h]

/-- A line that is no device line enters nothing. -/
theorem interruptEntryStep_not_device (st : SystemState) (coreId intId : UInt64)
    (h : Architecture.deviceInterruptLine st intId.toNat = false) :
    interruptEntryStep st coreId intId = st := by
  unfold interruptEntryStep
  cases Concurrency.coreIdOfUInt64? coreId <;> simp [h]

/-- **A line the board does not have enters nothing**: an INTID at or past the
board's line count (`MachineState.interruptLineCount`) is refused before any
write, as seL4's `Arch_checkIRQ` refuses one above `maxIRQ`. -/
theorem interruptEntryStep_off_board (st : SystemState) (coreId intId : UInt64)
    (h : st.machine.interruptLineCount ≤ intId.toNat) :
    interruptEntryStep st coreId intId = st := by
  apply interruptEntryStep_not_device
  simp only [Architecture.deviceInterruptLine, Architecture.deviceInterruptLineUnder,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
  exact .inl (.inr h)

/-- On a core and a device line the step is `handleInterruptOnCore`. -/
theorem interruptEntryStep_device (st : SystemState) (coreId intId : UInt64) (c : CoreId)
    (hc : Concurrency.coreIdOfUInt64? coreId = some c)
    (h : Architecture.deviceInterruptLine st intId.toNat = true) :
    interruptEntryStep st coreId intId = handleInterruptOnCore st c intId.toNat := by
  simp [interruptEntryStep, hc, h]

/-- **Every state the step reaches is `P`** when the state it starts from is,
the signal's is and the mask keeps `P`: the one case split every frame below
is an instance of. -/
theorem handleInterruptOnCore_of {P : SystemState → Prop} (st : SystemState) (c : CoreId)
    (line : Nat)
    (hMask : ∀ s, P s → P (Architecture.setInterruptLineMask s line true))
    (hSt : P st)
    (hSig : ∀ ntfn badge, Architecture.irqBinding? st line = some (ntfn, badge) →
      P (interruptSignal ntfn badge c st)) :
    P (handleInterruptOnCore st c line) := by
  unfold handleInterruptOnCore
  cases h : Architecture.irqBinding? st line with
  | none => exact hMask _ hSt
  | some p => obtain ⟨ntfn, badge⟩ := p; exact hMask _ (hSig ntfn badge h)

/-- …and the raw step's. -/
theorem interruptEntryStep_of {P : SystemState → Prop} (st : SystemState) (coreId intId : UInt64)
    (hSt : P st) (hStep : ∀ c, Concurrency.coreIdOfUInt64? coreId = some c →
      Architecture.deviceInterruptLine st intId.toNat = true →
      P (handleInterruptOnCore st c intId.toNat)) :
    P (interruptEntryStep st coreId intId) := by
  unfold interruptEntryStep
  cases hc : Concurrency.coreIdOfUInt64? coreId with
  | none => exact hSt
  | some c =>
    dsimp only
    cases hd : Architecture.deviceInterruptLine st intId.toNat with
    | false => simpa using hSt
    | true => simpa using hStep c hc hd

/-- The step leaves the line masked. -/
theorem handleInterruptOnCore_masks (st : SystemState) (c : CoreId) (line : Nat) :
    (handleInterruptOnCore st c line).machine.irqLineMasked line = true := by
  unfold handleInterruptOnCore
  split <;> simp

/-- The step keeps the object store's invariant. -/
theorem handleInterruptOnCore_preserves_objects_invExt (st : SystemState) (c : CoreId)
    (line : Nat) (h : st.objects.invExt) : (handleInterruptOnCore st c line).objects.invExt :=
  handleInterruptOnCore_of (P := fun s => s.objects.invExt) st c line
    (fun s hs => by simpa using hs) h
    (fun ntfn _ _ => (sendSignalOnCore_preserves_objects_invExt _ _ _ st h))

/-- …and so does the raw step. -/
theorem interruptEntryStep_preserves_objects_invExt (st : SystemState) (coreId intId : UInt64)
    (h : st.objects.invExt) : (interruptEntryStep st coreId intId).objects.invExt :=
  interruptEntryStep_of (P := fun s => s.objects.invExt) st coreId intId h
    (fun c _ _ => handleInterruptOnCore_preserves_objects_invExt st c _ h)

end SeLe4n.Kernel
