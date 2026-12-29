-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Hypervisor.ExitMessage.Spec

/-!
# The exit and reply messages round-trip (WS-VZ VZ2.2)

- `GuestExit.decode_encode`: a well-formed exit is read back from its message;
  `GuestExit.encode_of_decode`: a message the decoder accepts is the encoding
  of the exit it answers, so each exit has exactly one message.
- `exitReply_roundTrip` and `ExitReply.encode_of_decode`: the same for the
  reply.
- `GuestExit.exitTag_ne_faultLabel`, `GuestExit.exitTag_reserves_sel4`: the tags are after every
  fault tag the kernel delivers and skip seL4's 7, 8 and 9 (P1).
- `GuestExit.encode_length_le`, `ExitReply.encode_length`: an exit fits the six
  words of the layout, a reply is two.
-/

namespace SeLe4n.Kernel.Hypervisor

open SeLe4n.Model
open SeLe4n.Kernel.Architecture

/-- **A well-formed exit is read back from its message.** -/
theorem GuestExit.decode_encode (e : GuestExit) (h : e.wellFormed) :
    e.encode.decode = some e := by
  cases e with
  | memory s a v => rfl
  | instruction s v =>
    simp only [GuestExit.wellFormed] at h
    simp [GuestExit.encode, ExitMessage.decode, ExitTag.guestInstruction, h]
  | call s a0 a1 a2 a3 =>
    simp only [GuestExit.wellFormed] at h
    simp [GuestExit.encode, ExitMessage.decode, ExitTag.guestInstruction, h]
  | maintenance i => rfl
  | privateInterrupt i => rfl

/-- **A message the decoder accepts is the encoding of what it answers**, and
the answer is well formed: each exit has exactly one message. -/
theorem GuestExit.encode_of_decode {m : ExitMessage} {e : GuestExit}
    (h : m.decode = some e) : e.encode = m ∧ e.wellFormed := by
  obtain ⟨tag, words⟩ := m
  unfold ExitMessage.decode at h
  split at h
  · rename_i heq; simp only [ExitMessage.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    cases h; exact ⟨rfl, trivial⟩
  · rename_i heq; simp only [ExitMessage.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    split at h
    · rename_i hc; cases h; obtain ⟨rfl, hs⟩ := hc; exact ⟨rfl, hs⟩
    · cases h
  · rename_i heq; simp only [ExitMessage.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    split at h
    · rename_i hc; cases h; obtain ⟨rfl, hs⟩ := hc; exact ⟨rfl, hs⟩
    · cases h
  · rename_i heq; simp only [ExitMessage.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    cases h; exact ⟨rfl, trivial⟩
  · rename_i heq; simp only [ExitMessage.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    cases h; exact ⟨rfl, trivial⟩
  · cases h

/-- Encoding is injective on well-formed exits. -/
theorem GuestExit.encode_injective {e f : GuestExit} (he : e.wellFormed) (hf : f.wellFormed)
    (h : e.encode = f.encode) : e = f := by
  have h1 := GuestExit.decode_encode e he
  rw [h, GuestExit.decode_encode f hf] at h1
  exact (Option.some.inj h1).symm

/-- An exit is at most six words, inside the message registers. -/
theorem GuestExit.encode_length_le (e : GuestExit) : e.encode.words.length ≤ 6 := by
  cases e <;> simp [GuestExit.encode]

/-- **The reply round-trips.** -/
theorem exitReply_roundTrip (r : ExitReply) : ExitReply.decode r.encode = some r := by
  obtain ⟨adv, w⟩ := r
  cases adv <;> cases w <;> rfl

/-- A reply the decoder accepts is the encoding of what it answers. -/
theorem ExitReply.encode_of_decode {ws : List UInt64} {r : ExitReply}
    (h : ExitReply.decode ws = some r) : r.encode = ws := by
  unfold ExitReply.decode at h
  split at h
  · next f v =>
    by_cases h0 : f = 0 ∧ v = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)] at h; cases h; obtain ⟨rfl, rfl⟩ := h0; rfl
    rw [ite_eq_right_of_eq_false _ _ (eq_false h0)] at h
    by_cases h1 : f = 1 ∧ v = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at h; cases h; obtain ⟨rfl, rfl⟩ := h1; rfl
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at h
    by_cases h2 : f = 2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at h; cases h; subst h2; rfl
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at h
    by_cases h3 : f = 3
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at h; cases h; subst h3; rfl
    rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at h; cases h
  · cases h

/-- A reply is two words. -/
theorem ExitReply.encode_length (r : ExitReply) : r.encode.length = 2 := rfl

/-- **The exit tags follow every fault tag the kernel delivers.** -/
theorem GuestExit.exitTag_ne_faultLabel (e : GuestExit) (f : Fault) :
    faultLabel f < e.encode.tag := by
  cases e <;> cases f <;> simp [GuestExit.encode, ExitTag.guestMemory, ExitTag.guestInstruction, ExitTag.maintenance, ExitTag.privateInterrupt, faultLabel, FaultLabel.vmFault,
    FaultLabel.capFault, FaultLabel.unknownSyscall, FaultLabel.userException]

/-- **seL4's hypervisor fault tags stay reserved** (P1): no exit is tagged 7, 8
or 9, seL4's `VGICMaintenance`, `VCPUFault` and `VPPIEvent`. -/
theorem GuestExit.exitTag_reserves_sel4 (e : GuestExit) :
    e.encode.tag ≠ 7 ∧ e.encode.tag ≠ 8 ∧ e.encode.tag ≠ 9 := by
  cases e <;> simp [GuestExit.encode, ExitTag.guestMemory, ExitTag.guestInstruction, ExitTag.maintenance, ExitTag.privateInterrupt]

/-- Every exit tag is between 10 and 13. -/
theorem GuestExit.exitTag_range (e : GuestExit) : 10 ≤ e.encode.tag ∧ e.encode.tag ≤ 13 := by
  cases e <;> simp [GuestExit.encode, ExitTag.guestMemory, ExitTag.guestInstruction, ExitTag.maintenance, ExitTag.privateInterrupt]

end SeLe4n.Kernel.Hypervisor
