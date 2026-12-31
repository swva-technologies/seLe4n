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
- `ExitReply.decode_encode` and `ExitReply.encode_of_decode`: the same for
  the reply.
- `GuestExit.exitTag_ne_faultLabel`, `GuestExit.exitTag_reserves_sel4`: the
  tags are after every fault tag the kernel delivers and skip seL4's 7, 8 and
  9 (P1).
- `GuestExit.encode_length_le`, `ExitReply.encode_length_le`: an exit is at
  most four words and a reply at most five.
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
  | call k a0 a1 a2 a3 => cases k <;> rfl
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
    · rename_i hs; cases h; exact ⟨rfl, hs⟩
    · cases h
  all_goals first
    | (rename_i heq; simp only [ExitMessage.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
       cases h; exact ⟨rfl, trivial⟩)
    | cases h

/-- Encoding is injective on well-formed exits. -/
theorem GuestExit.encode_injective {e f : GuestExit} (he : e.wellFormed) (hf : f.wellFormed)
    (h : e.encode = f.encode) : e = f := by
  have h1 := GuestExit.decode_encode e he
  rw [h, GuestExit.decode_encode f hf] at h1
  exact (Option.some.inj h1).symm

/-- **An exit is at most four words**, so it travels in message registers
alone. -/
theorem GuestExit.encode_length_le (e : GuestExit) : e.encode.words.length ≤ 4 := by
  cases e with
  | call k => cases k <;> simp [GuestExit.encode]
  | _ => simp [GuestExit.encode]

/-- **The reply round-trips.** -/
theorem ExitReply.decode_encode (r : ExitReply) : ExitReply.decode r.encode = some r := by
  obtain ⟨adv, w0, w1, w2, w3⟩ := r
  cases adv <;> cases w0 <;> cases w1 <;> cases w2 <;> cases w3 <;>
    simp [ExitReply.encode, ExitReply.decode, flagBit, flagSet, takeIf]

private theorem takeIf_some {b : Bool} {vs rest : List UInt64} {o : Option UInt64}
    (h : takeIf b vs = some (o, rest)) : vs = o.toList ++ rest ∧ o.isSome = b := by
  cases b <;> cases vs <;> simp [takeIf] at h ⊢ <;> obtain ⟨rfl, rfl⟩ := h <;> simp

private theorem flags_word : ∀ n < 32,
    ((if n / 2 ^ 0 % 2 == 1 then 1 else 0) + (if n / 2 ^ 1 % 2 == 1 then 2 ^ 1 else 0) +
      (if n / 2 ^ 2 % 2 == 1 then 2 ^ 2 else 0) + (if n / 2 ^ 3 % 2 == 1 then 2 ^ 3 else 0) +
      (if n / 2 ^ 4 % 2 == 1 then 2 ^ 4 else 0)) % 2 ^ 64 = n := by
  decide

/-- **A reply the decoder accepts is the encoding of what it answers.** -/
theorem ExitReply.encode_of_decode {ws : List UInt64} {r : ExitReply}
    (h : ExitReply.decode ws = some r) : r.encode = ws := by
  cases ws with
  | nil => cases h
  | cons f vs =>
    simp only [ExitReply.decode] at h
    by_cases hf : f.toNat < 32
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hf)] at h
      split at h; · cases h
      rename_i w0 r0 h0
      split at h; · cases h
      rename_i w1 r1 h1
      split at h; · cases h
      rename_i w2 r2 h2
      split at h; · cases h
      · rename_i w3 h3
        cases h
        obtain ⟨e0, s0⟩ := takeIf_some h0
        obtain ⟨e1, s1⟩ := takeIf_some h1
        obtain ⟨e2, s2⟩ := takeIf_some h2
        obtain ⟨e3, s3⟩ := takeIf_some h3
        subst e0 e1 e2 e3
        simp only [ExitReply.encode, flagBit, s0, s1, s2, s3, List.append_assoc,
          List.append_nil, List.cons.injEq, and_true]
        simp only [flagSet]
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_ofNat']
        exact flags_word _ hf
      · cases h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hf)] at h; cases h

/-- A reply is at most five words. -/
theorem ExitReply.encode_length_le (r : ExitReply) : r.encode.length ≤ 5 := by
  obtain ⟨adv, w0, w1, w2, w3⟩ := r
  cases w0 <;> cases w1 <;> cases w2 <;> cases w3 <;> simp [ExitReply.encode]

/-- **The exit tags follow every fault tag the kernel delivers.** -/
theorem GuestExit.exitTag_ne_faultLabel (e : GuestExit) (f : Fault) :
    faultLabel f < e.encode.tag := by
  cases e with
  | call k => cases k <;> cases f <;> simp [GuestExit.encode, ExitTag.hypervisorCall,
      ExitTag.secureCall, faultLabel, FaultLabel.vmFault, FaultLabel.capFault,
      FaultLabel.unknownSyscall, FaultLabel.userException, FaultLabel.timeout]
  | _ => cases f <;> simp [GuestExit.encode, ExitTag.guestMemory, ExitTag.guestInstruction,
      ExitTag.maintenance, ExitTag.privateInterrupt, faultLabel, FaultLabel.vmFault,
      FaultLabel.capFault, FaultLabel.unknownSyscall, FaultLabel.userException,
      FaultLabel.timeout]

/-- Every exit tag is between 10 and 15. -/
theorem GuestExit.exitTag_range (e : GuestExit) : 10 ≤ e.encode.tag ∧ e.encode.tag ≤ 15 := by
  cases e with
  | call k => cases k <;> simp [GuestExit.encode, ExitTag.hypervisorCall, ExitTag.secureCall]
  | _ => simp [GuestExit.encode, ExitTag.guestMemory, ExitTag.guestInstruction,
      ExitTag.maintenance, ExitTag.privateInterrupt]

/-- **seL4's hypervisor fault tags stay reserved** (P1): no exit is tagged 7, 8
or 9, seL4's `VGICMaintenance`, `VCPUFault` and `VPPIEvent`. -/
theorem GuestExit.exitTag_reserves_sel4 (e : GuestExit) :
    e.encode.tag ≠ 7 ∧ e.encode.tag ≠ 8 ∧ e.encode.tag ≠ 9 := by
  have := GuestExit.exitTag_range e
  omega

end SeLe4n.Kernel.Hypervisor
