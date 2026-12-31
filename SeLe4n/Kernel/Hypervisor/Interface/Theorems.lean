-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Hypervisor.Interface.Spec

/-!
# The hypervisor interface's numbering (WS-VZ VZ2.1 and VZ2.4)

What the interface fixes now is numbering, so these theorems hold it apart
from what the kernel already uses, and each encoding to its decoding:

- `HypervisorOp.label_ne_operationLabel`: no label an operation takes is one
  `OperationId.label?` answers, so when the operations join `OperationId` its
  labels stay injective; `HypervisorOp.label_injective` is injectivity among
  the operations themselves.
- `HypervisorObjectType.kernelObjectTag_ne_tag` and `KernelObjectType.ofNat?_tag`: the object tags
  name no kernel object kind; `HypervisorObjectType.ofTag?_tag` reads them back.
- `HypervisorCapTarget.capTargetTag_ne_tagWord`: no target tag is a `CapTarget` constructor word;
  `HypervisorCapTarget.ofTagWords_tagWord_word` reads every target back.
- `GuestSpaceFlags.ofWord?_word`, `MapRights.ofWord?_word`,
  `DoorbellMatch.ofWord?_word`, `InjectFlags.ofWord?_word`,
  `InterruptState.ofWord?_word`: every word an operation decodes
  round-trips, and a word the decoder accepts is the encoding of what it
  answers.
- `DoorbellEntry.matches_unique`: no store matches two entries that do not
  conflict, so the doorbell table never has to choose.
- `HypervisorOp.extraCapRights_length`: every extra capability has its right.
- `VcpuRegister.index_injective`, `VcpuRegister.index_lt`: register masks name
  registers one to one; `maxMessageWords_le`: every operation's message fits
  seL4's message registers.
-/

namespace SeLe4n.Kernel.Hypervisor

open SeLe4n.Model

-- ============================================================================
-- Labels
-- ============================================================================

/-- The label round trip. -/
theorem HypervisorOp.ofLabel?_label (op : HypervisorOp) : HypervisorOp.ofLabel? op.label = some op := by
  cases op <;> rfl

/-- **The operations' labels are distinct.** -/
theorem HypervisorOp.label_injective {a b : HypervisorOp} (h : a.label = b.label) : a = b := by
  have ha := HypervisorOp.ofLabel?_label a
  rw [h, HypervisorOp.ofLabel?_label b] at ha
  exact (Option.some.inj ha).symm

/-- A label `ofLabel?` reads is the operation's. -/
theorem HypervisorOp.label_ofLabel? {l : Nat} {op : HypervisorOp}
    (h : HypervisorOp.ofLabel? l = some op) : op.label = l := by
  unfold HypervisorOp.ofLabel? at h
  split at h <;> (try simp at h) <;> (subst h; rfl)

/-- Every label is between 67 and 97, and neither 91 nor 92. -/
theorem HypervisorOp.label_range (op : HypervisorOp) :
    67 ≤ op.label ∧ op.label ≤ 97 ∧ op.label ≠ 91 ∧ op.label ≠ 92 := by
  cases op <;> decide

/-- No kernel operation takes an operation's label. -/
theorem OperationId.ofLabel?_label (op : HypervisorOp) : OperationId.ofLabel? op.label = none := by
  cases op <;> rfl

/-- **No operation's label is a kernel label**, so the two sets are disjoint
and their union stays injective when the operations join `OperationId`. -/
theorem HypervisorOp.label_ne_operationLabel (sid : OperationId) (op : HypervisorOp) :
    sid.label? ≠ some op.label := by
  intro h
  have h' := OperationId.ofLabel?_label? h
  rw [OperationId.ofLabel?_label op] at h'
  cases h'

/-- `all` lists every operation once, in label order. -/
theorem HypervisorOp.all_labels : HypervisorOp.all.map HypervisorOp.label =
    (List.range 24).map (· + 67) ++ (List.range 5).map (· + 93) := by
  decide

theorem HypervisorOp.mem_all (op : HypervisorOp) : op ∈ HypervisorOp.all := by
  cases op <;> simp [HypervisorOp.all]

-- ============================================================================
-- Object tags
-- ============================================================================

theorem HypervisorObjectType.ofTag?_tag (t : HypervisorObjectType) :
    HypervisorObjectType.ofTag? t.tag = some t := by
  cases t <;> rfl

/-- **No object tag is a kernel object kind's.** -/
theorem HypervisorObjectType.kernelObjectTag_ne_tag (k : KernelObjectType) (t : HypervisorObjectType) :
    k.toNat ≠ t.tag := by
  cases k <;> cases t <;> decide

/-- The kernel's retype decoder reads no object tag as a kind of its own. -/
theorem KernelObjectType.ofNat?_tag (t : HypervisorObjectType) :
    KernelObjectType.ofNat? t.tag = none := by
  cases t <;> rfl

theorem HypervisorObjectType.tag_injective {a b : HypervisorObjectType} (h : a.tag = b.tag) :
    a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

-- ============================================================================
-- Capability targets
-- ============================================================================

/-- **No target tag is a `CapTarget` constructor word.** -/
theorem HypervisorCapTarget.capTargetTag_ne_tagWord (c : CapTarget) (t : HypervisorCapTarget) :
    c.tagWord ≠ t.tagWord := by
  intro h
  have hc := CapTarget.tagWord_lt c
  cases t <;> simp [HypervisorCapTarget.tagWord] at h <;> rw [h] at hc <;> exact absurd hc (by decide)

private theorem toNat_pack (a : Nat) (b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 16) :
    (UInt64.ofNat (a + b * 2 ^ 32)).toNat = a + b * 2 ^ 32 := by
  rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)

private theorem lowHalf_pack (a : UInt32) (b : Nat) (hb : b < 2 ^ 16) :
    lowHalf (UInt64.ofNat (a.toNat + b * 2 ^ 32)) = a := by
  have ha := a.toNat_lt
  unfold lowHalf
  rw [toNat_pack _ _ ha hb, show (a.toNat + b * 2 ^ 32) % 2 ^ 32 = a.toNat by omega]
  exact UInt32.ofNat_toNat

private theorem highField_pack (a : UInt32) (b : UInt16) :
    highField (UInt64.ofNat (a.toNat + b.toNat * 2 ^ 32)) = b := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  unfold highField
  rw [toNat_pack _ _ ha hb, show (a.toNat + b.toNat * 2 ^ 32) / 2 ^ 32 % 2 ^ 16 = b.toNat by omega]
  exact UInt16.ofNat_toNat

/-- **The target round trip**: every target is read back from its two words. -/
theorem HypervisorCapTarget.ofTagWords_tagWord_word (t : HypervisorCapTarget) :
    HypervisorCapTarget.ofTagWords t.tagWord t.word = some t := by
  cases t with
  | interruptLine space intid =>
    have ha := space.toNat_lt
    have hb := intid.toNat_lt
    have hw : (UInt64.ofNat (space.toNat + intid.toNat * 2 ^ 32)).toNat < 2 ^ 48 := by
      rw [toNat_pack _ _ ha hb]; omega
    unfold ofTagWords tagWord word
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true hw), lowHalf_pack space intid.toNat hb,
      highField_pack space intid]
  | deviceControl unit =>
    have hb := unit.toNat_lt
    have he : (UInt64.ofNat unit.toNat).toNat = unit.toNat := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hw : (UInt64.ofNat unit.toNat).toNat < 2 ^ 16 := by rw [he]; exact hb
    unfold ofTagWords tagWord word
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp)), ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true hw), he, UInt16.ofNat_toNat]
  | deviceGroup unit group =>
    have ha := group.toNat_lt
    have hb := unit.toNat_lt
    have hw : (UInt64.ofNat (group.toNat + unit.toNat * 2 ^ 32)).toNat < 2 ^ 48 := by
      rw [toNat_pack _ _ ha hb]; omega
    unfold ofTagWords tagWord word
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp)), ite_eq_right_of_eq_false _ _ (eq_false (by simp)), ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true hw), lowHalf_pack group unit.toNat hb,
      highField_pack group unit]
  | sharedRegion frame =>
    have ha := frame.toNat_lt
    have he : (UInt64.ofNat frame.toNat).toNat = frame.toNat := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hw : (UInt64.ofNat frame.toNat).toNat < 2 ^ 32 := by rw [he]; exact ha
    unfold ofTagWords tagWord word lowHalf
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp)), ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
      ite_eq_right_of_eq_false _ _ (eq_false (by simp)), ite_eq_left_of_eq_true _ _ (eq_true rfl),
      ite_eq_left_of_eq_true _ _ (eq_true hw), he, Nat.mod_eq_of_lt ha, UInt32.ofNat_toNat]

-- ============================================================================
-- Flag and rights words
-- ============================================================================

/-- **The creation flags round-trip.** -/
theorem GuestSpaceFlags.ofWord?_word (f : GuestSpaceFlags) :
    GuestSpaceFlags.ofWord? f.word = some f := by
  cases f with
  | mk d => cases d <;> rfl

/-- A word the decoder accepts is the encoding of the flags it answers. -/
theorem GuestSpaceFlags.word_of_ofWord? {w : UInt64} {f : GuestSpaceFlags}
    (h : GuestSpaceFlags.ofWord? w = some f) : f.word = w := by
  unfold GuestSpaceFlags.ofWord? at h
  by_cases h0 : w = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)] at h; cases h; subst h0; rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)] at h
    by_cases h1 : w = 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at h; cases h; subst h1; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at h; cases h

/-- **The rights word round-trips.** -/
theorem MapRights.ofWord?_word (r : MapRights) : MapRights.ofWord? r.word = some r := by
  cases r with
  | mk rd wr ex => cases rd <;> cases wr <;> cases ex <;> rfl

/-- A word the decoder accepts is the encoding of the rights it answers. -/
theorem MapRights.word_of_ofWord? {w : UInt64} {r : MapRights}
    (h : MapRights.ofWord? w = some r) : r.word = w := by
  unfold MapRights.ofWord? at h
  by_cases hw : w.toNat < 8
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hw)] at h
    cases h
    apply UInt64.toNat_inj.mp
    unfold MapRights.word
    rw [UInt64.toNat_ofNat']
    have : w.toNat = 0 ∨ w.toNat = 1 ∨ w.toNat = 2 ∨ w.toNat = 3 ∨ w.toNat = 4 ∨
      w.toNat = 5 ∨ w.toNat = 6 ∨ w.toNat = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> simp [h]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hw)] at h; cases h

/-- **The doorbell match word round-trips.** -/
theorem DoorbellMatch.ofWord?_word (m : DoorbellMatch) : DoorbellMatch.ofWord? m.word = some m := by
  cases m with
  | mk w v =>
    obtain ⟨n, hn⟩ := w
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> cases v <;>
      simp [DoorbellMatch.ofWord?, DoorbellMatch.word]

/-- A word the decoder accepts is the encoding of the match it answers. -/
theorem DoorbellMatch.word_of_ofWord? {w : UInt64} {m : DoorbellMatch}
    (h : DoorbellMatch.ofWord? w = some m) : m.word = w := by
  unfold DoorbellMatch.ofWord? at h
  by_cases hw : w.toNat % 256 < 4 ∧ w.toNat < 512
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hw)] at h
    cases h
    apply UInt64.toNat_inj.mp
    unfold DoorbellMatch.word
    rw [UInt64.toNat_ofNat']
    by_cases hv : w.toNat / 256 = 1
    · simp [hv]; omega
    · simp [hv]; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hw)] at h; cases h

/-- **The injection flags round-trip.** -/
theorem InjectFlags.ofWord?_word (f : InjectFlags) : InjectFlags.ofWord? f.word = some f := by
  cases f with
  | mk e s =>
    obtain ⟨n, hn⟩ := s
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases e <;>
      simp [InjectFlags.ofWord?, InjectFlags.word]

/-- A word the decoder accepts is the encoding of the flags it answers. -/
theorem InjectFlags.word_of_ofWord? {w : UInt64} {f : InjectFlags}
    (h : InjectFlags.ofWord? w = some f) : f.word = w := by
  unfold InjectFlags.ofWord? at h
  by_cases hw : w.toNat % 256 < 2 ∧ w.toNat < 2048
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hw)] at h
    cases h
    apply UInt64.toNat_inj.mp
    unfold InjectFlags.word
    rw [UInt64.toNat_ofNat']
    by_cases hn : w.toNat % 2 = 1
    · simp [hn]; omega
    · simp [hn]; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hw)] at h; cases h

/-- **The interrupt state round-trips.** -/
theorem InterruptState.ofWord?_word (s : InterruptState) :
    InterruptState.ofWord? s.word = some s := by
  cases s <;> rfl

/-- A word the decoder accepts is the encoding of the state it answers. -/
theorem InterruptState.word_of_ofWord? {w : UInt64} {s : InterruptState}
    (h : InterruptState.ofWord? w = some s) : s.word = w := by
  unfold InterruptState.ofWord? at h
  by_cases h0 : w = 0
  · subst h0; cases h; rfl
  by_cases h1 : w = 1
  · subst h1; cases h; rfl
  by_cases h2 : w = 2
  · subst h2; cases h; rfl
  by_cases h3 : w = 3
  · subst h3; cases h; rfl
  simp [h0, h1, h2, h3] at h

-- ============================================================================
-- Doorbells
-- ============================================================================

/-- **No store matches two entries that do not conflict**, so delivery never
has to choose between doorbells (D8). -/
theorem DoorbellEntry.matches_unique {a b : DoorbellEntry} {address width : Nat} {value : UInt64}
    (h : ¬ a.conflict b) (ha : a.matches address width value) (hb : b.matches address width value) :
    False := by
  obtain ⟨haa, haw, hav⟩ := ha
  obtain ⟨hba, hbw, hbv⟩ := hb
  have hpa : 0 < a.match.width := Nat.two_pow_pos _
  have hpow : ∀ x y : Fin 4, 2 ^ x.val = 2 ^ y.val → x = y := by decide
  have hlog : a.match.widthLog2 = b.match.widthLog2 := hpow _ _ (haw.symm.trans hbw)
  apply h
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rintro ⟨-, -, hma, hmb, hne⟩
  exact hne ((hav hma).symm.trans (hbv hmb))

-- ============================================================================
-- VCPU registers
-- ============================================================================

/-- Every register's index is below `vcpuRegisterCount`. -/
theorem VcpuRegister.index_lt (r : VcpuRegister) : r.index < vcpuRegisterCount := by
  cases r <;> decide

/-- **Register indices are distinct**, so a mask names registers one to one. -/
theorem VcpuRegister.index_injective {a b : VcpuRegister} (h : a.index = b.index) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- `all` lists every register once, in index order. -/
theorem VcpuRegister.all_indices :
    VcpuRegister.all.map VcpuRegister.index = List.range vcpuRegisterCount := by
  decide

theorem VcpuRegister.mem_all (r : VcpuRegister) : r ∈ VcpuRegister.all := by
  cases r <;> simp [VcpuRegister.all]

/-- Only `ISR_EL1` is read only. -/
theorem VcpuRegister.writable_iff (r : VcpuRegister) : r.writable = false ↔ r = .isr := by
  cases r <;> simp [VcpuRegister.writable]

/-- **Every operation's message fits** seL4's message registers. -/
theorem HypervisorOp.maxMessageWords_le (op : HypervisorOp) :
    op.maxMessageWords ≤ maxMessageRegisters := by
  cases op <;> decide

/-- Every operation names at most three extra capabilities, seL4's
`seL4_MsgMaxExtraCaps`. -/
theorem HypervisorOp.extraCaps_length_le (op : HypervisorOp) : op.extraCaps.length ≤ 3 := by
  cases op <;> decide

/-- **Every extra capability has its right**, in order. -/
theorem HypervisorOp.extraCapRights_length (op : HypervisorOp) :
    op.extraCapRights.length = op.extraCaps.length := by
  cases op <;> rfl

/-- Every operation is invoked on at least one capability type. -/
theorem HypervisorOp.invokedOn_ne_nil (op : HypervisorOp) : op.invokedOn ≠ [] := by
  cases op <;> simp [HypervisorOp.invokedOn]

end SeLe4n.Kernel.Hypervisor
