-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.RobinHood.Invariant.Preservation

namespace SeLe4n.Kernel.RobinHood

-- ============================================================================
-- N2-E: Lookup Correctness
-- ============================================================================

/-- `(a % n + b) % n = (a + b) % n` — modular addition absorbs inner mod. -/
private theorem mod_add_mod_eq (a b n : Nat) :
    (a % n + b) % n = (a + b) % n := by
  conv => lhs; rw [Nat.add_mod]
  conv => rhs; rw [Nat.add_mod]
  rw [Nat.mod_mod]

/-- If key `k` is absent from all slots, `getLoop` returns `none`.
    The argument is simple: at each step, the slot is either `none` (return none),
    has a different key (continue or early-terminate with none), or fuel exhausts
    (return none). Key `k` is never found. -/
private theorem getLoop_none_of_absent [BEq α] [Hashable α] [LawfulBEq α]
    (fuel : Nat) (idx : Nat) (k : α) (d : Nat)
    (slots : Array (Option (RHEntry α β)))
    (capacity : Nat) (hLen : slots.size = capacity) (hCapPos : 0 < capacity)
    (hAbsent : ∀ j (hj : j < capacity) (e : RHEntry α β),
      slots[j]'(by rw [hLen]; exact hj) = some e → (e.key == k) = false) :
    getLoop fuel idx k d slots capacity hLen hCapPos = none := by
  induction fuel generalizing idx d with
  | zero => simp [getLoop]
  | succ n ih =>
    unfold getLoop; simp only []
    have hIdx : idx % capacity < slots.size := by rw [hLen]; exact Nat.mod_lt _ hCapPos
    split
    · -- none: return none
      rfl
    · -- some e: key ≠ k (by hAbsent)
      rename_i e hSlot
      have hKNe := hAbsent (idx % capacity) (Nat.mod_lt _ hCapPos) e hSlot
      if hDist : e.dist < d then
        simp [hKNe, hDist]
      else
        simp only [hKNe, hDist, ite_false]
        exact ih (idx % capacity + 1) (d + 1)

/-- When `findLoop` returns `none`, key `k` is absent from the table.
    By induction on fuel, each step either terminates at an empty slot or
    at a slot with `dist < d` and key ≠ k. In both cases `carried_key_absent`
    gives full absence. -/
private theorem findLoop_none_implies_absent [BEq α] [Hashable α] [LawfulBEq α]
    (fuel : Nat) (idx : Nat) (k : α) (d : Nat)
    (slots : Array (Option (RHEntry α β)))
    (capacity : Nat) (hLen : slots.size = capacity) (hCapPos : 0 < capacity)
    (hDist : ∀ j (hj : j < capacity) (e : RHEntry α β),
      slots[j]'(hLen ▸ hj) = some e →
      e.dist = (j + capacity - idealIndex e.key capacity hCapPos) % capacity)
    (hPCD : probeChainDominant slots capacity hLen hCapPos)
    (hD : d = (idx % capacity + capacity - idealIndex k capacity hCapPos) % capacity)
    (hNotFound : ∀ d', d' < d →
      ∀ e', slots[(idealIndex k capacity hCapPos + d') % capacity]'(by
        rw [hLen]; exact Nat.mod_lt _ hCapPos) = some e' → (e'.key == k) = false)
    (hFuel : d + fuel ≥ capacity)
    (hNone : findLoop fuel idx k d slots capacity hLen hCapPos = none) :
    ∀ j (hj : j < capacity) (e : RHEntry α β),
      slots[j]'(hLen ▸ hj) = some e → (e.key == k) = false := by
  revert idx d hD hNotFound hFuel hNone
  induction fuel with
  | zero =>
    intro idx d hD hNotFound hFuel hNone
    -- fuel = 0 and d + 0 ≥ capacity → d ≥ capacity
    have hd : d ≥ capacity := by omega
    intro j hj e hSlot
    cases hContra : e.key == k with
    | false => rfl
    | true =>
      exfalso
      have hkj : e.key = k := eq_of_beq hContra
      have hEd := hDist j hj e hSlot
      have hIdK : idealIndex e.key capacity hCapPos = idealIndex k capacity hCapPos := by
        rw [hkj]
      rw [hIdK] at hEd
      have hed_lt : e.dist < capacity := by
        have := Nat.mod_lt (j + capacity - idealIndex k capacity hCapPos) hCapPos; omega
      have hFalse := hNotFound e.dist (by omega) e (by
        have hRt : (idealIndex k capacity hCapPos + e.dist) % capacity = j := by
          have := displacement_roundtrip j (idealIndex k capacity hCapPos) capacity hCapPos
            (idealIndex_lt k capacity hCapPos) e.dist
            (by rw [Nat.mod_eq_of_lt hj]; exact hEd) hed_lt
          rwa [Nat.mod_eq_of_lt hj] at this
        simp only [hRt]; exact hSlot)
      simp [hContra] at hFalse
  | succ n ih =>
    intro idx d hD hNotFound hFuel hNone
    unfold findLoop at hNone; simp only [] at hNone
    have hPos : idx % capacity < capacity := Nat.mod_lt _ hCapPos
    split at hNone
    · -- Slot at idx % cap is none → carried_key_absent (empty slot)
      rename_i hSlotNone
      exact carried_key_absent slots capacity hLen hCapPos k d (idx % capacity) hPos
        hD hDist hPCD hNotFound (Or.inl hSlotNone)
    · -- Slot at idx % cap is some e
      rename_i e hSlot
      split at hNone
      · -- Key match → findLoop returns some, contradicts hNone
        simp at hNone
      · split at hNone
        · -- e.dist < d and key ≠ k → carried_key_absent (dist too small)
          rename_i hKeyNe hDistLt
          have hKeyF : (e.key == k) = false := by cases h : e.key == k <;> simp_all
          exact carried_key_absent slots capacity hLen hCapPos k d (idx % capacity) hPos
            hD hDist hPCD hNotFound (Or.inr ⟨e, hSlot, hDistLt, hKeyF⟩)
        · -- Continue probing: key ≠ k, e.dist ≥ d → recurse
          rename_i hKeyNe hDistGe
          have hKeyF : (e.key == k) = false := by cases h : e.key == k <;> simp_all
          have hDistGe' : ¬ e.dist < d := hDistGe
          have hd_lt : d < capacity := by
            have := Nat.mod_lt (idx % capacity + capacity -
              idealIndex k capacity hCapPos) hCapPos; omega
          -- Helper: displacement_roundtrip from d' = d
          have hDispRt : ∀ d', d' = d → (idealIndex k capacity hCapPos + d') % capacity =
              idx % capacity := by
            intro d' hd'_eq; rw [hd'_eq]
            have := displacement_roundtrip (idx % capacity)
              (idealIndex k capacity hCapPos) capacity hCapPos
              (idealIndex_lt k capacity hCapPos) d
              (by rw [Nat.mod_eq_of_lt hPos]; exact hD) hd_lt
            rwa [Nat.mod_eq_of_lt hPos] at this
          -- Helper: slot at position d has key ≠ k
          have hSlotD : ∀ d', d' = d →
              ∀ e', slots[(idealIndex k capacity hCapPos + d') % capacity]'(by
                rw [hLen]; exact Nat.mod_lt _ hCapPos) = some e' →
              (e'.key == k) = false := by
            intro d' hd'_eq e' hSlot'
            have hSlotE : slots[idx % capacity]'(by rw [hLen]; exact hPos) = some e' := by
              simp only [hDispRt d' hd'_eq] at hSlot'; exact hSlot'
            have : e' = e := Option.some.inj (hSlotE.symm.trans hSlot)
            subst this; exact hKeyF
          by_cases hSmall : d + 1 < capacity
          · -- Recurse
            have hD' : d + 1 = ((idx % capacity + 1) % capacity + capacity -
                idealIndex k capacity hCapPos) % capacity := by
              have hEd := hDist (idx % capacity) hPos e hSlot
              have := dist_step_mod (idx % capacity) (idealIndex k capacity hCapPos)
                capacity hCapPos hPos (idealIndex_lt k capacity hCapPos) d hD hSmall
              omega
            have hNotFound' : ∀ d', d' < d + 1 →
                ∀ e', slots[(idealIndex k capacity hCapPos + d') % capacity]'(by
                  rw [hLen]; exact Nat.mod_lt _ hCapPos) = some e' →
                (e'.key == k) = false := by
              intro d' hd' e' hSlot'
              by_cases hd'_lt : d' < d
              · exact hNotFound d' hd'_lt e' hSlot'
              · exact hSlotD d' (by omega) e' hSlot'
            exact ih (idx % capacity + 1) (d + 1) hD' hNotFound' (by omega) hNone
          · -- d + 1 ≥ capacity: all positions covered directly
            have hFullCov : ∀ d', d' < capacity →
                ∀ e', slots[(idealIndex k capacity hCapPos + d') % capacity]'(by
                  rw [hLen]; exact Nat.mod_lt _ hCapPos) = some e' →
                (e'.key == k) = false := by
              intro d' hd' e' hSlot'
              by_cases hd'_lt : d' < d
              · exact hNotFound d' hd'_lt e' hSlot'
              · exact hSlotD d' (by omega) e' hSlot'
            intro j hj eJ hSlotJ
            cases hContraJ : eJ.key == k with
            | false => rfl
            | true =>
              exfalso
              have hkj : eJ.key = k := eq_of_beq hContraJ
              have hEdJ := hDist j hj eJ hSlotJ
              rw [show idealIndex eJ.key capacity hCapPos =
                  idealIndex k capacity hCapPos from by rw [hkj]] at hEdJ
              have hed_lt : eJ.dist < capacity := by
                have := Nat.mod_lt (j + capacity - idealIndex k capacity hCapPos) hCapPos; omega
              have hRtJ : (idealIndex k capacity hCapPos + eJ.dist) % capacity = j := by
                have := displacement_roundtrip j (idealIndex k capacity hCapPos) capacity hCapPos
                  (idealIndex_lt k capacity hCapPos) eJ.dist
                  (by rw [Nat.mod_eq_of_lt hj]; exact hEdJ) hed_lt
                rwa [Nat.mod_eq_of_lt hj] at this
              have hSlotAtIdeal : slots[(idealIndex k capacity hCapPos + eJ.dist) % capacity]'(by
                  rw [hLen]; exact Nat.mod_lt _ hCapPos) = some eJ := by
                simp only [hRtJ]; exact hSlotJ
              have := hFullCov eJ.dist hed_lt eJ hSlotAtIdeal
              simp [hContraJ] at this

/-- backshiftLoop does not introduce new keys: if key `k` is absent from all
    slots before the loop, it remains absent afterward. -/
private theorem backshiftLoop_preserves_key_absence [BEq α]
    (fuel gapIdx : Nat)
    (slots : Array (Option (RHEntry α β)))
    (capacity : Nat) (hLen : slots.size = capacity) (hCapPos : 0 < capacity)
    (k : α)
    (hAbsent : ∀ j (hj : j < capacity) (e : RHEntry α β),
      slots[j]'(by rw [hLen]; exact hj) = some e → (e.key == k) = false) :
    ∀ j (hj : j < capacity) (e : RHEntry α β),
      (backshiftLoop fuel gapIdx slots capacity hLen hCapPos)[j]'(by
        rw [backshiftLoop_preserves_len, hLen]; exact hj) = some e →
      (e.key == k) = false := by
  induction fuel generalizing gapIdx slots hLen with
  | zero => simp [backshiftLoop]; exact hAbsent
  | succ n ih =>
    have hGapI : gapIdx % capacity < slots.size := by rw [hLen]; exact Nat.mod_lt _ hCapPos
    have hNextI : (gapIdx + 1) % capacity < slots.size := by
      rw [hLen]; exact Nat.mod_lt _ hCapPos
    intro j hj e hSlot
    match hNext : slots[(gapIdx + 1) % capacity]'hNextI with
    | none =>
      simp [backshiftLoop, hNext] at hSlot
      exact hAbsent j hj e hSlot
    | some nextE =>
      if hDist : nextE.dist == 0 then
        simp [backshiftLoop, hNext, hDist] at hSlot
        exact hAbsent j hj e hSlot
      else
        -- Backward shift: entry moved from (gapIdx+1)%cap to gapIdx%cap
        -- with dist decremented. The key is preserved (same nextE.key).
        have hDistF : (nextE.dist == 0) = false := by
          cases h : nextE.dist == 0 <;> simp_all
        simp only [backshiftLoop, hNext, hDistF] at hSlot
        simp only [show (false = true) ↔ False from ⟨Bool.noConfusion, False.elim⟩,
          ite_false] at hSlot
        -- The intermediate array has the same keys (nextE.key moved, nextI cleared)
        have hLen2 : ((slots.set (gapIdx % capacity)
            (some { nextE with dist := nextE.dist - 1 }) hGapI).set
            ((gapIdx + 1) % capacity) none
            (by rw [Array.size_set]; exact hNextI)).size = capacity := by
          rw [Array.size_set, Array.size_set]; exact hLen
        have hAbsent2 : ∀ j (hj : j < capacity) (e : RHEntry α β),
            ((slots.set (gapIdx % capacity)
              (some { nextE with dist := nextE.dist - 1 }) hGapI).set
              ((gapIdx + 1) % capacity) none
              (by rw [Array.size_set]; exact hNextI))[j]'(by
                rw [Array.size_set, Array.size_set, hLen]; exact hj) = some e →
            (e.key == k) = false := by
          intro a ha ea hA
          simp only [Array.getElem_set] at hA
          split at hA
          · simp at hA  -- nextI set to none
          · split at hA
            · -- gapIdx set to {nextE with dist := nextE.dist - 1}
              have : ea = { nextE with dist := nextE.dist - 1 } := Option.some.inj hA.symm
              rw [this]; simp only
              -- nextE.key was in the original table at (gapIdx+1) % cap
              exact hAbsent ((gapIdx + 1) % capacity) (Nat.mod_lt _ hCapPos) nextE hNext
            · exact hAbsent a ha ea hA
        exact ih ((gapIdx + 1) % capacity) _ hLen2 hAbsent2 j hj e hSlot

/-- If `findLoop` returns `some idx`, then `slots[idx%cap]` has an entry
    with `key == k`. Proved by fuel induction. -/
private theorem findLoop_some_has_key [BEq α] [Hashable α] [LawfulBEq α]
    (fuel idx : Nat) (k : α) (d : Nat)
    (slots : Array (Option (RHEntry α β)))
    (capacity : Nat) (hLen : slots.size = capacity) (hCapPos : 0 < capacity)
    (result : Nat)
    (hResult : findLoop fuel idx k d slots capacity hLen hCapPos = some result) :
    ∃ e : RHEntry α β,
      slots[result % capacity]'(by rw [hLen]; exact Nat.mod_lt _ hCapPos) = some e ∧
      (e.key == k) = true := by
  induction fuel generalizing idx d with
  | zero => simp [findLoop] at hResult
  | succ n ih =>
    unfold findLoop at hResult; simp only [] at hResult
    have hIdx : idx % capacity < slots.size := by rw [hLen]; exact Nat.mod_lt _ hCapPos
    split at hResult
    · -- none: findLoop returns none, contradicts hResult
      simp at hResult
    · rename_i e hSlot
      split at hResult
      · -- Key match: result = idx%cap, entry is e with e.key == k
        rename_i hKeyMatch
        have hRes : result = idx % capacity := Option.some.inj hResult.symm
        have hModEq : result % capacity = idx % capacity := by
          rw [hRes, Nat.mod_eq_of_lt (Nat.mod_lt _ hCapPos)]
        have hSlotEq := getElem_idx_eq slots
          (by rw [hLen]; exact Nat.mod_lt _ hCapPos) hIdx hModEq
        exact ⟨e, hSlotEq ▸ hSlot, hKeyMatch⟩
      · split at hResult
        · -- e.dist < d: findLoop returns none, contradicts hResult
          simp at hResult
        · -- Continue: recurse
          exact ih (idx % capacity + 1) (d + 1) hResult

/-- Key `k` is absent from the erased table: after `erase k`, no slot
    contains an entry with key `k`. -/
private theorem erase_removes_key [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (k : α) (hExt : t.invExt) :
    ∀ j (hj : j < (t.erase k).capacity) (e : RHEntry α β),
      (t.erase k).slots[j]'(by rw [(t.erase k).hSlotsLen]; exact hj) = some e →
      (e.key == k) = false := by
  intro j hj e hSlot
  -- Unfold erase and case-split on findLoop result
  unfold RHTable.erase at hSlot hj
  simp only [] at hSlot hj
  -- let start := idealIndex k t.capacity t.hCapPos
  match hFind : findLoop t.capacity (idealIndex k t.capacity t.hCapPos) k 0
      t.slots t.capacity t.hSlotsLen t.hCapPos with
  | none =>
    -- erase returns t unchanged; key k was already absent
    simp only [hFind] at hSlot hj
    have hAbsent := findLoop_none_implies_absent t.capacity
      (idealIndex k t.capacity t.hCapPos) k 0
      t.slots t.capacity t.hSlotsLen t.hCapPos
      hExt.2.1 hExt.2.2.2
      (by simp [idealIndex]) (by intro d' hd'; omega) (by omega) hFind
    exact hAbsent j hj e hSlot
  | some idx =>
    simp only [hFind] at hSlot hj
    -- findLoop found key k at idx; slots[idx%cap] has entry with key == k
    have ⟨eFound, hSlotFound, hKeyFound⟩ := findLoop_some_has_key t.capacity
      (idealIndex k t.capacity t.hCapPos) k 0
      t.slots t.capacity t.hSlotsLen t.hCapPos idx hFind
    have hIdxI : idx % t.capacity < t.slots.size := by
      rw [t.hSlotsLen]; exact Nat.mod_lt _ t.hCapPos
    -- Key k is absent from slots.set(idx%cap, none): the only slot with key k was idx%cap
    -- (by noDupKeys), and that slot is now none.
    have hLen' : (t.slots.set (idx % t.capacity) none hIdxI).size = t.capacity := by
      rw [Array.size_set]; exact t.hSlotsLen
    have hAbsent' : ∀ a (ha : a < t.capacity) (ea : RHEntry α β),
        (t.slots.set (idx % t.capacity) none hIdxI)[a]'(by rw [hLen']; exact ha) = some ea →
        (ea.key == k) = false := by
      intro a ha ea hA
      simp only [Array.getElem_set] at hA
      split at hA
      · simp at hA  -- slot set to none, contradiction
      · -- a ≠ idx%cap: ea from original slots
        rename_i hNeq
        cases hc : ea.key == k with
        | false => rfl
        | true =>
          exfalso
          -- ea.key == k and eFound.key == k, so ea.key == eFound.key
          have hBoth : (ea.key == eFound.key) = true := by
            rw [eq_of_beq hc, eq_of_beq hKeyFound]; exact BEq.refl k
          have := hExt.2.2.1 a (idx % t.capacity) ha (Nat.mod_lt _ t.hCapPos)
            ea eFound hA hSlotFound hBoth
          exact hNeq this.symm
    -- backshiftLoop preserves key absence
    exact backshiftLoop_preserves_key_absence t.capacity idx
      (t.slots.set (idx % t.capacity) none hIdxI) t.capacity hLen' t.hCapPos
      k hAbsent' j hj e hSlot

/-- Modular displacement roundtrip: if `d = (p + cap - h) % cap` where
    `p < cap` and `h < cap` and `d < cap`, then `(h + d) % cap = p`. -/
private theorem displacement_roundtrip'
    (p h cap : Nat) (hCapPos : 0 < cap) (hp : p < cap) (hh : h < cap)
    (d : Nat) (hD : d = (p + cap - h) % cap) (hd : d < cap) :
    (h + d) % cap = p := by
  subst hD
  by_cases hge : p ≥ h
  · have hval : (p + cap - h) % cap = p - h := by
      rw [show p + cap - h = (p - h) + cap from by omega,
          Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hval, show h + (p - h) = p from by omega, Nat.mod_eq_of_lt hp]
  · simp only [Nat.not_le] at hge
    have hval : (p + cap - h) % cap = p + cap - h :=
      Nat.mod_eq_of_lt (by omega)
    rw [hval, show h + (p + cap - h) = p + cap from by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hp]

/-- If a table satisfies `distCorrect`, `PCD`, and `noDupKeys`, and there exists
    a position `p` with `slots[p] = some e` where `e.key == k = true` and
    `e.value = v`, then `getLoop fuel idx k d` returns `some v` whenever
    `d ≤ e.dist` and `e.dist - d < fuel` and `d` tracks the displacement. -/
private theorem getLoop_finds_present [BEq α] [Hashable α] [LawfulBEq α]
    (fuel : Nat) (idx : Nat) (k : α) (d : Nat)
    (slots : Array (Option (RHEntry α β)))
    (capacity : Nat) (hLen : slots.size = capacity) (hCapPos : 0 < capacity)
    (p : Nat) (hp : p < capacity) (e : RHEntry α β)
    (hSlotP : slots[p]'(hLen ▸ hp) = some e)
    (hKey : (e.key == k) = true) (hVal : e.value = v)
    (hDist : ∀ j (hj : j < capacity) (e' : RHEntry α β),
      slots[j]'(hLen ▸ hj) = some e' →
      e'.dist = (j + capacity - idealIndex e'.key capacity hCapPos) % capacity)
    (hPCD : probeChainDominant slots capacity hLen hCapPos)
    (hNoDup : ∀ i j (hi : i < capacity) (hj : j < capacity)
      (ei ej : RHEntry α β),
      slots[i]'(hLen ▸ hi) = some ei →
      slots[j]'(hLen ▸ hj) = some ej →
      (ei.key == ej.key) = true → i = j)
    (hD : d = (idx % capacity + capacity -
      idealIndex k capacity hCapPos) % capacity)
    (hFuel : e.dist - d < fuel)
    (hDLe : d ≤ e.dist) :
    getLoop fuel idx k d slots capacity hLen hCapPos = some v := by
  induction fuel generalizing idx d with
  | zero => simp at hFuel hDLe ⊢ <;> omega
  | succ n ih =>
    unfold getLoop; simp only []
    have hIdxMod : idx % capacity < capacity := Nat.mod_lt _ hCapPos
    have hIdxS : idx % capacity < slots.size := by rw [hLen]; exact hIdxMod
    have hd_lt_cap : d < capacity := by
      have := Nat.mod_lt (idx % capacity + capacity -
        idealIndex k capacity hCapPos) hCapPos; omega
    -- e.dist is the displacement of the target from ideal(k)
    have hKeyEq : idealIndex e.key capacity hCapPos = idealIndex k capacity hCapPos := by
      rw [eq_of_beq hKey]
    have hEDist := hDist p hp e hSlotP
    rw [hKeyEq] at hEDist
    have hdk_lt : e.dist < capacity := by
      have := Nat.mod_lt (p + capacity - idealIndex k capacity hCapPos) hCapPos; omega
    -- (ideal(k) + d) % cap = idx % cap
    have hRound : (idealIndex k capacity hCapPos + d) % capacity = idx % capacity :=
      displacement_roundtrip' (idx % capacity) (idealIndex k capacity hCapPos) capacity
        hCapPos hIdxMod (idealIndex_lt k capacity hCapPos) d hD hd_lt_cap
    -- (ideal(k) + e.dist) % cap = p
    have hpRound : (idealIndex k capacity hCapPos + e.dist) % capacity = p :=
      displacement_roundtrip' p (idealIndex k capacity hCapPos) capacity
        hCapPos hp (idealIndex_lt k capacity hCapPos) e.dist hEDist hdk_lt
    by_cases hDeq : d = e.dist
    · -- At the target: idx % cap = p, so slots[idx%cap] = slots[p] = some e
      have hIdxP : idx % capacity = p := by
        have : (idealIndex k capacity hCapPos + d) % capacity =
               (idealIndex k capacity hCapPos + e.dist) % capacity := by rw [hDeq]
        rw [hRound, hpRound] at this; exact this
      have hSlotEq := getElem_idx_eq slots hIdxS (hLen ▸ hp) hIdxP
      rw [hSlotEq, hSlotP]; simp only [hKey, ite_true, hVal]
    · -- d < e.dist: PCD gives occupied slot at idx%cap with dist ≥ d
      have hDLt : d < e.dist := by omega
      have ⟨e', he', hge'⟩ := hPCD p hp e hSlotP d hDLt
      have hPosEq : (idealIndex e.key capacity hCapPos + d) % capacity = idx % capacity := by
        rw [hKeyEq]; exact hRound
      have he'Idx := getElem_idx_eq slots
        (by rw [hLen]; exact Nat.mod_lt _ hCapPos) hIdxS hPosEq
      rw [he'Idx] at he'
      -- slots[idx%cap] = some e' with e'.dist ≥ d; resolve the match
      rw [he']
      -- e'.key ≠ k (otherwise idx%cap = p → d = e.dist, contradiction)
      have hKeyNe : (e'.key == k) = false := by
        cases hc : e'.key == k with
        | false => rfl
        | true =>
          exfalso
          have hBothK : (e'.key == e.key) = true := by
            rw [eq_of_beq hc, eq_of_beq hKey]; exact BEq.refl k
          have hIdxEqP := hNoDup (idx % capacity) p hIdxMod hp e' e he' hSlotP hBothK
          rw [hIdxEqP] at hD; exact hDeq (hD.trans hEDist.symm)
      simp only [hKeyNe]
      -- e'.dist ≥ d so the dist < d branch is false
      have hDistGe : ¬(e'.dist < d) := by omega
      simp only [hDistGe, ite_false]
      -- Recursive case with advanced position
      have hD' : d + 1 = ((idx % capacity + 1) % capacity + capacity -
          idealIndex k capacity hCapPos) % capacity :=
        dist_step_mod (idx % capacity) (idealIndex k capacity hCapPos) capacity
          hCapPos hIdxMod (idealIndex_lt k capacity hCapPos) d hD (by omega)
      exact ih (idx % capacity + 1) (d + 1) hD' (by omega) (by omega)

/-- `insertLoop` never modifies slots unreachable within its fuel window.
    If position `j` cannot be reached from `idx` in fewer than `fuel` steps
    (modular), then `slots'[j] = slots[j]`. -/
private theorem insertLoop_preserves_slot [BEq α] [Hashable α] [LawfulBEq α]
    (fuel : Nat) (idx : Nat) (k : α) (v : β) (d : Nat)
    (slots : Array (Option (RHEntry α β)))
    (capacity : Nat) (hLen : slots.size = capacity) (hCapPos : 0 < capacity)
    (j : Nat) (hj : j < capacity)
    (hNR : ∀ s, s < fuel → (idx + s) % capacity ≠ j) :
    (insertLoop fuel idx k v d slots capacity hLen hCapPos).1[j]'(by
      rw [insertLoop_preserves_len, hLen]; exact hj)
    = slots[j]'(by rw [hLen]; exact hj) := by
  induction fuel generalizing idx k v d slots hLen with
  | zero => simp [insertLoop]
  | succ n ih =>
    have hIdx : idx % capacity < slots.size := by rw [hLen]; exact Nat.mod_lt _ hCapPos
    have hjNe : idx % capacity ≠ j := by
      have := hNR 0 (by omega); simp at this; exact this
    cases hSlot : slots[idx % capacity]'hIdx with
    | none =>
      simp only [insertLoop, hSlot]
      rw [Array.getElem_set]; simp [hjNe]
    | some e =>
      unfold insertLoop; simp only []; simp only [hSlot]
      if hKey : e.key == k then
        simp only [hKey, ite_true]
        rw [Array.getElem_set]; simp [hjNe]
      else if hRH : e.dist < d then
        simp only [hKey, hRH, ite_true]
        have hLen' : (slots.set (idx % capacity) (some ⟨k, v, d⟩) hIdx).size = capacity := by
          rw [Array.size_set]; exact hLen
        have hNR' : ∀ s, s < n → (idx % capacity + 1 + s) % capacity ≠ j := by
          intro s hs
          have h := hNR (s + 1) (by omega)
          rw [show idx % capacity + 1 + s = idx % capacity + (s + 1) from by omega,
              mod_add_mod_eq]; exact h
        exact (ih (idx % capacity + 1) e.key e.value (e.dist + 1) _ hLen' hNR').trans
          (by rw [Array.getElem_set]; simp [hjNe])
      else
        simp only [hKey, ite_false, hRH, ite_false]
        have hNR' : ∀ s, s < n → (idx % capacity + 1 + s) % capacity ≠ j := by
          intro s hs
          have h := hNR (s + 1) (by omega)
          rw [show idx % capacity + 1 + s = idx % capacity + (s + 1) from by omega,
              mod_add_mod_eq]; exact h
        exact ih (idx % capacity + 1) k v (d + 1) slots hLen hNR'

/-- After `insertLoop` with fuel = capacity and d = 0, the result
    contains an entry with `key == k = true` and `value = v` at some position,
    provided the table has a reachable empty slot within the probe window. -/
private theorem insertLoop_places_key [BEq α] [Hashable α] [LawfulBEq α]
    (fuel : Nat) (idx : Nat) (k : α) (v : β) (d : Nat)
    (slots : Array (Option (RHEntry α β)))
    (capacity : Nat) (hLen : slots.size = capacity) (hCapPos : 0 < capacity)
    (hBound : d + fuel ≤ capacity)
    (hRoom : ∃ s, s < fuel ∧
      slots[(idx + s) % capacity]'(by rw [hLen]; exact Nat.mod_lt _ hCapPos) = none) :
    ∃ p, ∃ hp : p < capacity,
      ∃ e : RHEntry α β,
        (insertLoop fuel idx k v d slots capacity hLen hCapPos).1[p]'(by
          rw [insertLoop_preserves_len, hLen]; exact hp) = some e
        ∧ (e.key == k) = true ∧ e.value = v := by
  induction fuel generalizing idx k v d slots hLen with
  | zero => obtain ⟨s, hs, _⟩ := hRoom; omega
  | succ n ih =>
    have hIdx : idx % capacity < slots.size := by rw [hLen]; exact Nat.mod_lt _ hCapPos
    have hIdxCap : idx % capacity < capacity := Nat.mod_lt _ hCapPos
    cases hSlot : slots[idx % capacity]'hIdx with
    | none =>
      unfold insertLoop; simp only []; simp only [hSlot]
      exact ⟨idx % capacity, hIdxCap, ⟨k, v, d⟩,
        by simp, BEq.refl k, rfl⟩
    | some e =>
      simp only [insertLoop, hSlot]
      by_cases hKey : e.key == k
      · simp only [hKey, ite_true]
        exact ⟨idx % capacity, hIdxCap, { e with value := v },
          by simp, hKey, rfl⟩
      · simp only [show (e.key == k) = false from by simp [hKey]]
        -- Room at (idx+s)%cap is none. s ≥ 1 since idx%cap is some e (not none).
        obtain ⟨s, hs, hRoomNone⟩ := hRoom
        have hs_pos : 1 ≤ s := by
          by_cases h0 : s = 0
          · exfalso; subst h0
            have hEq : (idx + 0) % capacity = idx % capacity := by simp
            have := getElem_idx_eq slots (by rw [hLen]; exact Nat.mod_lt _ hCapPos) hIdx hEq
            rw [this] at hRoomNone; rw [hSlot] at hRoomNone; exact absurd hRoomNone (by simp)
          · omega
        -- Position (idx+s)%cap ≠ idx%cap since 1 ≤ s < capacity
        have hNeq : (idx + s) % capacity ≠ idx % capacity := by
          intro heq
          have hIdxM := Nat.mod_lt idx hCapPos
          have hsMod : s % capacity = s := Nat.mod_eq_of_lt (by omega)
          -- (idx + s) % cap = idx % cap. Rewrite using mod_add_mod_eq:
          -- (idx%cap + s) % cap = (idx + s) % cap = idx % cap
          have h1 : (idx % capacity + s) % capacity = idx % capacity := by
            rw [mod_add_mod_eq]; exact heq
          by_cases hWrap : idx % capacity + s < capacity
          · rw [Nat.mod_eq_of_lt hWrap] at h1; omega
          · rw [show idx % capacity + s = (idx % capacity + s - capacity) + capacity
              from by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : idx % capacity + s - capacity < capacity)] at h1
            omega
        by_cases hRH : e.dist < d
        · simp only [ite_eq_left hRH]
          -- Robin Hood swap: insert displaced e into set array
          have hLen' : (slots.set (idx % capacity) (some ⟨k, v, d⟩) hIdx).size =
              capacity := by rw [Array.size_set]; exact hLen
          -- Room for IH: at (idx%cap+1+(s-1))%cap in the set array = none
          have hPosEq : (idx % capacity + 1 + (s - 1)) % capacity =
              (idx + s) % capacity := by
            rw [show idx % capacity + 1 + (s - 1) = idx % capacity + s from by omega]
            rw [mod_add_mod_eq]
          have hRoomIH : (slots.set (idx % capacity) (some ⟨k, v, d⟩) hIdx)[
              (idx % capacity + 1 + (s - 1)) % capacity]'(by
                rw [Array.size_set, hLen]; exact Nat.mod_lt _ hCapPos)
              = none := by
            have hEq := getElem_idx_eq
              (slots.set (idx % capacity) (some ⟨k, v, d⟩) hIdx)
              (by rw [Array.size_set, hLen]; exact Nat.mod_lt _ hCapPos)
              (by rw [Array.size_set, hLen]; exact Nat.mod_lt _ hCapPos)
              hPosEq
            rw [hEq]; simp only [Array.getElem_set]
            split
            · rename_i hAbs; exact absurd hAbs.symm hNeq
            · exact hRoomNone
          -- The entry ⟨k, v, d⟩ is at idx%cap in the set array.
          -- It survives the recursive insertLoop (starts at idx%cap+1, can't reach idx%cap).
          have hNR : ∀ s', s' < n → (idx % capacity + 1 + s') % capacity ≠ idx % capacity := by
            intro s' hs'
            intro heq'
            -- (idx%cap + 1 + s') % cap = idx%cap → (1 + s') % cap = 0
            have h1 : (idx % capacity + (1 + s')) % capacity = idx % capacity := by
              rw [show idx % capacity + 1 + s' = idx % capacity + (1 + s') from by omega] at heq'
              exact heq'
            have hIdxM := Nat.mod_lt idx hCapPos
            have hSmall : 1 + s' < capacity := by omega
            rw [show idx % capacity + (1 + s') = idx % capacity + (1 + s') from rfl] at h1
            by_cases hW : idx % capacity + (1 + s') < capacity
            · rw [Nat.mod_eq_of_lt hW] at h1; omega
            · rw [show idx % capacity + (1 + s') =
                (idx % capacity + (1 + s') - capacity) + capacity from by omega,
                Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at h1; omega
          have hPreserved := insertLoop_preserves_slot n
            (idx % capacity + 1) e.key e.value (e.dist + 1)
            (slots.set (idx % capacity) (some ⟨k, v, d⟩) hIdx)
            capacity hLen' hCapPos (idx % capacity) hIdxCap hNR
          -- Set array has ⟨k, v, d⟩ at idx%cap
          have hSetEntry : (slots.set (idx % capacity) (some ⟨k, v, d⟩) hIdx)[
              idx % capacity]'(by rw [Array.size_set]; exact hIdx) =
              some ⟨k, v, d⟩ := by simp
          -- After insertLoop, still there
          refine ⟨idx % capacity, hIdxCap, ⟨k, v, d⟩, ?_, BEq.refl k, rfl⟩
          -- Simplify remaining if-then-else from key check
          simp only [Bool.false_eq_true, ite_false]
          rw [hPreserved]; exact hSetEntry
        · simp only [ite_eq_right hRH]
          -- Continue probing: same array, advance position
          have hPosEq : (idx % capacity + 1 + (s - 1)) % capacity =
              (idx + s) % capacity := by
            rw [show idx % capacity + 1 + (s - 1) = idx % capacity + s from by omega]
            rw [mod_add_mod_eq]
          have hRoomIH : slots[(idx % capacity + 1 + (s - 1)) % capacity]'(by
              rw [hLen]; exact Nat.mod_lt _ hCapPos) = none := by
            rw [getElem_idx_eq slots
              (by rw [hLen]; exact Nat.mod_lt _ hCapPos)
              (by rw [hLen]; exact Nat.mod_lt _ hCapPos)
              hPosEq]
            exact hRoomNone
          exact ih (idx % capacity + 1) k v (d + 1) slots hLen (by omega)
            ⟨s - 1, by omega, hRoomIH⟩

/-- If `countP isSome < length`, some element is `none`. -/
private theorem list_exists_none_of_countP_lt :
    ∀ (l : List (Option γ)),
    l.countP (·.isSome) < l.length →
    ∃ i, ∃ hi : i < l.length, l.get ⟨i, hi⟩ = none
  | [], h => by simp at h
  | none :: _, _ => ⟨0, by simp, rfl⟩
  | some a :: tl, h => by
    have hLen : (some a :: tl).length = tl.length + 1 := rfl
    have hCnt : (some a :: tl).countP (·.isSome) = tl.countP (·.isSome) + 1 := by
      simp
    rw [hLen, hCnt] at h
    have hTl : tl.countP (·.isSome) < tl.length := by omega
    have ⟨i, hi, hNone⟩ := list_exists_none_of_countP_lt tl hTl
    exact ⟨i + 1, by omega, by simp only [List.get_cons_succ]; exact hNone⟩

/-- If `countOccupied slots < capacity`, there exists an empty slot. -/
private theorem exists_empty_slot
    (slots : Array (Option (RHEntry α β))) (cap : Nat)
    (hLen : slots.size = cap) (_hCapPos : 0 < cap)
    (hLt : countOccupied slots < cap) :
    ∃ j, ∃ hj : j < cap, slots[j]'(hLen ▸ hj) = none := by
  have hLL : slots.toList.length = cap := by rw [Array.length_toList, hLen]
  have hCntLt : slots.toList.countP (·.isSome) < slots.toList.length := by
    unfold countOccupied at hLt; rw [hLL]; exact hLt
  have ⟨i, hi, hNone⟩ := list_exists_none_of_countP_lt slots.toList hCntLt
  have hI : i < cap := hLL ▸ hi
  have hIS : i < slots.size := hLen ▸ hI
  refine ⟨i, hI, ?_⟩
  have : slots.toList.get ⟨i, hi⟩ = slots[i]'hIS := by
    simp [Array.getElem_toList]
  rwa [this] at hNone

/-- Any position is reachable from any starting index within `cap` steps. -/
private theorem position_reachable
    (idx j cap : Nat) (hCapPos : 0 < cap) (hj : j < cap) :
    ∃ s, s < cap ∧ (idx + s) % cap = j := by
  -- s = (j + cap - idx % cap) % cap works
  refine ⟨(j + cap - idx % cap) % cap, Nat.mod_lt _ hCapPos, ?_⟩
  have hm := Nat.mod_lt idx hCapPos
  by_cases hge : j ≥ idx % cap
  · have hb1 : j - idx % cap < cap := by omega
    have hb2 : idx % cap + (j - idx % cap) < cap := by omega
    rw [show j + cap - idx % cap = (j - idx % cap) + cap from by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hb1]
    rw [← mod_add_mod_eq, show idx % cap + (j - idx % cap) = j from by omega,
        Nat.mod_eq_of_lt hj]
  · simp only [Nat.not_le] at hge
    have hb1 : j + cap - idx % cap < cap := by omega
    rw [Nat.mod_eq_of_lt hb1, ← mod_add_mod_eq]
    by_cases hlt : idx % cap + (j + cap - idx % cap) < cap
    · omega
    · simp only [Nat.not_lt] at hlt
      have hb2 : idx % cap + (j + cap - idx % cap) - cap < cap := by omega
      rw [show idx % cap + (j + cap - idx % cap) =
        (idx % cap + (j + cap - idx % cap) - cap) + cap from by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hb2]
      omega

/-- Resize size is bounded by the number of slots processed (≤ t.capacity). -/
private theorem resize_size_le_capacity [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) : t.resize.size ≤ t.capacity :=
  t.hSlotsLen ▸ (show t.resize.size ≤ t.slots.size from by
    unfold RHTable.resize RHTable.fold
    exact Array.foldl_induction
      (motive := fun (idx : Nat) (acc : RHTable α β) => acc.size ≤ idx)
      (Nat.le_refl 0)
      (fun i acc hAcc => by
        split
        · exact Nat.le_succ_of_le hAcc
        · exact Nat.le_trans (acc.insertNoResize_size_le _ _)
            (Nat.succ_le_succ hAcc)))

/-- After `insert k v`, the result table contains key k with value v. -/
private theorem insert_has_key [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (k : α) (v : β) (hExt : t.invExt) :
    ∃ p, ∃ hp : p < (t.insert k v).capacity,
      ∃ e : RHEntry α β,
        (t.insert k v).slots[p]'((t.insert k v).hSlotsLen ▸ hp) = some e
        ∧ (e.key == k) = true ∧ e.value = v := by
  -- Unfold insert: t.insert k v = t'.insertNoResize k v where t' may be resized
  unfold RHTable.insert
  -- Case split on whether resize happens
  split
  · -- Resize case: t' = t.resize
    rename_i hResize
    let t' := t.resize
    have ht'_def : t' = t.resize := rfl
    -- t'.invExt holds
    have hExt' := t.resize_preserves_invExt
    rw [← ht'_def] at hExt'
    -- t' has size ≤ old capacity < 2 * old capacity = t'.capacity
    have hSizeLt : t'.size < t'.capacity := by
      have hSB := hExt'.1.sizeBound
      have hResizeCap : t'.capacity = t.capacity * 2 := t.resize_fold_capacity
      rw [ht'_def, hResizeCap]
      have hRSL := resize_size_le_capacity t
      have hCP := t.hCapPos
      -- t.resize.size ≤ t.capacity < 2 * t.capacity (since capacity > 0)
      omega
    -- There exists an empty slot in t'
    have ⟨j, hj, hjNone⟩ := exists_empty_slot t'.slots t'.capacity t'.hSlotsLen t'.hCapPos
      (by rw [← hExt'.1.sizeCount]; exact hSizeLt)
    -- That slot is reachable from idealIndex k within capacity steps
    have ⟨s, hs, hsEq⟩ := position_reachable (idealIndex k t'.capacity t'.hCapPos) j
      t'.capacity t'.hCapPos hj
    -- Build hRoom for insertLoop_places_key
    have hRoom : ∃ s, s < t'.capacity ∧
        t'.slots[(idealIndex k t'.capacity t'.hCapPos + s) % t'.capacity]'(by
          rw [t'.hSlotsLen]; exact Nat.mod_lt _ t'.hCapPos) = none :=
      ⟨s, hs, by simp only [hsEq]; exact hjNone⟩
    -- Apply insertLoop_places_key
    unfold RHTable.insertNoResize; simp only []
    exact insertLoop_places_key t'.capacity
      (idealIndex k t'.capacity t'.hCapPos) k v 0
      t'.slots t'.capacity t'.hSlotsLen t'.hCapPos
      (by omega) hRoom
  · -- No resize case: t' = t
    rename_i hNR
    by_cases hF : t.findsKey k = true
    · -- A found key is rewritten in its slot, at any load.
      have hFound := hF
      unfold RHTable.findsKey at hFound
      rw [decide_eq_true_eq] at hFound
      obtain ⟨e, he, hek⟩ := findIdxLoop_key _ _ _ _ _ _ _ _ hFound
      refine ⟨_, hFound, { e with value := v }, ?_, hek, rfl⟩
      have h1 : (t.insertNoResize k v).slots[findIdxLoop t.capacity
          (idealIndex k t.capacity t.hCapPos) k 0 t.slots t.capacity t.hSlotsLen
          t.hCapPos]? = some (some { e with value := v }) := by
        rw [RHTable.insertNoResize_slots_of_findsKey v hF, Array.getElem?_modify, ite_eq_left rfl,
          he]
        rfl
      rw [Array.getElem?_eq_getElem (by rw [(t.insertNoResize k v).hSlotsLen]; exact hFound)]
        at h1
      exact Option.some.inj h1
    have hNoResize : ¬ t.size * 4 ≥ t.capacity * 3 := fun hL =>
      hNR (by simp [RHTable.resizeDue, hF]; omega)
    simp only [Nat.not_le] at hNoResize
    -- t.size * 4 < t.capacity * 3, so t.size < t.capacity
    have hSizeLt : t.size < t.capacity := by
      have := hExt.1.sizeBound; omega
    have ⟨j, hj, hjNone⟩ := exists_empty_slot t.slots t.capacity t.hSlotsLen t.hCapPos
      (by rw [← hExt.1.sizeCount]; exact hSizeLt)
    have ⟨s, hs, hsEq⟩ := position_reachable (idealIndex k t.capacity t.hCapPos) j
      t.capacity t.hCapPos hj
    have hRoom : ∃ s, s < t.capacity ∧
        t.slots[(idealIndex k t.capacity t.hCapPos + s) % t.capacity]'(by
          rw [t.hSlotsLen]; exact Nat.mod_lt _ t.hCapPos) = none :=
      ⟨s, hs, by simp only [hsEq]; exact hjNone⟩
    unfold RHTable.insertNoResize; simp only []
    exact insertLoop_places_key t.capacity
      (idealIndex k t.capacity t.hCapPos) k v 0
      t.slots t.capacity t.hSlotsLen t.hCapPos
      (by omega) hRoom

/-- N2-E1: After inserting key `k` with value `v`, looking up `k` returns `v`.
    This is the fundamental correctness theorem for Robin Hood insertion.

    **U8-E/U-M35: Hash collision assumption.** This theorem (and its companion
    `get_after_erase_eq`) rely on `LawfulBEq α`, which ensures that `BEq`
    agrees with propositional equality. The proofs do NOT assume absence of
    hash collisions — Robin Hood open addressing handles collisions correctly
    via probe-chain displacement. However, the `Hashable` instance is assumed
    to be deterministic (same key always produces the same hash). Hash
    collision resistance is not formally modeled because the kernel uses typed
    identifiers (`ObjId`, `ThreadId`, `SlotRef`, etc.) as keys, which are
    system-assigned monotonic IDs — not adversary-controlled inputs. For
    adversarial key sets, a collision-resistant hash function would be needed,
    but this is outside the kernel's threat model.
    X5-I (L-7): Confirmed v0.22.17 audit — hash collision DoS is theoretical
    only. Kernel-internal usage with system-assigned monotonic IDs prevents
    adversary-controlled key selection. -/
theorem RHTable.get_after_insert_eq [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (k : α) (v : β) (hExt : t.invExt) :
    (t.insert k v).get? k = some v := by
  -- The result table satisfies invExt
  have hInsExt := t.insert_preserves_invExt k v hExt
  -- Key k, value v exists in the result table (via insert_has_key below)
  have ⟨p, hp, e, hSlotP, hKeyE, hValE⟩ := insert_has_key t k v hExt
  -- Unfold get? and apply getLoop_finds_present
  unfold RHTable.get?
  have hDistE := hInsExt.2.1 p hp e hSlotP
  have hKeyEq : idealIndex e.key (t.insert k v).capacity (t.insert k v).hCapPos
      = idealIndex k (t.insert k v).capacity (t.insert k v).hCapPos := by
    rw [eq_of_beq hKeyE]
  rw [hKeyEq] at hDistE
  have hdk_lt : e.dist < (t.insert k v).capacity := by
    have := Nat.mod_lt (p + (t.insert k v).capacity -
      idealIndex k (t.insert k v).capacity (t.insert k v).hCapPos) (t.insert k v).hCapPos
    omega
  exact getLoop_finds_present (t.insert k v).capacity
    (idealIndex k (t.insert k v).capacity (t.insert k v).hCapPos)
    k 0 (t.insert k v).slots (t.insert k v).capacity
    (t.insert k v).hSlotsLen (t.insert k v).hCapPos
    p hp e hSlotP hKeyE hValE
    hInsExt.2.1 hInsExt.2.2.2 hInsExt.2.2.1
    (by simp [Nat.mod_eq_of_lt (idealIndex_lt k _ _)])
    (by omega) (by omega)

/-- If `getLoop` returns `some val`, there is a slot with a matching entry. -/
private theorem getLoop_some_implies_entry [BEq α] [Hashable α] [LawfulBEq α]
    (fuel idx : Nat) (k : α) (d : Nat)
    (slots : Array (Option (RHEntry α β)))
    (capacity : Nat) (hLen : slots.size = capacity) (hCapPos : 0 < capacity)
    (val : β)
    (hGet : getLoop fuel idx k d slots capacity hLen hCapPos = some val) :
    ∃ p, ∃ hp : p < capacity, ∃ e : RHEntry α β,
      slots[p]'(hLen ▸ hp) = some e ∧ (e.key == k) = true ∧ e.value = val := by
  induction fuel generalizing idx d with
  | zero => simp [getLoop] at hGet
  | succ n ih =>
    unfold getLoop at hGet; simp only [] at hGet
    have hIdx : idx % capacity < slots.size := by rw [hLen]; exact Nat.mod_lt _ hCapPos
    split at hGet
    · simp at hGet
    · rename_i e hSlot
      if hKey : e.key == k then
        simp [hKey] at hGet
        exact ⟨idx % capacity, Nat.mod_lt _ hCapPos, e, hSlot, hKey, hGet⟩
      else if hDist : e.dist < d then
        simp [hKey, hDist] at hGet
      else
        simp only [hKey, ite_false, hDist, ite_false] at hGet
        exact ih (idx % capacity + 1) (d + 1) hGet

/-- Every entry in the output of `insertLoop` either has (key = kIns, value = vIns)
    or has the same key and value as some entry in the input slots.
    (The `dist` field may differ due to Robin Hood displacement.) -/
theorem insertLoop_output_source [BEq α] [Hashable α] [LawfulBEq α]
    (fuel idx : Nat) (kIns : α) (vIns : β) (d : Nat)
    (slots : Array (Option (RHEntry α β)))
    (capacity : Nat) (hLen : slots.size = capacity) (hCapPos : 0 < capacity) :
    ∀ j (hj : j < capacity) (e : RHEntry α β),
      (insertLoop fuel idx kIns vIns d slots capacity hLen hCapPos).1[j]'(by
        rw [insertLoop_preserves_len, hLen]; exact hj) = some e →
      ((e.key == kIns) = true ∧ e.value = vIns) ∨
      (∃ q, ∃ hq : q < capacity, ∃ eOrig : RHEntry α β,
        slots[q]'(hLen ▸ hq) = some eOrig ∧ eOrig.key = e.key ∧ eOrig.value = e.value) := by
  induction fuel generalizing idx kIns vIns d slots hLen with
  | zero =>
    intro j hj e hSlot; simp [insertLoop] at hSlot
    exact Or.inr ⟨j, hj, e, hSlot, rfl, rfl⟩
  | succ n ih =>
    have hIdx : idx % capacity < slots.size := by rw [hLen]; exact Nat.mod_lt _ hCapPos
    intro j hj e hSlotR
    cases hSlot : slots[idx % capacity]'hIdx with
    | none =>
      simp only [insertLoop, hSlot] at hSlotR
      simp only [Array.getElem_set] at hSlotR
      split at hSlotR
      · cases hSlotR; exact Or.inl ⟨BEq.refl kIns, rfl⟩
      · exact Or.inr ⟨j, hj, e, hSlotR, rfl, rfl⟩
    | some eOld =>
      simp only [insertLoop, hSlot] at hSlotR
      if hKey : eOld.key == kIns then
        simp only [hKey, ite_true] at hSlotR
        simp only [Array.getElem_set] at hSlotR
        split at hSlotR
        · -- Updated entry: key = eOld.key (== kIns), value = vIns
          cases hSlotR
          exact Or.inl ⟨hKey, rfl⟩
        · exact Or.inr ⟨j, hj, e, hSlotR, rfl, rfl⟩
      else if hRH : eOld.dist < d then
        simp only [hKey, hRH, ite_true] at hSlotR
        have hLen' : (slots.set (idx % capacity) (some ⟨kIns, vIns, d⟩) hIdx).size
            = capacity := by rw [Array.size_set]; exact hLen
        have hIH := ih (idx % capacity + 1) eOld.key eOld.value (eOld.dist + 1)
          (slots.set (idx % capacity) (some ⟨kIns, vIns, d⟩) hIdx) hLen'
          j hj e hSlotR
        rcases hIH with ⟨hKeyE, hValE⟩ | ⟨q, hq, eOrig, hSlotQ, hKeyOrig, hValOrig⟩
        · -- Entry has key == eOld.key and value == eOld.value.
          -- eOld was in original slots at idx%cap — witness it.
          exact Or.inr ⟨idx % capacity, Nat.mod_lt _ hCapPos, eOld, hSlot,
            eq_of_beq hKeyE ▸ rfl, hValE ▸ rfl⟩
        · -- Entry from slots' (set array). Check if q = idx%cap.
          simp only [Array.getElem_set] at hSlotQ
          split at hSlotQ
          · -- q = idx%cap: eOrig = ⟨kIns, vIns, d⟩
            cases hSlotQ; exact Or.inl ⟨hKeyOrig ▸ BEq.refl kIns, hValOrig ▸ rfl⟩
          · -- q ≠ idx%cap: eOrig from original slots
            exact Or.inr ⟨q, hq, eOrig, hSlotQ, hKeyOrig, hValOrig⟩
      else
        simp only [hKey, ite_false, hRH, ite_false] at hSlotR
        exact ih (idx % capacity + 1) kIns vIns (d + 1) slots hLen j hj e hSlotR

/-- If `get? k = none` under `invExt`, then key `k` is absent from all slots.
    Contrapositive: if any slot had `e.key == k`, then `getLoop_finds_present`
    would return `some`, contradicting `none`. -/
theorem get_none_implies_absent [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (k : α) (hExt : t.invExt) (hNone : t.get? k = none) :
    ∀ j (hj : j < t.capacity) (e : RHEntry α β),
      t.slots[j]'(t.hSlotsLen ▸ hj) = some e → (e.key == k) = false := by
  intro j hj e hSlot
  cases hc : e.key == k with
  | false => rfl
  | true =>
    exfalso
    -- e at position j has key == k. getLoop_finds_present should give some.
    have hDist := hExt.2.1 j hj e hSlot
    have hKeyEq : idealIndex e.key t.capacity t.hCapPos = idealIndex k t.capacity t.hCapPos := by
      rw [eq_of_beq hc]
    rw [hKeyEq] at hDist
    have hdk_lt : e.dist < t.capacity := by
      have := Nat.mod_lt (j + t.capacity - idealIndex k t.capacity t.hCapPos) t.hCapPos; omega
    unfold RHTable.get? at hNone
    have hSome := getLoop_finds_present t.capacity
      (idealIndex k t.capacity t.hCapPos) k 0
      t.slots t.capacity t.hSlotsLen t.hCapPos
      j hj e hSlot hc rfl hExt.2.1 hExt.2.2.2 hExt.2.2.1
      (by simp [Nat.mod_eq_of_lt (idealIndex_lt k _ _)])
      (by omega) (by omega)
    rw [hSome] at hNone; exact absurd hNone (by simp)

/-- N2-E3: After erasing key `k`, looking up `k` returns `none`.
    Proved via `getLoop_none_of_absent`: key `k` is not in the erased table
    (by `erase_removes_key`), so `getLoop` never finds it. -/
theorem RHTable.get_after_erase_eq [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (k : α) (hExt : t.invExt) :
    (t.erase k).get? k = none := by
  unfold RHTable.get?
  exact getLoop_none_of_absent _ _ _ _ _ _ _ _
    (erase_removes_key t k hExt)

-- ============================================================================
-- N4: Public lookup infrastructure
-- ============================================================================

-- If get? returns none, no slot has a matching key.

-- If get? returns some, there is a slot with a matching entry.
theorem RHTable.get_some_slot_entry [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (k : α) (v : β) (hGet : t.get? k = some v) :
    ∃ p, ∃ hp : p < t.capacity, ∃ e : RHEntry α β,
      t.slots[p]'(t.hSlotsLen ▸ hp) = some e ∧ (e.key == k) = true ∧ e.value = v := by
  unfold RHTable.get? at hGet
  exact getLoop_some_implies_entry t.capacity
    (idealIndex k t.capacity t.hCapPos) k 0
    t.slots t.capacity t.hSlotsLen t.hCapPos v hGet

/-- **WS-BP BP3.5**: a conjunction folded over a table from `true` holds of
    every entry the table resolves.  A runtime check over a whole table is
    naturally such a fold, while an invariant is stated per lookup; this is the
    bridge between the two — the boot's VSpace-root checks
    (`VSpaceBoot.bootSafeVSpaceRoot_mappingsSafe`) and its per-capability CNode
    check (`Boot.bootSafeCnodeCheck`) both read through it.  Needs no `invExt`:
    every entry `get?` returns sits in a slot the fold visits. -/
theorem RHTable.fold_and_true_of_get? {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (f : α → β → Bool)
    (hFold : t.fold true (fun acc k v => acc && f k v) = true)
    {k : α} {v : β} (hGet : t.get? k = some v) : f k v = true := by
  obtain ⟨p, hp, e, hSlot, hKey, hVal⟩ := RHTable.get_some_slot_entry t k v hGet
  have hKeyEq : e.key = k := eq_of_beq hKey
  have hSlots : ∀ (l : List (Option (RHEntry α β))) (acc : Bool),
      l.foldl (fun acc slot => match slot with
        | none => acc | some e => acc && f e.key e.value) acc = true →
      acc = true ∧ ∀ e, some e ∈ l → f e.key e.value = true := by
    intro l
    induction l with
    | nil => intro acc h; exact ⟨h, fun _ h => by cases h⟩
    | cons hd tl ih =>
      intro acc h
      simp only [List.foldl_cons] at h
      cases hd with
      | none =>
        obtain ⟨h1, h2⟩ := ih acc h
        exact ⟨h1, fun e he => by
          rcases List.mem_cons.mp he with he | he
          · cases he
          · exact h2 e he⟩
      | some e0 =>
        obtain ⟨h1, h2⟩ := ih _ h
        rw [Bool.and_eq_true] at h1
        exact ⟨h1.1, fun e he => by
          rcases List.mem_cons.mp he with he | he
          · cases he; exact h1.2
          · exact h2 e he⟩
  unfold RHTable.fold at hFold
  rw [← Array.foldl_toList] at hFold
  have hMem : some e ∈ t.slots.toList := by
    rw [← hSlot]; exact Array.getElem_mem_toList _
  have hE := (hSlots _ _ hFold).2 e hMem
  rw [hKeyEq, hVal] at hE
  exact hE

/-- Y2-D: If an entry with key `k` and value `v` exists at slot `j` in the table,
and the table satisfies `invExt`, then `get? k = some v`. This is the reverse
direction of `get_some_slot_entry` and enables BEq reflexivity proofs: for every
entry visited by `fold`, the same table's `get?` retrieves the identical value. -/
theorem RHTable.slot_entry_implies_get [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (j : Nat) (hj : j < t.capacity)
    (e : RHEntry α β) (hSlot : t.slots[j]'(t.hSlotsLen ▸ hj) = some e)
    (hExt : t.invExt) :
    t.get? e.key = some e.value := by
  unfold RHTable.get?
  have hDist := hExt.2.1 j hj e hSlot
  have hdk_lt : e.dist < t.capacity := by
    have := Nat.mod_lt (j + t.capacity -
      idealIndex e.key t.capacity t.hCapPos) t.hCapPos; omega
  exact getLoop_finds_present t.capacity
    (idealIndex e.key t.capacity t.hCapPos) e.key 0
    t.slots t.capacity t.hSlotsLen t.hCapPos
    j hj e hSlot (BEq.refl e.key) rfl
    hExt.2.1 hExt.2.2.2 hExt.2.2.1
    (by simp [Nat.mod_eq_of_lt (idealIndex_lt e.key _ _)])
    (by omega) (by omega)

/-- **A disjunction folded over a table from `false` holds exactly when some
entry the table resolves satisfies it** -- the existential sibling of
`fold_and_true_of_get?`, and the bridge from a whole-table scan to the lookup a
recorded field answers in its place (`replyStashedAt_eq_replyIsStashed`).
The forward direction needs `invExt`: an entry the fold visits is one `get?`
returns. -/
theorem RHTable.fold_or_false_iff {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (f : α → β → Bool) (hExt : t.invExt) :
    t.fold false (fun acc k v => acc || f k v) = true ↔
      ∃ k v, t.get? k = some v ∧ f k v = true := by
  have hList : ∀ (l : List (Option (RHEntry α β))) (acc : Bool),
      l.foldl (fun acc slot => match slot with
        | none => acc | some e => acc || f e.key e.value) acc = true ↔
      (acc = true ∨ ∃ e, some e ∈ l ∧ f e.key e.value = true) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons]
      cases hd with
      | none =>
        rw [ih]
        constructor
        · rintro (h | ⟨e, he, hf⟩)
          · exact Or.inl h
          · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, hf⟩
        · rintro (h | ⟨e, he, hf⟩)
          · exact Or.inl h
          · rcases List.mem_cons.mp he with he | he
            · cases he
            · exact Or.inr ⟨e, he, hf⟩
      | some e0 =>
        rw [ih, Bool.or_eq_true]
        constructor
        · rintro ((h | h) | ⟨e, he, hf⟩)
          · exact Or.inl h
          · exact Or.inr ⟨e0, List.mem_cons_self .., h⟩
          · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, hf⟩
        · rintro (h | ⟨e, he, hf⟩)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_cons.mp he with he | he
            · cases he; exact Or.inl (Or.inr hf)
            · exact Or.inr ⟨e, he, hf⟩
  unfold RHTable.fold
  rw [← Array.foldl_toList]
  refine (hList _ false).trans ?_
  constructor
  · rintro (h | ⟨e, he, hf⟩)
    · cases h
    · obtain ⟨j, hj, hjE⟩ := List.getElem_of_mem he
      have hjc : j < t.capacity := by rw [← t.hSlotsLen]; simpa using hj
      have hSlot : t.slots[j]'(t.hSlotsLen ▸ hjc) = some e := by
        simpa [Array.getElem_toList] using hjE
      exact ⟨e.key, e.value, RHTable.slot_entry_implies_get t j hjc e hSlot hExt, hf⟩
  · rintro ⟨k, v, hG, hf⟩
    obtain ⟨p, hp, e, hSlot, hKey, hVal⟩ := RHTable.get_some_slot_entry t k v hG
    refine Or.inr ⟨e, ?_, ?_⟩
    · rw [← hSlot]; exact Array.getElem_mem_toList _
    · rw [eq_of_beq hKey, hVal]; exact hf

/-- **A conjunction folded over a table from `true` holds when every entry the
table resolves satisfies it** -- the converse of `fold_and_true_of_get?`, so a
whole-table check can be discharged from a per-lookup invariant.  Needs
`invExt`: every entry the fold visits is one `get?` returns. -/
theorem RHTable.fold_and_true_of_forall_get? {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (f : α → β → Bool) (hExt : t.invExt)
    (h : ∀ k v, t.get? k = some v → f k v = true) :
    t.fold true (fun acc k v => acc && f k v) = true := by
  have hList : ∀ (l : List (Option (RHEntry α β))) (acc : Bool),
      acc = true → (∀ e, some e ∈ l → f e.key e.value = true) →
      l.foldl (fun acc slot => match slot with
        | none => acc | some e => acc && f e.key e.value) acc = true := by
    intro l
    induction l with
    | nil => intro acc hAcc _; exact hAcc
    | cons hd tl ih =>
      intro acc hAcc hAll
      simp only [List.foldl_cons]
      cases hd with
      | none => exact ih acc hAcc fun e he => hAll e (List.mem_cons_of_mem _ he)
      | some e0 =>
        refine ih _ ?_ fun e he => hAll e (List.mem_cons_of_mem _ he)
        show (acc && f e0.key e0.value) = true
        rw [hAcc, hAll e0 (List.mem_cons_self ..)]; rfl
  unfold RHTable.fold
  rw [← Array.foldl_toList]
  refine hList _ true rfl fun e he => ?_
  obtain ⟨j, hj, hjE⟩ := List.getElem_of_mem he
  have hjc : j < t.capacity := by rw [← t.hSlotsLen]; simpa using hj
  have hSlot : t.slots[j]'(t.hSlotsLen ▸ hjc) = some e := by
    simpa [Array.getElem_toList] using hjE
  exact h _ _ (RHTable.slot_entry_implies_get t j hjc e hSlot hExt)

-- ============================================================================
-- A key held in one slot only: the erase removes it, on every table
-- ============================================================================

/-- Whether slot `j` of `slots` holds key `k`, read in place. -/
@[inline] def slotHoldsKey [BEq α] (slots : Array (Option (RHEntry α β))) (k : α) (j : Nat) :
    Bool :=
  if h : j < slots.size then
    match slots[j] with
    | some e => e.key == k
    | none => false
  else false

end SeLe4n.Kernel.RobinHood
