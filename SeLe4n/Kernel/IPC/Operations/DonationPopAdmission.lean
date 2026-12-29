-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.Invariant.Defs

/-!
# The donation pops' admission, exact in both directions

seL4-MCS's `reply_pop` cannot refuse, so each caller of a donation pop decides
its refusal before the pop's first write.  The four sub-pops' commit tests
(`donatedReturnCommits`, `keptPopCommits`, `unheldReturnCommits`,
`unheldSeverCommits`) are exact: a pop that commits succeeds (the
`*_ok_of_commits` theorems beside each pop) and a pop that succeeds was
admitted (`*_of_ok` here).  A compiled caller that asks the test first can
then run the pop with no refusal arm, so it keeps no copy of the state the pop
writes (`popHeldReplyHeadOrSelf`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- A context store over a stored context, then the head pop, looks every
thread up as the state before them did. -/
theorem lookupTcb_of_contextStore_headPop {st s1 s2 : SystemState}
    {scId : SeLe4n.SchedContextId} {sc sc' : SchedContext}
    {head? : Option StackFrame} (hInv : st.objects.invExt)
    (hSc : st.objects[scId.toObjId]? = some (.schedContext sc))
    (h1 : storeObject scId.toObjId (.schedContext sc') st = .ok ((), s1))
    (h2 : storeDonationHeadPop scId head? s1 = .ok s2) (t : SeLe4n.ThreadId) :
    lookupTcb s2 t = lookupTcb st t := by
  have hInv1 := storeObject_preserves_objects_invExt st s1 _ _ hInv h1
  have hG := storeObject_schedContextAt_getTcb?_eq st s1 scId sc sc'
    ((SystemState.getSchedContext?_eq_some_iff _ _ _).mpr hSc) hInv h1 t
  unfold lookupTcb
  rw [storeDonationHeadPop_getTcb?_eq hInv1 h2 t, hG]

/-- A TCB store keeps every thread stored. -/
theorem lookupTcb_isSome_of_tcbStore {s s' : SystemState} {k : SeLe4n.ThreadId} {t0 : TCB}
    (hInv : s.objects.invExt) (hk : (lookupTcb s k).isSome)
    (hS : storeObject k.toObjId (.tcb t0) s = .ok ((), s')) (t : SeLe4n.ThreadId)
    (h : (lookupTcb s' t).isSome) : (lookupTcb s t).isSome := by
  by_cases e : t.toObjId = k.toObjId
  · have : t = k := SeLe4n.ThreadId.toObjId_injective _ _ e
    subst this; exact hk
  · unfold lookupTcb at h ⊢
    rw [storeObject_getTcb?_ne s s' _ _ t e hInv hS] at h
    exact h

/-- **A donation return that succeeds was admitted**: every check
`donatedReturnCommits` makes is one the return made on its way to success. -/
theorem donatedReturnCommits_of_ok {st st' : SystemState}
    {serverTid : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId} {originalOwner : SeLe4n.ThreadId}
    (hInv : st.objects.invExt)
    (h : returnDonatedSchedContextResolved st serverTid scId originalOwner = .ok st') :
    donatedReturnCommits st serverTid scId originalOwner = true := by
  obtain ⟨n, hRes, hPop⟩ := returnDonatedSchedContextResolved_ok_decompose h
  obtain ⟨sc0, hSc0, hB⟩ := returnDonatedSchedContext_ok_implies_sc_bound _ _ _ _ _ _ hPop
  obtain ⟨sc, head?, ct, svt, s1, s2, s3, s4, hSc, hOut, hRcp, _, h1, h2, hL2, h3, hL3, _, _⟩ :=
    returnDonatedSchedContext_ok_storeChain _ _ _ _ _ _ hPop
  have hScG : st.getSchedContext? scId = some sc :=
    (SystemState.getSchedContext?_eq_some_iff _ _ _).mpr hSc
  rw [hScG] at hSc0; cases hSc0
  have hEq := lookupTcb_of_contextStore_headPop hInv hSc h1 h2
  have hInv2 := storeDonationHeadPop_preserves_objects_invExt
    (storeObject_preserves_objects_invExt st s1 _ _ hInv h1) h2
  have hOw : (lookupTcb st originalOwner).isSome := by rw [← hEq, hL2]; rfl
  have hSv : (lookupTcb st serverTid).isSome := by
    rw [← hEq]
    exact lookupTcb_isSome_of_tcbStore hInv2 (by rw [hL2]; rfl) h3 serverTid (by rw [hL3]; rfl)
  unfold donatedReturnCommits
  rw [hRes]; simp only []; rw [hScG]
  simp only [hB, beq_self_eq_true, hOut, hRcp, hOw, hSv, Bool.and_self]

/-- **A held pop that succeeds was admitted** (`keptPopCommits`). -/
theorem keptPopCommits_of_ok {st st' : SystemState} {holder : SeLe4n.ThreadId}
    {scId : SeLe4n.SchedContextId} (hInv : st.objects.invExt)
    (h : keepDonatedSchedContextResolved st holder scId = .ok st') :
    keptPopCommits st holder scId = true := by
  obtain ⟨n, hRes, hPop⟩ := keepDonatedSchedContextResolved_ok_decompose h
  obtain ⟨sc, head?, ht, s1, s2, hBind, hSc, hB, hOut, _, h1, h2, hL2, _⟩ :=
    keepDonatedSchedContext_ok_storeChainGuarded hPop
  have hScG : st.getSchedContext? scId = some sc :=
    (SystemState.getSchedContext?_eq_some_iff _ _ _).mpr hSc
  have hEq := lookupTcb_of_contextStore_headPop hInv hSc h1 h2 holder
  unfold keptPopCommits
  rw [hRes]; simp only []; rw [hScG]
  simp only [hB, beq_self_eq_true, hOut, ← hEq, hL2, Option.bind_some, hBind, Bool.and_self]

/-- **An unheld pop that succeeds was admitted** (`unheldReturnCommits`). -/
theorem unheldReturnCommits_of_ok {st st' : SystemState} {scId : SeLe4n.SchedContextId}
    {owner : SeLe4n.ThreadId} (hInv : st.objects.invExt)
    (h : returnUnheldSchedContextResolved st scId owner = .ok st') :
    unheldReturnCommits st scId owner = true := by
  obtain ⟨n, hRes, hPop⟩ := returnUnheldSchedContextResolved_ok_decompose h
  obtain ⟨sc, head?, ot, s1, s2, s3, hSc, hB, hOut, hRcp, _, h1, h2, hL2, _⟩ :=
    returnUnheldSchedContext_ok_storeChain _ _ _ _ _ hPop
  have hScG : st.getSchedContext? scId = some sc :=
    (SystemState.getSchedContext?_eq_some_iff _ _ _).mpr hSc
  have hEq := lookupTcb_of_contextStore_headPop hInv hSc h1 h2 owner
  have hZ : (scId.word != 0) = true := bne_iff_ne.mpr (returnUnheldSchedContext_ok_scId_ne_zero hPop)
  unfold unheldReturnCommits
  rw [hRes]; simp only []; rw [hScG]
  simp only [hZ, hB, beq_self_eq_true, hOut, hRcp, ← hEq, hL2, Option.isSome_some, Bool.and_self]

/-- **A sever that succeeds was admitted** (`unheldSeverCommits`). -/
theorem unheldSeverCommits_of_ok {st st' : SystemState} {scId : SeLe4n.SchedContextId}
    (h : severUnheldSchedContextResolved st scId = .ok st') :
    unheldSeverCommits st scId = true := by
  obtain ⟨n, hRes, hPop⟩ := severUnheldSchedContextResolved_ok_decompose h
  obtain ⟨sc, _, _, hSc, hB, _⟩ := severUnheldSchedContext_ok_storeChain hPop
  have hScG : st.getSchedContext? scId = some sc :=
    (SystemState.getSchedContext?_eq_some_iff _ _ _).mpr hSc
  unfold unheldSeverCommits
  rw [hRes]; simp only []; rw [hScG]
  simp only [hB, beq_self_eq_true]

/-- **A held-head pop that succeeds was admitted**, on either arm
(`donatedReturnCommits_of_ok`, `keptPopCommits_of_ok`). -/
theorem heldPopCommits_of_ok {st st' : SystemState} {holder : SeLe4n.ThreadId}
    {scId : SeLe4n.SchedContextId} {recipient : SeLe4n.ThreadId} (hInv : st.objects.invExt)
    (h : popHeldReplyHead st holder scId recipient = .ok st') :
    heldPopCommits st holder scId recipient = true := by
  cases hA : donationRecipientAcceptable st recipient with
  | true =>
    rw [heldPopCommits_of_acceptable hA]
    rw [popHeldReplyHead_of_acceptable hA] at h
    exact donatedReturnCommits_of_ok hInv h
  | false =>
    rw [heldPopCommits_of_not_acceptable hA]
    rw [popHeldReplyHead_of_not_acceptable hA] at h
    exact keptPopCommits_of_ok hInv h

/-- `heldPopCommits` on each arm's word form, which reads the reply stack's
outer caller as the word it holds (`donatedReturnCommitsWord_eq`,
`keptPopCommitsWord_eq`). -/
def heldPopCommitsWord (st : SystemState) (holder : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (recipient : SeLe4n.ThreadId) : Bool :=
  if donationRecipientAcceptable st recipient then
    donatedReturnCommitsWord st holder scId recipient
  else keptPopCommitsWord st holder scId

theorem heldPopCommitsWord_eq (st : SystemState) (holder : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (recipient : SeLe4n.ThreadId) :
    heldPopCommitsWord st holder scId recipient = heldPopCommits st holder scId recipient := by
  unfold heldPopCommitsWord heldPopCommits
  rw [donatedReturnCommitsWord_eq, keptPopCommitsWord_eq]

/-- A held-head pop its admission accepts does not refuse. -/
theorem popHeldReplyHead_ne_error_of_commits {st : SystemState} {holder : SeLe4n.ThreadId}
    {scId : SeLe4n.SchedContextId} {recipient : SeLe4n.ThreadId} {e : KernelError}
    (h : heldPopCommitsWord st holder scId recipient = true) :
    popHeldReplyHead st holder scId recipient ≠ .error e := by
  rw [heldPopCommitsWord_eq] at h
  obtain ⟨s, hs⟩ := popHeldReplyHead_ok_of_commits (ObjectStore.invExt_holds _) h
  rw [hs]; exact fun h' => by cases h'

/-- **The held-head pop, or the state unchanged where it refuses — decided
first.**  The admission (`heldPopCommitsWord`) is read before the pop's first
write, so the pop runs with no refusal arm and nothing keeps the state it
writes alive (seL4-MCS's `reply_pop`, which cannot refuse). -/
@[inline] def popHeldReplyHeadOrSelf (st : SystemState) (holder : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (recipient : SeLe4n.ThreadId) : SystemState :=
  if h : heldPopCommitsWord st holder scId recipient = true then
    match hp : popHeldReplyHead st holder scId recipient with
    | .ok s => s
    | .error _ => absurd hp (popHeldReplyHead_ne_error_of_commits h)
  else st

/-- `popHeldReplyHeadOrSelf` is the pop with its refusal answered by the state
it was given. -/
theorem popHeldReplyHeadOrSelf_eq (st : SystemState) (holder : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (recipient : SeLe4n.ThreadId) :
    popHeldReplyHeadOrSelf st holder scId recipient =
      match popHeldReplyHead st holder scId recipient with
      | .ok s => s
      | .error _ => st := by
  unfold popHeldReplyHeadOrSelf
  split
  · next h =>
    split
    · next s hs => rw [hs]
    · next e hs => exact absurd hs (popHeldReplyHead_ne_error_of_commits h)
  · next h =>
    cases hp : popHeldReplyHead st holder scId recipient with
    | ok s =>
      exact absurd ((heldPopCommitsWord_eq _ _ _ _).trans
        (heldPopCommits_of_ok (ObjectStore.invExt_holds _) hp)) h
    | error e => rfl

/-- An unheld return its admission accepts does not refuse. -/
theorem returnUnheldSchedContextResolved_ne_error_of_commits {st : SystemState}
    {scId : SeLe4n.SchedContextId} {owner : SeLe4n.ThreadId} {e : KernelError}
    (h : unheldReturnCommits st scId owner = true) :
    returnUnheldSchedContextResolved st scId owner ≠ .error e := by
  obtain ⟨s, hs⟩ := returnUnheldSchedContextResolved_ok_of_commits (ObjectStore.invExt_holds _) h
  rw [hs]; exact fun h' => by cases h'

/-- A sever its admission accepts does not refuse. -/
theorem severUnheldSchedContextResolved_ne_error_of_commits {st : SystemState}
    {scId : SeLe4n.SchedContextId} {e : KernelError}
    (h : unheldSeverCommits st scId = true) :
    severUnheldSchedContextResolved st scId ≠ .error e := by
  obtain ⟨s, hs⟩ := severUnheldSchedContextResolved_ok_of_commits (ObjectStore.invExt_holds _) h
  rw [hs]; exact fun h' => by cases h'

/-- **The unheld return, then `k` on its result, or the state unchanged where it
refuses — decided first** (`unheldReturnCommitsWord`, read before the pop's
first write), so the pop runs with no refusal arm. -/
@[inline] def returnUnheldThen (st : SystemState) (scId : SeLe4n.SchedContextId)
    (owner : SeLe4n.ThreadId) (k : SystemState → SystemState) : SystemState :=
  if h : unheldReturnCommitsWord st scId owner = true then
    match hp : returnUnheldSchedContextResolved st scId owner with
    | .ok s => k s
    | .error _ => absurd hp (returnUnheldSchedContextResolved_ne_error_of_commits
        ((unheldReturnCommitsWord_eq _ _ _).symm.trans h))
  else st

theorem returnUnheldThen_eq (st : SystemState) (scId : SeLe4n.SchedContextId)
    (owner : SeLe4n.ThreadId) (k : SystemState → SystemState) :
    returnUnheldThen st scId owner k =
      match returnUnheldSchedContextResolved st scId owner with
      | .ok s => k s
      | .error _ => st := by
  unfold returnUnheldThen
  split
  · next h =>
    split
    · next s hs => rw [hs]
    · next e hs => exact absurd hs (returnUnheldSchedContextResolved_ne_error_of_commits
        ((unheldReturnCommitsWord_eq _ _ _).symm.trans h))
  · next h =>
    cases hp : returnUnheldSchedContextResolved st scId owner with
    | ok s =>
      exact absurd ((unheldReturnCommitsWord_eq _ _ _).trans
        (unheldReturnCommits_of_ok (ObjectStore.invExt_holds _) hp)) h
    | error e => rfl

/-- **The sever, or the state unchanged where it refuses — decided first**
(`unheldSeverCommits`), so the sever runs with no refusal arm. -/
@[inline] def severUnheldOrSelf (st : SystemState) (scId : SeLe4n.SchedContextId) :
    SystemState :=
  if h : unheldSeverCommits st scId = true then
    match hp : severUnheldSchedContextResolved st scId with
    | .ok s => s
    | .error _ => absurd hp (severUnheldSchedContextResolved_ne_error_of_commits h)
  else st

theorem severUnheldOrSelf_eq (st : SystemState) (scId : SeLe4n.SchedContextId) :
    severUnheldOrSelf st scId =
      match severUnheldSchedContextResolved st scId with
      | .ok s => s
      | .error _ => st := by
  unfold severUnheldOrSelf
  split
  · next h =>
    split
    · next s hs => rw [hs]
    · next e hs => exact absurd hs (severUnheldSchedContextResolved_ne_error_of_commits h)
  · next h =>
    cases hp : severUnheldSchedContextResolved st scId with
    | ok s => exact absurd (unheldSeverCommits_of_ok hp) h
    | error e => rfl

end SeLe4n.Kernel
