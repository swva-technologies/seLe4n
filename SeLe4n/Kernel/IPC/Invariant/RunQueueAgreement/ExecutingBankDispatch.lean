/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.ExecutingBankFrame

/-!
# The executing core's bank across the syscall dispatch, per arm

Each arm of the dispatch keeps `bankAgree` on the executing core `ec` for its
caller `tid` (`ExecutingBankFrame`), organised as the census
(`SavedRegistersCapabilityDispatch`, `SavedRegistersDispatch`) is:

* an arm with no scheduling point is covered at a core other than `ec`
  (`otherCore ec`), and its census holds there, so it keeps `ec`'s bank and
  slot and writes no thread current on `ec`; its stagings into the caller write
  the caller's return window alone (`bankFrame.*_caller`);
* a scheduling arm's prefix does the same (`SchedPointPrefix.bankAgree`), and its
  scheduling point keeps the agreement;
* the yield ends in the budget-aware scheduler, which establishes the match.
-/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

/-- **The Consumed invocation keeps the agreement**: covered at another core, it
writes a scheduling context and the consumed time into its caller's return
window (`setConsumed`). -/
theorem schedContextConsumedOnCore_bankAgree {e e' : CoreId} {c0 : SeLe4n.ThreadId}
    {s : SeLe4n.SchedContextId} {st st' : SystemState} (hne : e ≠ e')
    (hInv : st.objects.invExt) (hCur : st.scheduler.currentOnCore e = some c0)
    (hA : bankAgree e c0 st) (h : schedContextConsumedOnCore s e st = .ok st') :
    bankAgree e c0 st' := by
  have C := (schedContextConsumedOnCore_stepCovers e' hInv h).1
  obtain ⟨caller, hC, rfl⟩ := schedContextConsumedOnCore_ok h
  rw [hCur] at hC; cases hC
  refine (bankFrame.of_maskKept hne C ?_).bankAgree hA
  unfold setConsumed
  split
  · exact (regsMaskKept.of_kept (savedRegsKeptExcept.updateSchedContext (W := fun _ => False)
      st _ _ hInv)).trans (regsMaskKept.updateTcb_caller _
        (SystemState.updateSchedContext_preserves_objects_invExt _ _ _ hInv) fun _ => rfl)
  · exact .refl _

/-- WS-SX SX77.1: **`GetAddress` keeps the agreement**: covered at another
core, it writes the frame's address into its caller's return window. -/
theorem pageGetAddressOnCore_bankAgree {e e' : CoreId} {c0 : SeLe4n.ThreadId}
    {f : SeLe4n.ObjId} {st st' : SystemState} (hne : e ≠ e')
    (hInv : st.objects.invExt) (hCur : st.scheduler.currentOnCore e = some c0)
    (hA : bankAgree e c0 st) (h : Architecture.pageGetAddressOnCore f e st = .ok st') :
    bankAgree e c0 st' := by
  have C := (pageGetAddressOnCore_stepCovers e' hInv h).1
  obtain ⟨caller, w, hC, rfl⟩ := Architecture.pageGetAddressOnCore_ok h
  rw [hCur] at hC; cases hC
  exact (bankFrame.of_maskKept hne C (regsMaskKept.updateTcb_caller _ hInv fun _ => rfl)).bankAgree hA

/-- WS-SX SX77.2: as `pageGetAddressOnCore_bankAgree`, for `Untyped_Describe`, which writes its caller's
reply registers alone. -/
theorem untypedDescribeOnCore_bankAgree {qx : UInt64} {e e' : CoreId} {c0 : SeLe4n.ThreadId}
    {f : SeLe4n.ObjId} {st st' : SystemState} (hne : e ≠ e')
    (hInv : st.objects.invExt) (hCur : st.scheduler.currentOnCore e = some c0)
    (hA : bankAgree e c0 st) (h : Lifecycle.ObjectQueries.untypedDescribeOnCore f qx e st = .ok st') :
    bankAgree e c0 st' := by
  have C := (untypedDescribeOnCore_stepCovers e' hInv h).1
  obtain ⟨caller, w, hC, rfl⟩ := Lifecycle.ObjectQueries.untypedDescribeOnCore_ok h
  rw [hCur] at hC; cases hC
  exact (bankFrame.of_maskKept hne C (regsMaskKept.updateTcb_caller _ hInv fun _ => rfl)).bankAgree hA

/-- WS-SX SX77.2: as `pageGetAddressOnCore_bankAgree`, for `CNode_SlotOccupied`, which writes its caller's
reply registers alone. -/
theorem cnodeSlotOccupiedOnCore_bankAgree {qx : SeLe4n.Slot} {e e' : CoreId} {c0 : SeLe4n.ThreadId}
    {f : SeLe4n.ObjId} {st st' : SystemState} (hne : e ≠ e')
    (hInv : st.objects.invExt) (hCur : st.scheduler.currentOnCore e = some c0)
    (hA : bankAgree e c0 st) (h : Lifecycle.ObjectQueries.cnodeSlotOccupiedOnCore f qx e st = .ok st') :
    bankAgree e c0 st' := by
  have C := (cnodeSlotOccupiedOnCore_stepCovers e' hInv h).1
  obtain ⟨caller, w, hC, rfl⟩ := Lifecycle.ObjectQueries.cnodeSlotOccupiedOnCore_ok h
  rw [hCur] at hC; cases hC
  exact (bankFrame.of_maskKept hne C (regsMaskKept.updateTcb_caller _ hInv fun _ => rfl)).bankAgree hA

/-- WS-ZA ZA6.29: a step keeping core `e`'s bank and slot and the saved context
of each thread current on `e` after it. -/
theorem bankFrame.of_savedRegs {e : CoreId} {c0 : SeLe4n.ThreadId} {pre post : SystemState}
    (hM : post.machine.regsOnCore e = pre.machine.regsOnCore e) (hK : currentKeptOnCore e pre post)
    (hR : ∀ t, post.scheduler.currentOnCore e = some t → post.savedRegs t = pre.savedRegs t) :
    bankFrame e c0 pre post :=
  ⟨hM, hK, fun t ht => by rw [hR t ht]⟩

theorem yieldToLinkPrefix_machine (S : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId)
    (caller t : SeLe4n.ThreadId) (pC pT : SeLe4n.Priority) :
    (SchedContextOps.yieldToLinkPrefix S c s caller t pC pT).machine = S.machine := by
  unfold SchedContextOps.yieldToLinkPrefix
  simp only [SystemState.runEnqueueHeadOnCore_machine]
  unfold SystemState.runDescheduleOnCore
  simp only [SystemState.runRemoveOnCore_machine, SystemState.setYieldLink_machine]

theorem yieldToRequeue_machine (S : SystemState) (home : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) : (SchedContextOps.yieldToRequeue S home t p).machine = S.machine := by
  unfold SchedContextOps.yieldToRequeue
  split
  · rfl
  · simp

theorem yieldToRequeue_currentOnCore (S : SystemState) (home : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) (c : CoreId) :
    (SchedContextOps.yieldToRequeue S home t p).scheduler.currentOnCore c =
      S.scheduler.currentOnCore c := by
  unfold SchedContextOps.yieldToRequeue
  split
  · rfl
  · simp only [SystemState.markReschedulePendingOnCore_scheduler,
      SchedulerState.markReschedulePendingOnCore_currentOnCore,
      SystemState.runEnqueueHeadOnCore_currentOnCore]
    simp [SchedulerState.setRunQueueOnCore, SchedulerState.setRunQueueEndsOnCore,
      SchedulerState.currentOnCore]

/-- WS-ZA ZA6.29: **the yieldTo invocation keeps the agreement**: the completion
writes the context's earlier yielder, which is linked and so not the caller;
the resume and the requeue write no saved context; `setConsumed` writes the
caller's return window; the linked branch's prefix writes no saved context and
keeps or clears the core's slot, and its scheduling point keeps the
agreement. -/
theorem schedContextYieldToOnCore_bankAgree {e e' : CoreId} {c0 : SeLe4n.ThreadId}
    {s : SeLe4n.SchedContextId} {st st' : SystemState} (hne : e ≠ e')
    (hInv : st.objects.invExt) (hYA : st.yieldLinksAgree) (hYN : st.yieldLinkedNotResident)
    (hCur : st.scheduler.currentOnCore e = some c0)
    (hA : bankAgree e c0 st) (h : SchedContextOps.schedContextYieldToOnCore s e st = .ok st') :
    bankAgree e c0 st' := by
  obtain ⟨caller, -, t, -, -, hC, -, -, -, -, -, -, -, rfl⟩ :=
    SchedContextOps.schedContextYieldToOnCore_ok h
  rw [hCur] at hC; cases hC
  have F1 : bankFrame e c0 st (completeYieldFrom st s) :=
    .of_savedRegs (by rw [SystemState.completeYieldFrom_eq_objects])
      (.of_eq (by rw [SystemState.completeYieldFrom_scheduler])) fun u hu => by
        rw [SystemState.completeYieldFrom_scheduler, hCur] at hu
        cases hu
        refine completeYieldFrom_savedRegsKeptExcept hInv _ ?_
        rintro ⟨sc, k, hS, hCd, hk⟩
        rw [hk] at hCur
        exact ((offCoreFree_of_yieldCode (e := e') hYN (yieldCode_of_yieldFrom hYA hS hCd)) e hne).1 hCur
  have hInv1 := SystemState.completeYieldFrom_preserves_objects_invExt st s hInv
  unfold SchedContextOps.yieldToBound
  dsimp only
  have hW := SystemState.releasePlace_releaseOnlyWrite (completeYieldFrom st s)
    (determineTargetCore (completeYieldFrom st s) t) s
  have F2 : bankFrame e c0 (completeYieldFrom st s) ((completeYieldFrom st s).releasePlace
      (determineTargetCore (completeYieldFrom st s) t) s) :=
    .of_savedRegs (by rw [hW.machine]) (.of_eq (hW.currentOnCore e)) fun u _ =>
      (savedRegsKeptExcept.of_releaseLinks (W := fun _ => False)
        (SystemState.releasePlace_agree _ _ _)) u id
  have hInv2 := SystemState.releasePlace_objects_invExt _
    (determineTargetCore (completeYieldFrom st s) t) s hInv1
  have hA2 := (F1.trans F2).bankAgree hA
  generalize (completeYieldFrom st s).releasePlace (determineTargetCore (completeYieldFrom st s) t)
    s = st2 at hA2 hInv2 ⊢
  have hSet : ∀ X : SystemState, X.objects.invExt → bankAgree e c0 X →
      bankAgree e c0 (setConsumed X s c0 true) := fun X hX hAX =>
    (bankFrame.mk (by rw [SystemState.setConsumed_eq_objects])
      (.of_eq (by rw [SystemState.setConsumed_scheduler])) fun u _ => (by
        unfold setConsumed
        split
        · exact (regsMaskKept.of_kept (savedRegsKeptExcept.updateSchedContext (W := fun _ => False)
            X _ _ hX)).trans (regsMaskKept.updateTcb_caller _
              (SystemState.updateSchedContext_preserves_objects_invExt _ _ _ hX) fun _ => rfl)
        · exact .refl _ : regsMaskKept c0 X (setConsumed X s c0 true)) u).bankAgree hAX
  have hLink : ∀ pC pT, bankAgree e c0 (SchedContextOps.yieldToLink st2 e s c0 t pC pT) :=
    fun pC pT => bankAgree_schedPoint
      (SchedContextOps.yieldToLinkPrefix_objects_invExt st2 e s c0 t pC pT hInv2)
      ((bankFrame.of_savedRegs (by rw [yieldToLinkPrefix_machine])
        (yieldToLinkPrefix_currentKeptOnCore st2 e s c0 t pC pT) fun u _ =>
          (yieldToLinkPrefix_savedRegsKeptExcept (W := fun _ => False) st2 e s c0 t pC pT
            hInv2) u id).bankAgree hA2)
      (.inr (SchedContextOps.yieldToLink_sgi st2 e s c0 t pC pT))
  split
  · exact hSet _ hInv2 hA2
  · split
    · exact hSet _ hInv2 hA2
    · split
      · exact hSet _ hInv2 hA2
      · split
        · split
          · exact hSet _ (SchedContextOps.yieldToRequeue_objects_invExt _ _ _ _ hInv2)
              ((bankFrame.of_savedRegs (by rw [yieldToRequeue_machine])
                (.of_eq (yieldToRequeue_currentOnCore _ _ _ _ e)) fun u _ =>
                  (yieldToRequeue_savedRegsKeptExcept (W := fun _ => False) st2 _ t _) u id).bankAgree
                hA2)
          · exact hLink _ _
        · exact hSet _ hInv2 hA2

/-- **The resume keeps the agreement**: its fault retire writes the restart frame
of a suspended thread, which no core runs, and writes no bank and no slot; then
the resume's prefix and scheduling point. -/
theorem tcbResume_bankAgree {e e' : CoreId} {c0 : SeLe4n.ThreadId} {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {sgi? : Option (CoreId × Concurrency.SgiKind)} (hne : e ≠ e')
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (hA : bankAgree e c0 st)
    (h : Lifecycle.Suspend.resumeThreadOnCore (retirePendingFaultForResume st vtid.val) vtid e =
      .ok (st', sgi?)) : bankAgree e c0 st' := by
  have hSch := retirePendingFaultForResume_scheduler_eq st vtid.val
  have hInv1 := retirePendingFaultForResume_preserves_objects_invExt st vtid.val hInv
  have hStage := retirePendingFaultForResume_runQueueStage st vtid.val
  have hD1 := hStage.2.1 none hInv hR (hStage.1 hInv hR).2 hD
  obtain ⟨tcb, hT, hIn⟩ := Lifecycle.TcbRegisters.resumeThreadOnCore_target_inactive h
  have hCur : ∀ d, d ≠ e' → st.scheduler.currentOnCore d ≠ some vtid.val := fun d _ hd => by
    obtain ⟨x, hx, hAc⟩ := hD1.currentActive d vtid.val (by rw [hSch]; exact hd)
    rw [hT] at hx; cases hx; exact hAc hIn
  have F : bankFrame e c0 st (retirePendingFaultForResume st vtid.val) :=
    bankFrame.of_offCore hne ((retirePendingFaultForResume_keyFrame _ _ hInv).stepCovers (e := e')
      (hRes := by rw [retirePendingFaultForResume_machine])
      (hBank := banksKeptOffCore_of_eq (by rw [retirePendingFaultForResume_machine]))
      (hFp := by rw [retirePendingFaultForResume_machine]))
      (retirePendingFaultForResume_savedRegsKeptOffCore hInv hCur)
  obtain ⟨_, Q⟩ := resumeThreadOnCore_schedPointPrefix
    (base := retirePendingFaultForResume st vtid.val) hInv1 h
  exact Q.bankAgree (F.bankAgree hA)

/-- **The restart keeps the agreement**: a stopped thread's resume as above; an
IPC-blocked thread's `cancelIPC` writes only that thread, which no core runs,
and keeps the core's current thread and bank, so it is a prefix with no
scheduling point; the resume after it is as above, from the run-queue
invariants the cancel keeps, and a declined resume leaves only the fault
retire, which writes the cancelled thread alone; a running thread's restart
writes nothing. -/
theorem tcbRestart_bankAgree {e e' : CoreId} {c0 : SeLe4n.ThreadId} {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {sgi? : Option (CoreId × Concurrency.SgiKind)} (hne : e ≠ e')
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (hB : blockedCurrentNowhere st) (hRings : waitRingsConsistent st)
    (hNI : isIdleThreadId vtid.val = false) (hA : bankAgree e c0 st)
    (h : Lifecycle.Suspend.restartThreadOnCore st vtid e = .ok (st', sgi?)) :
    bankAgree e c0 st' := by
  rcases Lifecycle.Suspend.restartThreadOnCore_cases h with
    hRes | ⟨tcb, hT, hIn, hBl, hRest⟩ | ⟨rfl, _⟩
  · exact tcbResume_bankAgree hne hInv hR hD hA hRes
  · have hK : ∀ d, currentKeptOnCore d st (Lifecycle.Suspend.restartCancel st vtid tcb) :=
      fun d => .of_stepCovers fun e'' => (restartCancel_stepCovers e'' st vtid tcb hInv).1
    -- the cancel writes the blocked thread alone, which no core runs
    have F0 : bankFrame e c0 st (Lifecycle.Suspend.restartCancel st vtid tcb) :=
      ⟨(restartCancel_stepCovers (otherCore e) st vtid tcb hInv).1.banksKept e (ne_otherCore e),
        hK e, fun t ht => by
          have hNe : t ≠ vtid.val := fun hE => by
            subst hE; exact hB _ tcb hT hBl e (hK e _ ht)
          rw [restartCancel_savedRegsKeptExcept hInv t hNe]⟩
    have hA1 := F0.bankAgree hA
    have S := restartCancel_runQueueEntryStage hNI hRings hT hIn hBl
    obtain ⟨hI1, hR1⟩ := S.1.links hInv hR
    rcases hRest with hRes | ⟨rfl, -⟩
    · exact tcbResume_bankAgree hne hI1 hR1 (S.2 hInv hR hR1 hD) hA1 hRes
    · have hCur : ∀ d, d ≠ e' →
          (Lifecycle.Suspend.restartCancel st vtid tcb).scheduler.currentOnCore d ≠
            some vtid.val := fun d _ hd => hB vtid.val tcb hT hBl d (hK d vtid.val hd)
      exact (bankFrame.of_offCore hne ((retirePendingFaultForResume_keyFrame _ _ hI1).stepCovers
        (e := e') (hRes := by rw [retirePendingFaultForResume_machine])
        (hBank := banksKeptOffCore_of_eq (by rw [retirePendingFaultForResume_machine]))
        (hFp := by rw [retirePendingFaultForResume_machine]))
        (retirePendingFaultForResume_savedRegsKeptOffCore hI1 hCur)).bankAgree hA1
  · exact hA

/-! ### The register operations (WS-SX SX74.1) -/

/-- **The optional suspend keeps the agreement**: a committed suspend is a
prefix and a scheduling point. -/
theorem suspendIf_bankAgree {e : CoreId} {c0 : SeLe4n.ThreadId} {st : SystemState} (b : Bool)
    {vtid : SeLe4n.ValidThreadId} (hInv : st.objects.invExt) (hB : blockedCurrentNowhere st)
    (hBN : st.blockedNotResident) (hA : bankAgree e c0 st) :
    bankAgree e c0 (Lifecycle.TcbRegisters.suspendIf b st vtid e) :=
  Lifecycle.TcbRegisters.suspendIf_induct (bankAgree e c0) hA fun _ _ hS =>
    let ⟨_, Q⟩ := suspendThreadOnCore_schedPointPrefix hInv hB hBN hS
    Q.bankAgree hA

/-- **`ReadRegisters` keeps the agreement**: the optional suspend, then the
reply, which records the overflow words and writes the caller's return window
alone. -/
theorem readRegistersOnCore_bankAgree {e : CoreId} {c0 : SeLe4n.ThreadId}
    {vtid : SeLe4n.ValidThreadId} {args : Architecture.SyscallArgDecode.ReadRegistersArgs}
    {st st' : SystemState} (hInv : st.objects.invExt) (hB : blockedCurrentNowhere st)
    (hBN : st.blockedNotResident) (hCur : st.scheduler.currentOnCore e = some c0)
    (hA : bankAgree e c0 st)
    (h : Lifecycle.TcbRegisters.readRegistersOnCore vtid args e st = .ok st') :
    bankAgree e c0 st' := by
  obtain ⟨caller, hC, -, -, -, rfl⟩ := Lifecycle.TcbRegisters.readRegistersOnCore_ok h
  rw [hCur] at hC; cases hC
  have hA1 := suspendIf_bankAgree args.suspendSource (vtid := vtid) hInv hB hBN hA
  have hI1 := Lifecycle.TcbRegisters.suspendIf_objects_invExt args.suspendSource st vtid e hInv
  generalize Lifecycle.TcbRegisters.suspendIf args.suspendSource st vtid e = s1 at hA1 hI1 ⊢
  generalize Lifecycle.TcbRegisters.contextOf s1 vtid.val = src
  unfold Lifecycle.TcbRegisters.readRegistersReply
  split
  · exact hA1
  rename_i t hT
  split
  · exact hA1
  rw [Lifecycle.TcbRegisters.readOverflowStore_eq_writes c0 src s1 t _ 0 s1 fun j => by
    simp only [overflowSlotOf, hT]]
  dsimp only
  generalize (if (Architecture.IpcBufferRead.lookupIPCBuffer true s1 t).isSome = true then
    args.count.toNat else min args.count.toNat 4) = L
  generalize args.count.toNat = n
  refine ((bankFrame.recordPhysicalWrites _ _).trans (bankFrame.updateTcb_caller
    (fun t' => { t' with registerContext := Lifecycle.TcbRegisters.readRegistersReplyFile t'.registerContext n L src })
    ?_ fun _ => rfl)).bankAgree hA1
  rw [Architecture.recordPhysicalWrites_objects]; exact hI1

/-- **`WriteRegisters` keeps the agreement**: the target is no thread current
on the core (it is not the caller), so its saved context is no part of the
agreement; then the optional restart, from the run-queue invariants the write
keeps. -/
theorem writeRegistersOnCore_bankAgree {e e' : CoreId} {c0 : SeLe4n.ThreadId}
    {vtid : SeLe4n.ValidThreadId} {args : Architecture.SyscallArgDecode.WriteRegistersArgs}
    {st st' : SystemState} (hne : e ≠ e') (hInv : st.objects.invExt)
    (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique) (hRings : waitRingsConsistent st)
    (hNI : isIdleThreadId vtid.val = false) (hCur : st.scheduler.currentOnCore e = some c0)
    (hA : bankAgree e c0 st)
    (h : Lifecycle.TcbRegisters.writeRegistersOnCore vtid args e st = .ok st') :
    bankAgree e c0 st' := by
  obtain ⟨caller, hC, hNe, -, -, rfl⟩ := Lifecycle.TcbRegisters.writeRegistersOnCore_ok h
  rw [hCur] at hC; cases hC
  generalize (fun rf => Architecture.UserContext.writeUserRegisters rf args.count.toNat
    fun i => Lifecycle.TcbRegisters.messageWordOf st c0 (i + 2)) = F
  have F1 : bankFrame e c0 st (Lifecycle.TcbRegisters.writeContext st vtid.val F) :=
    ⟨by rw [Lifecycle.TcbRegisters.writeContext_machine],
      .of_eq (by unfold Lifecycle.TcbRegisters.writeContext; rw [SystemState.updateTcb_scheduler]),
      fun t ht => by
        unfold Lifecycle.TcbRegisters.writeContext at ht ⊢
        rw [SystemState.updateTcb_scheduler, hCur] at ht
        cases ht
        rw [savedRegs_updateTcb_ne hInv (Ne.symm hNe)]⟩
  have hA1 := F1.bankAgree hA
  have hI1 := Lifecycle.TcbRegisters.writeContext_objects_invExt st vtid.val F hInv
  have S := (writeContext_runQueueStage st vtid.val F).entry
  obtain ⟨-, hR1⟩ := S.1.links hInv hR
  have hD1 := S.2 hInv hR hR1 hD
  have hRg1 : waitRingsConsistent (Lifecycle.TcbRegisters.writeContext st vtid.val F) :=
    waitRingsConsistent_updateTcb_keeping hInv hRings
      fun _ => ⟨rfl, WaitRing.SameRingFields.refl _, rfl⟩
  exact Lifecycle.TcbRegisters.restartIf_induct (bankAgree e c0) hA1 fun _ _ hS =>
    tcbRestart_bankAgree hne hI1 hR1 hD1 (blockedCurrentNowhere_of_currentDequeuedUnique hD1) hRg1
      hNI hA1 hS

/-- A copy written into the saved context and, while the thread runs on `e`,
into `e`'s bank keeps the agreement, when the copy keeps two files that agree
off the caller's window agreeing so. -/
theorem bankAgree_writeRunningBank_writeContext {e : CoreId} {c0 tid : SeLe4n.ThreadId}
    {s : SystemState} (f : SeLe4n.RegisterFile → SeLe4n.RegisterFile)
    (hf : ∀ a b, maskRegs c0 tid a = maskRegs c0 tid b →
      maskRegs c0 tid (f a) = maskRegs c0 tid (f b))
    (hInv : s.objects.invExt) (hA : bankAgree e c0 s) :
    bankAgree e c0 (Lifecycle.TcbRegisters.writeContext
      (Lifecycle.TcbRegisters.writeRunningBank s e tid f) tid f) := by
  intro t ht r hr
  unfold Lifecycle.TcbRegisters.writeContext at ht hr ⊢
  rw [SystemState.updateTcb_scheduler, Lifecycle.TcbRegisters.writeRunningBank_scheduler] at ht
  rw [SystemState.updateTcb_machine]
  have hI' : (Lifecycle.TcbRegisters.writeRunningBank s e tid f).objects.invExt := by
    rw [Lifecycle.TcbRegisters.writeRunningBank_objects]; exact hInv
  by_cases hT : t = tid
  · subst hT
    have hW : Lifecycle.TcbRegisters.writeRunningBank s e t f =
        { s with machine := s.machine.modifyRegsOnCore e f } := by
      unfold Lifecycle.TcbRegisters.writeRunningBank
      rw [ite_eq_left ht]
    unfold SystemState.savedRegs at hr
    rw [SystemState.updateTcb_getTcb?_self _ _ _ hI', Lifecycle.TcbRegisters.writeRunningBank_getTcb?] at hr
    cases hX : s.getTcb? t with
    | none => rw [hX] at hr; cases hr
    | some x =>
      rw [hX] at hr
      simp only [Option.map_some, Option.some.injEq] at hr
      subst hr
      rw [hW]
      simp only [MachineState.modifyRegsOnCore_eq, MachineState.regsOnCore_setRegsOnCore_self]
      exact hf _ _ (hA t ht x.registerContext (by unfold SystemState.savedRegs; rw [hX]; rfl))
  · have hNoop : Lifecycle.TcbRegisters.writeRunningBank s e tid f = s := by
      unfold Lifecycle.TcbRegisters.writeRunningBank
      rw [ite_eq_right (by rw [ht]; intro h0; cases h0; exact hT rfl)]
    rw [savedRegs_updateTcb_ne hI' hT, hNoop] at hr
    rw [hNoop]
    exact hA t ht r hr

/-- The copy keeps two files that agree off the return window agreeing so: it
writes each register from the source or keeps it, the same way in both. -/
theorem copyUserRegisters_offFrame (s a : SeLe4n.RegisterFile) (frame integer : Bool) :
    (Architecture.UserContext.copyUserRegisters s a frame integer).offFrame =
      (Architecture.UserContext.copyUserRegisters s a.offFrame frame integer).offFrame := by
  rw [Lifecycle.TcbRegisters.copyUserRegisters_eq_copiedFile,
    Lifecycle.TcbRegisters.copyUserRegisters_eq_copiedFile]
  cases frame <;> cases integer <;> rfl

theorem copyUserRegisters_maskRegs {c0 t : SeLe4n.ThreadId} (s : SeLe4n.RegisterFile)
    (frame integer : Bool) {a b : SeLe4n.RegisterFile} (h : maskRegs c0 t a = maskRegs c0 t b) :
    maskRegs c0 t (Architecture.UserContext.copyUserRegisters s a frame integer) =
      maskRegs c0 t (Architecture.UserContext.copyUserRegisters s b frame integer) := by
  unfold maskRegs at h ⊢
  split
  · rename_i hT
    rw [ite_eq_left hT, ite_eq_left hT] at h
    rw [copyUserRegisters_offFrame, h, ← copyUserRegisters_offFrame]
  · rename_i hT
    rw [ite_eq_right hT, ite_eq_right hT] at h
    rw [h]

/-- **`CopyRegisters` keeps the agreement**: the optional suspend and restart as
above, then the copy into the target's saved context and, while the target runs
on the core, into the core's bank, the same copy of two files that agree; then
the caller's core marked, which writes no bank, slot or context. -/
theorem copyRegistersOnCore_bankAgree {e e' : CoreId} {c0 : SeLe4n.ThreadId}
    {dest src : SeLe4n.ValidThreadId} {args : Architecture.SyscallArgDecode.CopyRegistersArgs}
    {st st' : SystemState} (hne : e ≠ e') (hInv : st.objects.invExt)
    (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique) (hBN : st.blockedNotResident)
    (hRings : waitRingsConsistent st) (hH : holdersNameTheirContexts st)
    (hNId : isIdleThreadId dest.val = false) (hNIs : isIdleThreadId src.val = false)
    (hCur : st.scheduler.currentOnCore e = some c0) (hA : bankAgree e c0 st)
    (h : Lifecycle.TcbRegisters.copyRegistersOnCore dest src args e st = .ok st') :
    bankAgree e c0 st' := by
  obtain ⟨caller, hC, -, -, -, -, rfl⟩ := Lifecycle.TcbRegisters.copyRegistersOnCore_ok h
  rw [hCur] at hC; cases hC
  have hA1 := suspendIf_bankAgree args.suspendSource (vtid := src) hInv
    (blockedCurrentNowhere_of_currentDequeuedUnique hD) hBN hA
  have S1 := suspendIf_runQueueEntryStage args.suspendSource (vtid := src) (c := e) hNIs hRings
  have hR1 := (S1.1.links hInv hR).2
  have hD1 := S1.2 hInv hR hR1 hD
  obtain ⟨hI1, -, hRg1⟩ :=
    suspendIf_restartFacts args.suspendSource (vtid := src) (c := e) hInv hR hD hNIs hH hRings
  have hA2 : bankAgree e c0 (Lifecycle.TcbRegisters.restartIf args.resumeTarget
      (Lifecycle.TcbRegisters.suspendIf args.suspendSource st src e) dest e) :=
    Lifecycle.TcbRegisters.restartIf_induct (bankAgree e c0) hA1 fun _ _ hS =>
      tcbRestart_bankAgree hne hI1 hR1 hD1 (blockedCurrentNowhere_of_currentDequeuedUnique hD1)
        hRg1 hNId hA1 hS
  have hI2 := Lifecycle.TcbRegisters.restartIf_objects_invExt args.resumeTarget _ dest e hI1
  generalize Lifecycle.TcbRegisters.restartIf args.resumeTarget
    (Lifecycle.TcbRegisters.suspendIf args.suspendSource st src e) dest e = s2 at hA2 hI2 ⊢
  have hA3 := bankAgree_writeRunningBank_writeContext (e := e) (c0 := c0) (tid := dest.val)
    (fun rf => Architecture.UserContext.copyUserRegisters (Lifecycle.TcbRegisters.contextOf s2 src.val)
      rf args.transferFrame args.transferInteger)
    (fun _ _ hab => copyUserRegisters_maskRegs _ _ _ hab) hI2 hA2
  split
  · refine (bankFrame.mk ?_ (.of_eq ?_) fun t _ => ?_).bankAgree hA3
    · rw [SystemState.markReschedulePendingOnCore_machine]
    · simp only [SystemState.markReschedulePendingOnCore_scheduler,
        SchedulerState.markReschedulePendingOnCore_currentOnCore]
    · unfold SystemState.savedRegs SystemState.getTcb?
      rw [SystemState.markReschedulePendingOnCore_objects]
  · exact hA3

/-- WS-ZA ZA6.28: **every arm `dispatchCapabilityOnly` routes keeps the executing
core's agreement**: the finalising deletes, the retype and every arm with no
scheduling point are covered at another core, whose census they keep; the
Consumed invocation writes the caller's return window alone; the unbind, the suspend, the resume and the priority arms keep it through
their prefix and scheduling point. -/
theorem dispatchCapabilityOnly_bankAgree {decoded : SyscallDecodeResult}
    {cap : Capability} {tid : SeLe4n.ThreadId} {ec : CoreId} {k : Kernel Unit}
    {st st' : SystemState} (P : SyscallArmPremises st ec tid) (hRT : st.residentsHaveTcbs)
    (hB : finalisingDeleteBundle st) (hBNR : st.blockedNotResident) (hYA : st.yieldLinksAgree)
    (hYN : st.yieldLinkedNotResident) (hPlaced : placedThreadsHaveTcbs st)
    (hK : dispatchCapabilityOnly decoded cap tid ec = some k) (h : k st = .ok ((), st'))
    (hA : bankAgree ec tid st) : bankAgree ec tid st' := by
  have hInv := P.objInv
  have hBi := hB.bidirectional
  have B : FinaliseCensusBase st :=
    ⟨P.objInv, P.refined, P.toEntryPremises.blocked, hBNR, hYA, hYN, P.rings⟩
  have hne := ne_otherCore ec
  generalize otherCore ec = e' at hne
  have hO : ∀ {s : SystemState}, stepCovers e' st s → savedRegsKeptOffCore e' st s →
      bankAgree ec tid s := fun hC hS => (bankFrame.of_offCore hne hC hS).bankAgree hA
  have hF : ∀ {s : SystemState}, savedRegsKept st s → stepCovers e' st s ∧ s.objects.invExt →
      bankAgree ec tid s := fun hS hC =>
    hO hC.1 (savedRegsKeptOffCore_of_savedRegsKept hS P.dequeued hRT hC.1.currentKept
      hC.1.residentKept)
  have hX : ∀ {s : SystemState}, savedRegsKeptExcept (fun _ => False) st s →
      stepCovers e' st s ∧ s.objects.invExt → bankAgree ec tid s := fun k hC =>
    (bankFrame.of_kept hne hC.1 k).bankAgree hA
  have hP : ∀ {s' : SystemState}, (∃ s, SchedPointPrefix ec st st s s') → bankAgree ec tid s' :=
    fun ⟨_, Q⟩ => Q.bankAgree hA
  have hSN : ∀ {line : Nat} {src : CSpaceAddr},
      irqHandlerSetNotification ec line src st = .ok ((), st') → bankAgree ec tid st' :=
    fun hN =>
      have hC := (irqHandlerSetNotification_stepCovers (e := e') hB hN).1
      hO hC (irqHandlerSetNotification_savedRegsKeptOffCore B hB P.dequeued hRT
        hC.currentKept hC.residentKept hN)
  unfold dispatchCapabilityOnly at hK
  cases hId : decoded.operation <;> rw [hId] at hK <;> simp only [Option.some.injEq,
    reduceCtorEq] at hK
  all_goals subst hK
  all_goals cases hT : cap.target <;> rw [hT] at h <;> dsimp only at h
  all_goals first | (cases h; done) | skip
  all_goals try unfold tcbBindNotificationArm at h
  all_goals (repeat' split at h)
  all_goals first | (cases h; done) | skip
  all_goals try (dsimp only at h; repeat' split at h)
  all_goals first | (cases h; done) | skip
  all_goals first
    | exact hO (cspaceDeleteSlotZombie_stepCovers _ _ _ _ _ hB h).1
        (cspaceDeleteSlotZombie_savedRegsKeptOffCore B hB h)
    | exact hO (cspaceRevokeCdtFinalising_stepCovers _ _ _ _ _ hB h).1
        (cspaceRevokeCdtFinalising_savedRegsKeptOffCore B hB h)
    | exact hF (mintReplyCapWithCdt_savedRegsKept hInv h)
        ((mintReplyCapWithCdt_keyFrame _ _ _ _ hInv h).stepCoversInv (e := e')
          (hRes := by rw [mintReplyCapWithCdt_machine_eq h])
          (hBank := banksKeptOffCore_of_eq (by rw [mintReplyCapWithCdt_machine_eq h]))
          (hFp := by rw [mintReplyCapWithCdt_machine_eq h]))
    | exact hF (vspaceMapOrRemapFromFrameCap_savedRegsKept hInv h)
        ((vspaceMapOrRemapFromFrameCap_keyFrame _ _ _ _ _ hInv h).stepCoversInv (e := e'))
    | exact hF (vspaceUnmapFrameCap_savedRegsKept hInv h)
        ((vspaceUnmapFrameCap_keyFrame _ _ _ _ hInv h).stepCoversInv (e := e'))
    | exact hF (cacheFlushStep_savedRegsKept (Architecture.vspaceFlush_step h))
        (cacheFlushStep_stepCovers e' hInv (Architecture.vspaceFlush_step h))
    | exact hF (cacheFlushStep_savedRegsKept (Architecture.pageFlush_step h))
        (cacheFlushStep_stepCovers e' hInv (Architecture.pageFlush_step h))
    | exact hF (pageTableMap_savedRegsKept hInv h)
        ((pageTableMap_keyFrame _ _ _ _ _ hInv h).stepCoversInv (e := e'))
    | exact hF (pageTableUnmap_savedRegsKept hInv h)
        ((pageTableUnmap_keyFrame _ _ _ hInv h).stepCoversInv (e := e'))
    | exact hF (irqHandlerAck_savedRegsKept h) (irqHandlerAck_stepCovers (e := e') hInv h)
    | exact hF (asidPoolAssignFromCap_savedRegsKept hInv h)
        (asidPoolAssignFromCap_stepCovers (e := e') hInv h)
    | exact hF (asidControlMakePoolFromCap_savedRegsKept hInv P.ready h)
        (asidControlMakePoolFromCap_stepCovers e' hInv hBi hPlaced P.ready h)
    | exact hO (cspaceDeleteSlotZombie_stepCovers _ _ _ _ _ hB (irqHandlerClear_ok h).2).1
        (cspaceDeleteSlotZombie_savedRegsKeptOffCore B hB (irqHandlerClear_ok h).2)
    | exact hF (irqControlGet_savedRegsKept hInv
          (irqControlGetFromCap_ok _ _ _ _ _ _ h).choose_spec.choose_spec.choose_spec.2.2.2)
        (irqControlGet_stepCovers (e := e') hInv
          (irqControlGetFromCap_ok _ _ _ _ _ _ h).choose_spec.choose_spec.choose_spec.2.2.2)
    | exact hSN (irqHandlerSetNotificationFromCap_ok _ _ _ _ _ _ h).choose_spec.choose_spec.2
    | exact hX (schedControlConfigure_savedRegsKeptExcept hInv h)
        (schedControlConfigure_stepCovers _ _ _ _ _ _ _ _ _ _ hInv hBi h)
    | exact hX (schedContextBind_savedRegsKeptExcept hInv h)
        (schedContextBind_stepCovers _ _ _ _ _ hInv hBi h)
    | exact hX (bindNotification_savedRegsKeptExcept hInv h)
        ((bindNotification_keyFrame _ _ _ _ hInv h).stepCoversInv (e := e'))
    | exact hF (savedRegsKept.of_unchangedOrNoTcb fun oid =>
          (schedContextBindNotification_slots hInv h oid).imp id (·.1))
        ((schedContextBindNotification_keyFrame hInv h).stepCoversInv (e := e')
          (hRes := by rw [schedContextBindNotification_machine h])
          (hBank := banksKeptOffCore_of_eq (by rw [schedContextBindNotification_machine h]))
          (hFp := by rw [schedContextBindNotification_machine h]))
    | exact hF (untypedRetypeFromCap_savedRegsKept hInv P.ready h)
         (untypedRetypeFromCap_stepCovers e' hInv hBi hPlaced P.ready h)
    | exact hX (schedContextUnbindNotificationObject_savedRegsKeptExcept hInv h)
        (schedContextUnbindNotificationObject_stepCovers (e := e') hInv h)
    | (cases h; rename_i hS
       first
        | exact hX (schedContextUnbindAllOnCore_savedRegsKeptExcept hInv hS)
            (schedContextUnbindAllOnCore_stepCovers _ _ _ e' _ hInv hS)
        | exact hX (schedContextUnbindThreadObjectOnCore_savedRegsKeptExcept hInv hS)
            (schedContextUnbindThreadObjectOnCore_stepCovers _ _ _ e' _ hInv hS)
        | exact schedContextConsumedOnCore_bankAgree hne hInv P.current hA hS
        | exact pageGetAddressOnCore_bankAgree hne hInv P.current hA hS
        | exact untypedDescribeOnCore_bankAgree hne hInv P.current hA hS
        | exact cnodeSlotOccupiedOnCore_bankAgree hne hInv P.current hA hS
        | exact schedContextYieldToOnCore_bankAgree hne hInv hYA hYN P.current hA hS
        | exact hX (unbindNotification_savedRegsKeptExcept hInv hS)
            ((unbindNotification_keyFrame _ _ _ hInv hS).stepCoversInv (e := e')
              (hRes := by rw [unbindNotification_machine_eq hS])
              (hBank := banksKeptOffCore_of_eq (by rw [unbindNotification_machine_eq hS]))
              (hFp := by rw [unbindNotification_machine_eq hS]))
        | exact hP (suspendThreadOnCore_schedPointPrefix hInv P.toEntryPremises.blocked hBNR hS)
        | exact tcbRestart_bankAgree hne hInv P.refined P.dequeued P.toEntryPremises.blocked P.rings
            (validateThreadIdArg_ok_val_not_idle (by assumption)) hA hS
        | exact readRegistersOnCore_bankAgree hInv P.toEntryPremises.blocked hBNR P.current hA hS
        | exact writeRegistersOnCore_bankAgree hne hInv P.refined P.dequeued P.rings
            (validateThreadIdArg_ok_val_not_idle (by assumption)) P.current hA hS
        | exact copyRegistersOnCore_bankAgree hne hInv P.refined P.dequeued hBNR P.rings P.holders
            (validateThreadIdArg_ok_val_not_idle (by assumption))
            (validateThreadIdArg_ok_val_not_idle (by assumption)) P.current hA hS
        | exact hP (setPriorityOnCore_schedPointPrefix hInv hS)
        | exact hP (setMCPriorityOnCore_schedPointPrefix hInv hS)
        | exact hX (setThreadCpuAffinityWithMigration_savedRegsKeptExcept hInv hS)
            (setThreadCpuAffinityWithMigration_stepCovers _ _ _ _ e' _ _ hInv hS)
        | exact hO (setIPCBufferOp_stepCovers _ _ hB.1.2.1 hB.1.1 hB.2 hS).1
            (setIPCBufferOp_savedRegsKeptOffCore hB.1.2.1 hS)
        | exact hO (setTimeoutEndpoint_stepCovers _ _ hB.1.2.1 hB.1.1 hB.2 hS).1
            (setTimeoutEndpoint_savedRegsKeptOffCore hB.1.2.1 hS)
        | exact hO (copyThreadSpacesZombie_stepCovers _ _ _ _ _ _ _ _ _ hB hS).1
            (copyThreadSpacesZombie_savedRegsKeptOffCore B hB hS))

/-- **A completion's donation keeps another core's bank agreement**: the
donation (seL4-MCS `maybeDonateSchedContext`) is covered at `e'`, on a state
where the consumption and the badge register left the binding pair as the
completion was handed it, and it writes no saved register. -/
theorem completeSignalArm_donation_bankFrame {e e' : CoreId} {c0 : SeLe4n.ThreadId}
    (hne : e ≠ e') {ctx : LabelingContext} {notifId : SeLe4n.ObjId} {tid : SeLe4n.ThreadId}
    (n : SeLe4n.ObjId) {c : CoreId} {st st1 : SystemState} {badge : SeLe4n.Badge}
    (hInv : st.objects.invExt) (hBi : schedContextBindingBidirectional st)
    (hW : notificationWaitCrossCoreDispatchChecked ctx notifId tid c st = (st1, .ok (some badge))) :
    bankFrame e c0 (Architecture.writeReturnFrameToTcb st1 tid
        (Architecture.badgeReturnFrame st1 tid badge))
      (maybeDonateSchedContext (Architecture.writeReturnFrameToTcb st1 tid
        (Architecture.badgeReturnFrame st1 tid badge)) n tid) := by
  have hW' := notificationWaitCrossCoreDispatchChecked_ok_inner hW
  have hI := completeSignalArm_donationPre_objects_invExt hInv hW'
  have hB := schedContextBindingBidirectional.of_scIdLinksAgree
    (scIdLinksAgree.of_schedLinkFrame (completeSignalArm_donationPre_schedLinkFrame hInv hW')) hBi
  refine ?_
  exact bankFrame.of_kept hne (maybeDonateSchedContext_stepCovers e' _ n tid hI hB).1
    (maybeDonateSchedContext_savedRegsKeptExcept n tid hI)

/-- WS-ZA ZA6.28: **every arm `dispatchWithCapChecked` routes keeps the executing
core's agreement**: the capability-only arms by
`dispatchCapabilityOnly_bankAgree`; every IPC, notification, CSpace, registry,
declassification and audit arm is covered at another core, whose census it
keeps up to its staging into the caller, and that staging writes the caller's
return window alone. -/
theorem dispatchWithCapChecked_bankAgree {ctx : LabelingContext}
    {decoded : SyscallDecodeResult} {tid : SeLe4n.ThreadId} {ec : CoreId} {gate : SyscallGate}
    {cap : Capability} {st st' : SystemState} (P : SyscallArmPremises st ec tid)
    (hRT : st.residentsHaveTcbs) (hB : finalisingDeleteBundle st) (hBNR : st.blockedNotResident)
    (hYA : st.yieldLinksAgree) (hYN : st.yieldLinkedNotResident)
    (hPlaced : placedThreadsHaveTcbs st)
    (h : dispatchWithCapChecked ctx decoded tid ec gate cap st = .ok ((), st'))
    (hA : bankAgree ec tid st) : bankAgree ec tid st' := by
  unfold dispatchWithCapChecked at h
  cases hC : dispatchCapabilityOnly decoded cap tid ec with
  | some k =>
    rw [hC] at h
    exact dispatchCapabilityOnly_bankAgree P hRT hB hBNR hYA hYN hPlaced hC
      (dispatchCapabilityOnlyChecked_ok hC h) hA
  | none =>
  rw [hC] at h
  dsimp only at h
  have hInv := P.objInv
  have hne := ne_otherCore ec
  generalize otherCore ec = e' at hne
  have hW : ∀ {s : SystemState}, stepCovers e' st s → savedRegsWrittenFree e' st st s →
      bankFrame ec tid st s := fun hC hW => bankFrame.of_writtenFree hne hC hW
  have hF : ∀ {s : SystemState}, savedRegsKept st s → stepCovers e' st s ∧ s.objects.invExt →
      bankAgree ec tid s := fun hS hC =>
    (bankFrame.of_offCore hne hC.1 (savedRegsKeptOffCore_of_savedRegsKept hS P.dequeued hRT
      hC.1.currentKept hC.1.residentKept)).bankAgree hA
  -- the receive arm on its busy-reply-cancelled state: `.receive`, and the
  -- `.replyRecv` whose reply is skipped
  have hRecvArm : ∀ epId, receiveResolvedArm ctx decoded gate tid epId ec
      (cancelRecvBusyReply ctx tid gate decoded st) = .ok ((), st') →
      bankAgree ec tid st' := by
    intro epId h
    unfold receiveResolvedArm at h
    -- WS-SX SX4: the busy reply's holder cancelled first; it writes only the
    -- holder, blocked and so free of every other core.
    have hSC : stepCovers e' st (cancelRecvBusyReply ctx tid gate decoded st) ∧
        savedRegsWrittenFree e' st st (cancelRecvBusyReply ctx tid gate decoded st) ∧
        (cancelRecvBusyReply ctx tid gate decoded st).objects.invExt ∧
        ∀ w, ((cancelRecvBusyReply ctx tid gate decoded st).getEndpoint? epId).bind
          (·.sendHead) = some w → offCoreFree e' st w := by
      rcases cancelRecvBusyReply_cases ctx tid gate decoded st with x | ⟨hd, -, x⟩ <;> rw [x]
      · exact ⟨stepCovers_refl e' st, .refl _, hInv,
          fun _ h => offCoreFree_of_sendHead P.dequeued P.queueHeads hRT hBNR h⟩
      · exact ⟨(cancelReplyHolder_stepCovers e' st hd hInv).1,
          cancelReplyHolder_savedRegsWrittenFree hInv P.blocked hBNR,
          cancelReplyHolder_objects_invExt st hd hInv,
          fun _ h => offCoreFree_of_sendHead_cancelReplyHolder hInv P.dequeued hRT hBNR
            P.toEntryPremises.queueHeadCancelFacts h⟩
    obtain ⟨c0, w0, hIC, hHC⟩ := hSC
    have hBiC : schedContextBindingBidirectional (cancelRecvBusyReply ctx tid gate decoded st) :=
      cancelRecvBusyReply_bidirectional hInv hB.bidirectional
    generalize cancelRecvBusyReply ctx tid gate decoded st = stC at h c0 w0 hIC hHC hBiC
    by_cases hSig : receiveCompletesSignal ctx stC tid = true
    · -- seL4-MCS `receiveIPC`: the bound notification is active, so the
      -- receive completes it -- the wait writes no saved register, then the
      -- caller's badge register.
      cases hRes : resolveRecvReplyId gate decoded stC with
      | error _ => rw [hRes] at h; cases h
      | ok r =>
      rw [hRes] at h
      simp only [hSig, ↓reduceIte] at h
      obtain ⟨st1, badge, hWt, _, hPost⟩ := completeSignalArm_consumes hSig h
      subst hPost
      obtain ⟨hS, -⟩ := stepCovers_of_pair_eq
        (notificationWaitCrossCoreDispatchChecked_stepCovers e' hIC) hWt
      have h1 := notificationWaitCrossCoreDispatchChecked_savedRegsUnwritten ctx
        (receiverBoundNotification stC tid) tid ec hIC
      rw [hWt] at h1
      exact (((hW (stepCovers_trans c0 hS) (w0.trans h1.writtenFree)).trans
        (bankFrame.writeReturnFrameToTcb_caller _ h1.2)).trans
        (completeSignalArm_donation_bankFrame hne _ hIC hBiC hWt)).bankAgree hA
    simp only [Bool.not_eq_true] at hSig
    by_cases hNb : receiveFindsNothing (Syscall.wordReceiveBlocks (callerSyscallWord stC tid)) stC epId = true
    · -- WS-SX SX7.2: `NBRecv` with no sender waiting writes the caller's
      -- badge register.
      cases hRes : resolveRecvReplyId gate decoded stC with
      | error _ => rw [hRes] at h; cases h
      | ok r =>
      rw [hRes] at h
      simp only [hSig, Bool.false_eq_true, hNb, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq,
        true_and] at h
      subst h
      exact ((hW c0 w0).trans (bankFrame.writeReturnFrameToTcb_caller _ hIC)).bankAgree hA
    simp only [Bool.not_eq_true] at hNb
    split at h
    · cases h
    simp only [hSig, hNb, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i st1 dequeued summ sgi hRecv
      split at h
      · cases h
      rename_i stDon hHand
      cases h
      -- **WS-SX SX8.2**: seL4-MCS `receiveIPC`'s `maybeReturnSchedContext` first.
      obtain ⟨hRt, hRtInv⟩ := receiveReturnSchedContext_stepCovers e'
        (Syscall.wordReceiveBlocks (callerSyscallWord stC tid)) stC tid hIC
      obtain ⟨hV, hVInv⟩ := stepCovers_of_pair_eq
        (endpointReceiveWithCapsOnCore_stepCovers e' hRtInv) hRecv
      obtain ⟨hD, hDInv⟩ := applyReceiveRendezvousDonation_stepCovers e' hVInv hHand
      obtain ⟨w1, i1⟩ := receiveArmCompletion_savedRegsWrittenFree (e := e') (base := st)
        hRtInv (fun w hw => hHC w (by
          rw [← receiveReturnSchedContext_getEndpoint? _ stC tid hIC]; exact hw)) hRecv hHand
      exact ((hW (stepCovers_trans c0 (stepCovers_trans hRt (stepCovers_trans hV hD)))
        (w0.trans ((savedRegsWrittenFree.receiveReturn _ stC tid hIC).trans w1))).trans
        (bankFrame.stageDeliveredMessage_caller _ i1)).bankAgree hA
    · cases h
  cases hId : decoded.operation <;> rw [hId] at h <;> dsimp only at h
  all_goals first | (cases h; done) | skip
  case none.auditRead =>
    repeat' split at h
    all_goals first | (cases h; done) | skip
    rename_i hA'
    cases h
    rw [auditReadFromCore_frame _ _ _ _ _ _ _ hA']
    exact (bankFrame.writeCallReturnWord_caller _ hInv).bankAgree hA
  case none.auditDrain =>
    repeat' split at h
    all_goals first | (cases h; done) | skip
    rename_i hA'
    cases h
    unfold auditDrainVisiblePrefix at hA'
    split at hA'
    · dsimp only at hA'
      split at hA'
      case isFalse => cases hA'
      cases hA'
      refine (bankFrame.trans ?_ (bankFrame.writeCallReturnWord_caller _ ?_)).bankAgree hA
      · exact bankFrame.of_frame rfl rfl rfl
      · exact hInv
    · cases hA'
  all_goals
    cases hT : cap.target <;> rw [hT] at h <;> dsimp only at h
  all_goals first | (cases h; done) | skip
  case none.send.object epId =>
    split at h
    · cases h; exact hA
    split at h
    · cases h
    rename_i hSend
    obtain ⟨hS, hSInv⟩ := stepCovers_of_pair_eq
      (endpointSendCrossCoreDispatchChecked_stepCovers e' hInv) hSend
    have hCv := (stepCovers_clearStash_stage hS hSInv
      (fun x hx => stageWokenDelivery_keyFrame x _ _ hx) h).1
    split at h
    · cases h
    rename_i hClr
    cases h
    exact (hW hCv (sendArm_savedRegsWrittenFree _ P hRT hBNR hSend hClr)).bankAgree hA
  case none.receive.object epId =>
    split at h
    · cases h
    exact hRecvArm epId h
  case none.call.object epId =>
    split at h
    · rename_i s1 summ _ hCall
      cases h
      obtain ⟨hS, hSInv⟩ := stepCovers_of_pair_eq
        (endpointCallCrossCoreDispatchChecked_stepCovers e' hInv) hCall
      have hC := (stepCoversInv_trans hS
        (stageWokenDelivery_keyFrame s1 ((st.getEndpoint? epId).bind (·.recvHead))
          summ.capInfo hSInv).stepCoversInv).1
      -- WS-SX SX45: the call may write its caller's saved registers (a call
      -- that links no reply moves its program counter to its restart PC), and
      -- the caller is then current on no core of `ec`'s, so the agreement
      -- reads it nowhere; every other thread it writes is free of `ec`.
      have hNC := (endpointCallCrossCoreDispatchChecked_caller_not_runnable ctx epId tid _ ec st
        _ _ _ hCall).2
      have hK := fun n => callArm_savedRegsWrittenFree_ne_caller (e := e') n P hRT hBNR hCall
      refine (bankFrame.mk (hC.banksKept ec hne) (fun t ht => hC.currentKept ec hne t ht)
        fun t ht => ?_).bankAgree hA
      by_cases hT : t = tid
      · subst hT
        rw [Architecture.stageWokenDelivery_scheduler_eq] at ht
        exact absurd ht hNC
      · rcases hK _ t hT with x | x
        · rw [x]
        · exact absurd (hC.currentKept ec hne t ht) (x ec hne).1
    · cases h
  case none.reply.replyCap rid =>
    repeat' split at h
    all_goals first | (cases h; done) | skip
    exact (hW (replyTransferOnCoreChecked_stepCovers e' hInv h).1
      (replyTransferOnCoreChecked_savedRegsWrittenFree P.dequeued hRT hBNR hInv P.refined P.rings h)).bankAgree hA
  case none.cspaceMint.object cnodeId =>
    repeat' split at h
    all_goals first | (cases h; done) | skip
    all_goals
      unfold cspaceMintChecked at h
      dsimp only at h
      split at h
      · exact hF (cspaceMintWithCdt_savedRegsKept hInv h)
          ((cspaceMintWithCdt_keyFrame _ _ _ _ _ _ hInv h).stepCoversInv (e := e')
            (hRes := by rw [cspaceMintWithCdt_machine_eq h])
            (hBank := banksKeptOffCore_of_eq (by rw [cspaceMintWithCdt_machine_eq h]))
            (hFp := by rw [cspaceMintWithCdt_machine_eq h]))
      · cases h
  case none.cspaceCopy.object cnodeId =>
    repeat' split at h
    all_goals first | (cases h; done) | skip
    unfold cspaceCopyChecked at h
    dsimp only at h
    split at h
    · exact hF (cspaceCopy_savedRegsKept hInv h)
        ((cspaceCopy_keyFrame _ _ _ _ _ hInv h).stepCoversInv (e := e')
          (hRes := by rw [cspaceCopy_machine_eq h])
          (hBank := banksKeptOffCore_of_eq (by rw [cspaceCopy_machine_eq h]))
          (hFp := by rw [cspaceCopy_machine_eq h]))
    · cases h
  case none.cspaceMove.object cnodeId =>
    repeat' split at h
    all_goals first | (cases h; done) | skip
    unfold cspaceMoveChecked at h
    dsimp only at h
    split at h
    · exact hF (cspaceMove_savedRegsKept hInv h)
        ((cspaceMove_keyFrame _ _ _ _ hInv h).stepCoversInv (e := e')
          (hRes := by rw [cspaceMove_machine_eq h])
          (hBank := banksKeptOffCore_of_eq (by rw [cspaceMove_machine_eq h]))
          (hFp := by rw [cspaceMove_machine_eq h]))
    · cases h
  case none.notificationSignal.object notifId =>
    try dsimp only at h
    split at h
    · rename_i hSig
      obtain ⟨hS, hSInv⟩ := stepCovers_of_pair_eq
        (notificationSignalBoundCrossCoreDispatchChecked_stepCovers e' hInv hB.bidirectional) hSig
      cases h
      exact (hW hS (notificationSignalArm_savedRegsWrittenFree P hRT hBNR hSig)).bankAgree hA
    · cases h
  case none.notificationWait.object notifId =>
    split at h
    · cases h; exact (bankFrame.writeReturnFrameToTcb_caller _ hInv).bankAgree hA
    unfold completeSignalArm at h
    split at h
    · rename_i hWt
      cases h
      obtain ⟨hS, hSInv⟩ := stepCovers_of_pair_eq
        (notificationWaitCrossCoreDispatchChecked_stepCovers e' hInv) hWt
      have h1 := notificationWaitCrossCoreDispatchChecked_savedRegsUnwritten ctx notifId tid ec
        P.objInv
      rw [hWt] at h1
      exact (((bankFrame.of_unwritten hne hS h1).trans
        (bankFrame.writeReturnFrameToTcb_caller _ h1.2)).trans
        (completeSignalArm_donation_bankFrame hne _ hInv hB.bidirectional hWt)).bankAgree hA
    · rename_i hWt
      cases h
      have h1 := notificationWaitCrossCoreDispatchChecked_savedRegsUnwritten ctx notifId tid ec
        P.objInv
      rw [hWt] at h1
      have hI1 : (notificationWaitOnCore notifId tid ec st).1.objects.invExt :=
        notificationWaitOnCore_preserves_objects_invExt notifId tid ec st hInv
      rw [notificationWaitCrossCoreDispatchChecked_ok_inner hWt] at hI1
      exact ((bankFrame.of_unwritten hne (stepCovers_of_pair_eq
        (notificationWaitCrossCoreDispatchChecked_stepCovers e' hInv) hWt).1 h1).trans
        (bankFrame.of_kept hne (maybeReturnSchedContext_stepCovers e' _ notifId tid hI1).1
          (maybeReturnSchedContext_savedRegsKeptExcept notifId tid hI1))).bankAgree hA
    · cases h
  case none.replyRecv.object epId =>
    split at h
    · cases h
    -- WS-SX SX6.1: an extra capability that does not look up skips the reply,
    -- and the receive runs alone
    split at h
    · exact hRecvArm epId h
    -- the reply's resolution: refused, a reply with no caller (the receive
    -- runs, as on a skipped reply), or a caller to answer
    split at h
    · cases h
    · exact hRecvArm epId h
    repeat' split at h
    -- WS-SX SX33: a refused reply runs the receive alone, as the skip does
    all_goals first | (cases h; done) | (exact hRecvArm epId h) | skip
    · -- seL4-MCS `handleReplyRecv` whose receive completes the bound
      -- notification: the reply leg, the wait, then the caller's badge register.
      obtain ⟨st1, hR, hOr⟩ := replyRecvCompletesSignalArm_cases h
      obtain ⟨hC1, hI1⟩ := replyTransferOnCoreChecked_stepCovers e' hInv hR
      have w1 := replyTransferOnCoreChecked_savedRegsWrittenFree (e := e') P.dequeued hRT hBNR
        hInv P.refined P.rings hR
      rcases hOr with rfl | ⟨st2, badge, _, _, hWt, _, rfl⟩
      · exact (hW hC1 w1).bankAgree hA
      · obtain ⟨hS, -⟩ := stepCovers_of_pair_eq
          (notificationWaitCrossCoreDispatchChecked_stepCovers e' hI1) hWt
        have h1 := notificationWaitCrossCoreDispatchChecked_savedRegsUnwritten ctx
          (receiverBoundNotification st1 tid) tid ec hI1
        rw [hWt] at h1
        exact (((hW (stepCovers_trans hC1 hS) (w1.trans h1.writtenFree)).trans
          (bankFrame.writeReturnFrameToTcb_caller _ h1.2)).trans
          (completeSignalArm_donation_bankFrame hne _ hI1
            (replyTransferOnCoreChecked_bindingPair hInv (schedContextBindingPair_of_consistent
              hB.2.binding hB.1.1.donationOwnerValid) hR).1 hWt)).bankAgree hA
    rename_i summ stR hRR
    cases h
    replace hRR := (replyRecvTransferOnCore_ok hRR).2
    obtain ⟨hS, hSInv⟩ := endpointReplyRecvOnCore_stepCovers e' hInv hRR
    obtain ⟨w, i⟩ := endpointReplyRecvOnCore_savedRegsWrittenFree P.dequeued P.queueHeads hRT
      hBNR hInv hRR
    exact ((hW hS w).trans (bankFrame.stageDeliveredMessage_caller _ i)).bankAgree hA
  case none.declassify.auditTrail code =>
    split at h
    · cases h
    unfold declassifyObjectFromCore at h
    repeat' split at h
    all_goals first | (cases h; done) | skip
    rw [(authorizeDeclassificationOnCore_frame _ _ _ _ _ _ _ _ _ h).1]
    exact (bankFrame.of_frame rfl rfl rfl).bankAgree hA
  case none.declassifySignal.auditTrail code =>
    split at h
    · cases h
    try dsimp only at h
    split at h
    · rename_i hSig
      obtain ⟨hS, hSInv⟩ := stepCovers_of_pair_eq
        (notificationSignalDeclassifiedCrossCoreDispatch_stepCovers e' hInv hB.bidirectional) hSig
      cases h
      exact (hW hS (declassifySignalArm_savedRegsWrittenFree P hRT hBNR hSig)).bankAgree hA
    · cases h

/-! ### The yield, the taint pass and the checked dispatch -/

/-- **The yield establishes the executing core's match**: its charge keeps the
store well formed and ends in the budget-aware scheduler, which restores its
choice into the bank. -/
theorem yieldOnCore_contextMatchesCurrentOnCore {st st' : SystemState} {e : CoreId}
    (hInv : st.objects.invExt) (h : yieldOnCore st e = .ok st') :
    contextMatchesCurrentOnCore st' e := by
  unfold yieldOnCore at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i st1 hCharge
  exact scheduleEffectiveOnCore_establishes_contextMatchesCurrentOnCore st1 e st'
    (yieldChargeOnCore_savedRegsUnwritten hInv hCharge).2 h

/-- The taint pass writes taint words alone: no saved register, slot or bank. -/
theorem bankFrame.of_taint {e : CoreId} {c0 : SeLe4n.ThreadId} (plan : TaintPlan)
    (pre post : SystemState) : bankFrame e c0 post (applySyscallTaint plan pre post) :=
  ⟨by rw [applySyscallTaint_machine], .of_eq (by rw [applySyscallTaint_scheduler]),
    fun t _ => by
      rw [savedRegsKeptExcept.of_objectsAgreeOffTaint (W := fun _ => False)
        (applySyscallTaint_objectsAgreeOffTaint _ _ _) t id]⟩

/-- WS-ZA ZA6.28: **the checked syscall dispatch keeps the executing core's
agreement**: the yield establishes the match, the capability resolution is a
read, every routed arm keeps the agreement (`dispatchWithCapChecked_bankAgree`),
and the taint pass writes taint words alone. -/
theorem dispatchSyscallChecked_bankAgree {ctx : LabelingContext}
    {decoded : SyscallDecodeResult} {tid : SeLe4n.ThreadId} {e : CoreId} {st st' : SystemState}
    (P : SyscallArmPremises st e tid) (hRT : st.residentsHaveTcbs)
    (hB : finalisingDeleteBundle st) (hBNR : st.blockedNotResident) (hYA : st.yieldLinksAgree)
    (hYN : st.yieldLinkedNotResident) (hPlaced : placedThreadsHaveTcbs st)
    (h : dispatchSyscallChecked ctx decoded tid e st = .ok ((), st'))
    (hA : bankAgree e tid st) : bankAgree e tid st' := by
  have hInv := P.objInv
  unfold dispatchSyscallChecked at h
  split at h
  · cases h
  by_cases hY : decoded.operation = .yield
  · simp only [hY, ↓reduceIte, dispatchYield] at h
    split at h
    · cases h
    · rename_i hYieldOk
      cases h
      exact bankAgree_of_match (yieldOnCore_contextMatchesCurrentOnCore hInv hYieldOk)
  simp only [hY, ↓reduceIte] at h
  split at h <;> try (cases h; done)
  split at h
  · cases h
  rename_i stPost hD
  cases h
  suffices hP : bankAgree e tid stPost from
    checkedArmTaint_induct (bankAgree e tid) (fun _ _ _ h => (bankFrame.of_taint _ _ _).bankAgree h) hP
  obtain ⟨-, cap, -, -, -, hD⟩ := dispatchSyscallArmChecked_ok hD
  exact dispatchWithCapChecked_bankAgree P hRT hB hBNR hYA hYN hPlaced hD hA

/-- WS-ZA ZA6.28: **the checked syscall entry keeps the executing core's
agreement**: the register and decode reads write nothing, the IPC-buffer fill
writes one core's TLB, and the dispatch keeps it
(`dispatchSyscallChecked_bankAgree`). -/
theorem syscallEntryChecked_bankAgree {ctx : LabelingContext}
    {layout : SeLe4n.SyscallRegisterLayout} {e : CoreId} {regCount : Nat}
    {st st' : SystemState} {c0 : SeLe4n.ThreadId} (E : EntryPremises st) (hReady : st.retypeReady)
    (hNI : ∀ tid, st.scheduler.currentOnCore e = some tid → isIdleThreadId tid = false)
    (hRT : st.residentsHaveTcbs) (hB : finalisingDeleteBundle st) (hBNR : st.blockedNotResident)
    (hYA : st.yieldLinksAgree) (hYN : st.yieldLinkedNotResident)
    (hPlaced : placedThreadsHaveTcbs st) (hC0 : st.scheduler.currentOnCore e = some c0)
    (h : syscallEntryChecked ctx layout e regCount st = .ok ((), st'))
    (hA : bankAgree e c0 st) : bankAgree e c0 st' := by
  unfold syscallEntryChecked at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i tid hCur
  rw [hC0] at hCur; cases hCur
  split at h
  · cases h
  rename_i regs s hLk
  split at h
  · cases h
  rename_i decoded hDec
  have hF := SystemState.RunQueueStage.of_frame (st := st)
    (st' := st) rfl rfl rfl
  exact dispatchSyscallChecked_bankAgree (st := st)
    ((E.of_ipcFrame hF (IpcFrame.of_frame rfl fun _ => rfl)).arm hC0 (hNI c0 hC0) hReady)
    hRT (finalisingDeleteBundle.of_objects_scheduler_eq (s := st) rfl rfl hB) hBNR hYA hYN
    hPlaced h hA

end SeLe4n.Kernel
