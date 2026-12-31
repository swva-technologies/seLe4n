/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.EntryWrites

/-! # A syscall that builds objects in their range writes only their declared pages

WS-UC UC9: a retype of a kind built in its range (`carvesIntoRange`) has each
object built inside the untyped's range by the region extern, and its cells hold
the object from the build on.  The ledger's writes reach memory at the entry's
commit, after the build, so one landing in such a range would overwrite an object
built in the same entry.  None does: a syscall whose checked dispatch runs a
retype that builds in its range, read from the state the dispatch was handed,
hands the commit nothing beyond what was owed before it but the zero of each
table range's declared page (`CarveRequest.regionWrite`, WS-UC UC10), which
holds no cell (`dispatchSyscallChecked_retype_region`); the checked syscall
entry, whose register and decode reads record nothing, likewise
(`syscallEntryChecked_retype_region`).  The arm's half is
`WritesStage.untypedRetypeInvoke_region`: such a call owes no clearing reset (it
stops after one instead, `untypedRetypeStops`) and carves kinds whose only
scrub is that zero.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture

/-- WS-UC UC9: **the checked dispatch of a retype that builds in its range
records only its declared pages' zeroes**: the retype the dispatch runs, its operands read
from the state it was handed, carves a kind built in its range without
stopping; everything the dispatch records up to its return is then what was
owed before it. -/
theorem dispatchSyscallChecked_retype_region {ctx : LabelingContext}
    {decoded : SyscallDecodeResult} {tid : SeLe4n.ThreadId} {c : Concurrency.CoreId}
    {st st' : SystemState} {u : Unit} {args : SyscallArgDecode.UntypedRetypeArgs}
    {rootAddr : SeLe4n.CPtr} {req : CarveRequest} {src dst : CSpaceAddr}
    (hId : decoded.operation = .untypedRetype)
    (hRoot : callerExtraCapAddr? st tid decoded.msgInfo.extraCaps 0 = some rootAddr)
    (hArgs : Architecture.SyscallArgDecode.decodeUntypedRetypeArgs decoded = .ok args)
    (hReq : carveRequestOf? st c args.newType args.sizeBits = .ok req)
    (hSlots : resolveRetypeSlots tid decoded.capAddr rootAddr args.nodeIndex args.nodeDepth
      args.nodeOffset args.numObjects st = .ok (src, dst))
    (hK : carvesIntoRange req.kindWord = true)
    (hNS : untypedRetypeStops src req st = false)
    (h : dispatchSyscallChecked ctx decoded tid c st = .ok (u, st')) :
    ∃ k, WritesStage req.regionWrite k st st' := by
  unfold dispatchSyscallChecked at h
  split at h
  · cases h
  simp only [hId, reduceCtorEq, ↓reduceIte] at h
  split at h
  · rename_i tcb _
    try dsimp only at h
    split at h
    · cases h
    · rename_i stPost hArm
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have hT := WritesStage.checkedArmTaint (P := fun _ => False) (ctx := ctx) (decoded := decoded)
        (tid := tid) (c := c) (st := st) (stPost := stPost)
        (gate := { callerId := tid, cspaceRootCap := tcb.cspaceRootCap,
                   capAddr := decoded.capAddr,
                   requiredRight := operationRequiredRight .untypedRetype })
      unfold dispatchSyscallArmChecked at hArm
      simp only [hId, reduceCtorEq, ↓reduceIte] at hArm
      unfold operationInvokeTyped at hArm
      split at hArm
      · split at hArm <;> cases hArm
      rename_i cap s1 hRes
      split at hArm
      · cases hArm
      split at hArm
      · cases hArm
      split at hArm
      · have hs1 : s1 = st := by
          unfold syscallResolveCap at hRes
          repeat' split at hRes
          all_goals first | (cases hRes; done) | (cases hRes; rfl) | skip
          all_goals (simp only [Except.ok.injEq, Prod.mk.injEq] at hRes; exact hRes.2.symm)
        subst hs1
        unfold dispatchWithCapChecked at hArm
        unfold dispatchCapabilityOnly at hArm
        rw [hId] at hArm
        dsimp only at hArm
        (try unfold dispatchCapabilityOnlyChecked at hArm)
        (try rw [hId] at hArm)
        (try dsimp only at hArm)
        cases hTg : cap.target with
        | object _ =>
          rw [hTg] at hArm
          dsimp only at hArm
          unfold untypedRetypeFromCap at hArm
          rw [hRoot, hArgs] at hArm
          dsimp only at hArm
          rw [hReq] at hArm
          dsimp only at hArm
          rw [hSlots] at hArm
          dsimp only at hArm
          rcases WritesStage.untypedRetypeInvoke_region hArm hK with ⟨hS, -⟩ | hP
          · rw [hS] at hNS; cases hNS
          · exact ⟨_, hP.trans (hT.weaken fun _ hF => hF.elim)⟩
        | _ => rw [hTg] at hArm; cases hArm
      · cases hArm
  all_goals cases h

/-- WS-UC UC9: **the checked syscall entry of a retype that builds in its
range records only its declared pages' zeroes**: the entry's caller, register and decode
reads change no state, so the dispatch runs on the entry's own state
(`dispatchSyscallChecked_retype_region`), and the whole entry, up to the
commit, hands the commit only what was owed before it and those zeroes. -/
theorem syscallEntryChecked_retype_region {ctx : LabelingContext}
    {layout : SeLe4n.SyscallRegisterLayout} {e : Concurrency.CoreId} {regCount : Nat}
    {st st' : SystemState} {tid : SeLe4n.ThreadId} {regs : RegisterFile}
    {decoded : SyscallDecodeResult} {args : SyscallArgDecode.UntypedRetypeArgs}
    {rootAddr : SeLe4n.CPtr} {req : CarveRequest} {src dst : CSpaceAddr}
    (hCur : st.scheduler.currentOnCore e = some tid)
    (hRegs : ∃ x, lookupThreadRegisterContext tid st = .ok (regs, x))
    (hDec : Architecture.RegisterDecode.decodeSyscallArgsFromState
      (threadOperationCode st tid layout regs) st tid layout regs regCount = .ok decoded)
    (hId : decoded.operation = .untypedRetype)
    (hRoot : callerExtraCapAddr? st tid decoded.msgInfo.extraCaps 0 = some rootAddr)
    (hArgs : Architecture.SyscallArgDecode.decodeUntypedRetypeArgs decoded = .ok args)
    (hReq : carveRequestOf? st e args.newType args.sizeBits = .ok req)
    (hSlots : resolveRetypeSlots tid decoded.capAddr rootAddr args.nodeIndex args.nodeDepth
      args.nodeOffset args.numObjects st = .ok (src, dst))
    (hK : carvesIntoRange req.kindWord = true)
    (hNS : untypedRetypeStops src req st = false)
    (h : syscallEntryChecked ctx layout e regCount st = .ok ((), st')) :
    ∃ k, WritesStage req.regionWrite k st st' := by
  obtain ⟨x, hR⟩ := hRegs
  unfold syscallEntryChecked at h
  split at h
  · cases h
  rw [hCur] at h
  dsimp only at h
  rw [hR] at h
  dsimp only at h
  rw [hDec] at h
  dsimp only at h
  exact dispatchSyscallChecked_retype_region hId hRoot hArgs hReq hSlots hK hNS h

/-- WS-UC UC9: **the ABI seam of a retype that builds in its range records only
its declared pages' zeroes**: the argument spill writes a register file and nothing else
(`writeFfiRegistersToTcb`), the checked entry records only those zeroes
(`syscallEntryChecked_retype_region`, its operands read from the spilled
state), and the report pop records nothing; so everything the seam hands the
commit is what was owed before the syscall and those zeroes. -/
theorem syscallDispatchFromAbi_retype_region {ctx : LabelingContext} {e : Concurrency.CoreId}
    {syscallNum : UInt32} {x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64}
    {st st' sE : SystemState} {outcome : Architecture.SyscallOutcome} {tid : SeLe4n.ThreadId}
    {regs : RegisterFile} {decoded : SyscallDecodeResult}
    {args : SyscallArgDecode.UntypedRetypeArgs} {rootAddr : SeLe4n.CPtr} {req : CarveRequest}
    {src dst : CSpaceAddr}
    (hCur : st.scheduler.currentOnCore e = some tid)
    (hCurS : (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6).scheduler.currentOnCore e = some tid)
    (hRegs : ∃ x, lookupThreadRegisterContext tid (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6) = .ok (regs, x))
    (hDec : Architecture.RegisterDecode.decodeSyscallArgsFromState
      (threadOperationCode (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6) tid SeLe4n.arm64DefaultLayout regs)
      (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6) tid SeLe4n.arm64DefaultLayout regs 32 = .ok decoded)
    (hId : decoded.operation = .untypedRetype)
    (hRoot : callerExtraCapAddr? (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6) tid decoded.msgInfo.extraCaps 0 = some rootAddr)
    (hArgs : Architecture.SyscallArgDecode.decodeUntypedRetypeArgs decoded = .ok args)
    (hReq : carveRequestOf? (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6) e args.newType args.sizeBits = .ok req)
    (hSlots : resolveRetypeSlots tid decoded.capAddr rootAddr args.nodeIndex args.nodeDepth
      args.nodeOffset args.numObjects (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6) = .ok (src, dst))
    (hK : carvesIntoRange req.kindWord = true)
    (hNS : untypedRetypeStops src req (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6) = false)
    (hE : syscallEntryChecked ctx SeLe4n.arm64DefaultLayout e 32
      (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6) = .ok ((), sE))
    (h : Platform.FFI.syscallDispatchFromAbi ctx e syscallNum x0 x1 x2 x3 x4 x5
      x6 elr spsr spEl0 x30 st = .ok (outcome, st')) :
    ∃ k, WritesStage req.regionWrite k st st' := by
  have hRegion := syscallEntryChecked_retype_region hCurS hRegs hDec hId hRoot
    hArgs hReq hSlots hK hNS hE
  have hWr : (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5
      x6).pendingPhysicalWrites = st.pendingPhysicalWrites :=
    WritesStage.pending_eq_of_false (k := 0) (WritesStage.of_ledger_eq
      (by rw [Platform.FFI.writeFfiRegistersToTcb_eq_updateTcb]; ledger_close)
      (by rw [Platform.FFI.writeFfiRegistersToTcb_eq_updateTcb]; ledger_close))
  unfold Platform.FFI.syscallDispatchFromAbi at h
  rw [hCur] at h
  dsimp only at h
  split at h
  · cases h; exact ⟨0, WritesStage.of_pending_eq rfl⟩
  rw [hE] at h
  dsimp only at h
  cases h
  obtain ⟨k, hRg⟩ := hRegion
  refine ⟨0 + k + 0, ((WritesStage.of_pending_eq (k := 0) hWr).trans hRg).trans
    (WritesStage.of_ledger_eq (k := 0) ?_ ?_)⟩ <;> ledger_close

/-- WS-UC UC9: **the syscall step of a retype that builds in its range hands
the commit only its declared pages' zeroes** from a drained start: the seam
records only those (`syscallDispatchFromAbi_retype_region`), and the return staging, the
scheduling point and the activation write none. -/
theorem syscallDispatchCrossCoreStep_retype_region {ctx : LabelingContext} {e : Concurrency.CoreId}
    {syscallNum : UInt32} {x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64}
    {st st' sE : SystemState} {outcome : Architecture.SyscallOutcome} {tid : SeLe4n.ThreadId}
    (hD : st.pendingPhysicalWrites = [])
    {regs : RegisterFile} {decoded : SyscallDecodeResult}
    {args : SyscallArgDecode.UntypedRetypeArgs} {rootAddr : SeLe4n.CPtr} {req : CarveRequest}
    {src dst : CSpaceAddr}
    (hCur : st.scheduler.currentOnCore e = some tid)
    (hCurS : (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6).scheduler.currentOnCore e = some tid)
    (hRegs : ∃ x, lookupThreadRegisterContext tid (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6) = .ok (regs, x))
    (hDec : Architecture.RegisterDecode.decodeSyscallArgsFromState
      (threadOperationCode (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6) tid SeLe4n.arm64DefaultLayout regs)
      (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6) tid SeLe4n.arm64DefaultLayout regs 32 = .ok decoded)
    (hId : decoded.operation = .untypedRetype)
    (hRoot : callerExtraCapAddr? (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6) tid decoded.msgInfo.extraCaps 0 = some rootAddr)
    (hArgs : Architecture.SyscallArgDecode.decodeUntypedRetypeArgs decoded = .ok args)
    (hReq : carveRequestOf? (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6) e args.newType args.sizeBits = .ok req)
    (hSlots : resolveRetypeSlots tid decoded.capAddr rootAddr args.nodeIndex args.nodeDepth
      args.nodeOffset args.numObjects (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6) = .ok (src, dst))
    (hK : carvesIntoRange req.kindWord = true)
    (hNS : untypedRetypeStops src req (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6) = false)
    (hE : syscallEntryChecked ctx SeLe4n.arm64DefaultLayout e 32
      (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6) = .ok ((), sE))
    (hA : Platform.FFI.syscallDispatchFromAbi ctx e syscallNum x0 x1 x2 x3 x4 x5
      x6 elr spsr spEl0 x30 st = .ok (outcome, st')) :
    ∀ w ∈ (syscallDispatchCrossCoreStep ctx e syscallNum x0 x1 x2 x3 x4 x5
      x6 elr spsr spEl0 x30 st).1.2.2.2.1.toList, req.regionWrite w := by
  rw [syscallDispatchCrossCoreStep_of_ok hA]
  dsimp only
  rw [SystemState.toList_drainedPhysicalWrites]
  have hS := syscallDispatchFromAbi_retype_region hCur hCurS hRegs hDec hId hRoot hArgs hReq
    hSlots hK hNS hE hA
  have hK : WritesStage (fun _ => False) 0 st' (activateThreadOnCore
      (CoreDispatch.settleResidencyOnCore
        (CoreDispatch.scheduleLocalSuccessorFrom (st.scheduler.currentOnCore e)
          (dropReturnedContextCaller
            (contextReturnableAtEntry (syscallNumberIsReplyRecv syscallNum) st
              (st.scheduler.currentOnCore e))
            (st.scheduler.currentOnCore e) (stageCallerReturnFor (st.scheduler.currentOnCore e) st' e
              outcome) e)
          e)
        e)
      e) :=
    WritesStage.of_ledger_eq (by ledger_close) (by ledger_close)
  obtain ⟨_, ws, hWritten, -, hP⟩ := hS
  rw [WritesStage.pending_eq_of_false hK, hWritten, hD, List.nil_append]
  exact hP

end SeLe4n.Kernel
