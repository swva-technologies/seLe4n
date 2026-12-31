-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.CrossCore.CapTransferDelivered
import SeLe4n.Kernel.IPC.CrossCore.LongCallInPlace
import SeLe4n.Kernel.IPC.CrossCore.FaultReceiveInPlace

/-!
# A capability-carrying call rendezvous, delivered in place

The specification's call transfers the caller's capabilities on the state the
call rendezvous left, then decides the scheduling-context donation on the state
the transfer left.  The transfer writes CNode slots, their derivation links, an
untyped source's free index and the receiver's buffer and space-slot link words,
never a thread's state, so a rendezvous that donates nothing still donates
nothing after it (`receiveTransferCaps_keepsBindings`).  The in-place call
(`performCallCapsDelivered`) is the rendezvous, the transfer in place
(`capTransferK`) and the frame carrying the transfer's report
(`callRendezvousCaps_eq_delivered`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-! ## The transfer keeps every thread's binding -/

/-- Two threads that differ at most in their space-slot link words. -/
def TCB.sameOffLinks (t t' : TCB) : Prop := t'.withoutLinks = t.withoutLinks

/-- The states after `B` that keep every thread of `B` as it was, up to its
space-slot link words, and make no other object a thread. -/
def KeepsBindings (B s : SystemState) : Prop :=
  ∀ (tid : SeLe4n.ThreadId) (tcb' : TCB),
    s.objects[tid.toObjId]? = some (.tcb tcb') →
    ∃ tcb, B.objects[tid.toObjId]? = some (.tcb tcb) ∧ TCB.sameOffLinks tcb tcb'

theorem KeepsBindings.refl (B : SystemState) : KeepsBindings B B :=
  fun _ t h => ⟨t, h, rfl⟩

/-- A thread's scheduling-context binding is not a link word. -/
theorem KeepsBindings.sameSchedContextBindings {B s : SystemState} (h : KeepsBindings B s) :
    sameSchedContextBindings B s := by
  intro tid tcb' hO
  obtain ⟨t, hB, hE⟩ := h tid tcb' hO
  exact ⟨t, hB, (congrArg TCB.schedContextBinding hE).symm⟩

/-- A write of one present key that keeps a thread a thread up to its link
words, and makes nothing else a thread, keeps every thread. -/
theorem KeepsBindings.mapValueAt {B s : SystemState} (h : KeepsBindings B s) (k : SeLe4n.ObjId)
    (F : KernelObject → KernelObject)
    (hF : ∀ o t', F o = .tcb t' → ∃ t, o = .tcb t ∧ TCB.sameOffLinks t t') :
    KeepsBindings B { s with objects := s.objects.mapValueAt k F } := by
  intro tid tcb' hO
  simp only [ObjectStore.getElem?_mapValueAt] at hO
  split at hO
  · cases hg : s.objects[tid.toObjId]? with
    | none => rw [hg] at hO; cases hO
    | some o =>
      rw [hg] at hO
      simp only [Option.map_some, Option.some.injEq] at hO
      obtain ⟨t, rfl, hb⟩ := hF o tcb' hO
      obtain ⟨t0, h0, e0⟩ := h tid t hg
      exact ⟨t0, h0, hb.trans e0⟩
  · exact h tid tcb' hO

theorem KeepsBindings.setSlotLinkWords {B s : SystemState} (h : KeepsBindings B s)
    (o : SeLe4n.ObjId) (sl : SeLe4n.Slot) (f : LinkField) (c : UInt32) (w : UInt64) :
    KeepsBindings B (s.setSlotLinkWords o sl f c w) := by
  rw [setSlotLinkWords_eq_modifyObject _ _ _ _ _ _,
    SystemState.modifyObject_eq_mapValueAt _ _ _]
  refine h.mapValueAt o _ ?_
  intro ob t' hEq
  cases ob <;> simp only [KernelObject.setLinkWords] at hEq <;> try cases hEq
  case tcb t => exact ⟨t, rfl, rfl⟩

theorem KeepsBindings.linkAddChild {B s : SystemState} (h : KeepsBindings B s) (p c : SlotRef) :
    KeepsBindings B (s.linkAddChild p c) := by
  unfold SystemState.linkAddChild
  dsimp only
  split <;> (repeat apply KeepsBindings.setSlotLinkWords) <;> exact h

theorem KeepsBindings.cdtAddChild {B s : SystemState} (h : KeepsBindings B s) (p c : SlotRef)
    (op : DerivationOp) : KeepsBindings B (s.cdtAddChild p c op) :=
  KeepsBindings.linkAddChild (s := s.modifyCdt _) h p c

theorem KeepsBindings.storeObject_cnode {B s s' : SystemState} (h : KeepsBindings B s)
    (k : SeLe4n.ObjId) (cn0 cn : CNode) (hk : s.objects[k]? = some (.cnode cn0))
    (hS : storeObject k (.cnode cn) s = .ok ((), s')) : KeepsBindings B s' := by
  have hg : s.objects[k]? = some (.cnode cn0) := by
    exact hk
  unfold storeObject at hS
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hS
  rw [← hS]
  have := h.mapValueAt k (fun _ => .cnode cn) (fun _ _ hE => by cases hE)
  rw [ObjectStore.insert_eq_mapValueAt_of_findsKey _ (ObjectStore.findsKey_of_getElem? hg)]
  exact this

theorem KeepsBindings.storeCNodeWith {B s : SystemState} (h : KeepsBindings B s)
    (k : SeLe4n.ObjId) (f : CNode → CNode) : KeepsBindings B (s.storeCNodeWith k f) := by
  rcases SystemState.storeCNodeWith_cases s k f with ⟨cn, hk, hS⟩ | e
  · exact h.storeObject_cnode k cn (f cn) hk hS
  · rw [e]; exact h

theorem KeepsBindings.untypedSourceSetFull {B s : SystemState} (h : KeepsBindings B s)
    (src : CSpaceAddr) (cap : Capability) : KeepsBindings B (untypedSourceSetFull s src cap) :=
  untypedSourceSetFull_of (P := KeepsBindings B) h (fun _ => h.storeCNodeWith _ _)

theorem KeepsBindings.ipcTransferSingleCap {B s s' : SystemState} (h : KeepsBindings B s)
    (cap : Capability) (src : SlotRef) (dst : CSpaceAddr)
    (hT : ipcTransferSingleCap cap src dst s = .ok ((), s')) : KeepsBindings B s' := by
  obtain ⟨_, s2, -, -, -, hIns, rfl⟩ := ipcTransferSingleCap_ok_cases hT
  obtain ⟨cn, hC, -, -, hS⟩ := cspaceInsertSlot_ok_decompose _ _ _ _ hIns
  exact ((h.storeObject_cnode _ cn _ ((SystemState.getCNode?_eq_some_iff _ _ _).mp hC)
    hS).cdtAddChild _ _ _).untypedSourceSetFull _ _

theorem KeepsBindings.recordUnwrappedBadge {B s : SystemState} (h : KeepsBindings B s)
    (rtcb : TCB) (i : Nat) (b : SeLe4n.Badge) :
    KeepsBindings B (recordUnwrappedBadge s rtcb i b) := by
  have hO := recordUnwrappedBadge_objects s rtcb i b
  exact fun tid t ht => h tid t (hO ▸ ht)

/-- **The transfer keeps every thread's binding**. -/
theorem receiveTransferCaps_keepsBindings
    (req : Option (Capability × Array SeLe4n.CPtr))
    (endpointId : Option SeLe4n.ObjId) (target? : Option (TCB × Option CSpaceAddr))
    {B Z Z' : SystemState} {r : CapTransferSummary} (hK : KeepsBindings B Z)
    (h : receiveTransferCaps req endpointId target? Z = .ok (r, Z')) : KeepsBindings B Z' := by
  unfold receiveTransferCaps at h
  rcases req with _ | ⟨root, addrs⟩
  · cases h; exact hK
  · simp only [] at h
    split at h
    · cases h; exact hK
    · rcases target? with _ | ⟨rtcb, slot?⟩
      · cases h; exact hK
      · exact ipcUnwrapCapsLoop_rel (fun a b => ∀ B, KeepsBindings B b → KeepsBindings B a)
          (fun _ _ h => h) (fun _ _ _ h1 h2 B h => h1 B (h2 B h)) _ _ rtcb
          (fun s i b B h => h.recordUnwrappedBadge rtcb i b) _ _ _ _ _ _ _
          (fun _ _ _ _ _ _ hT B h => h.ipcTransferSingleCap _ _ _ hT) h B hK

/-- The states after `B` that hold every thread of `B`, up to its space-slot
link words: `KeepsBindings` read forward. -/
def CarriesThreads (B s : SystemState) : Prop :=
  ∀ (tid : SeLe4n.ThreadId) (tcb : TCB),
    B.objects[tid.toObjId]? = some (.tcb tcb) →
    ∃ tcb', s.objects[tid.toObjId]? = some (.tcb tcb') ∧ TCB.sameOffLinks tcb tcb'

theorem CarriesThreads.refl (B : SystemState) : CarriesThreads B B :=
  fun _ t h => ⟨t, h, rfl⟩

/-- A write of one present key that keeps a thread there a thread up to its
link words carries every thread. -/
theorem CarriesThreads.mapValueAt {B s : SystemState} (h : CarriesThreads B s) (k : SeLe4n.ObjId)
    (F : KernelObject → KernelObject)
    (hF : ∀ t, s.objects[k]? = some (.tcb t) → ∃ t', F (.tcb t) = .tcb t' ∧ TCB.sameOffLinks t t') :
    CarriesThreads B { s with objects := s.objects.mapValueAt k F } := by
  intro tid tcb hB
  obtain ⟨t1, h1, e1⟩ := h tid tcb hB
  simp only [ObjectStore.getElem?_mapValueAt]
  have hg : s.objects[tid.toObjId]? = some (.tcb t1) := by
    exact h1
  split
  · next hk =>
    have hk' : k = tid.toObjId := beq_iff_eq.mp hk
    subst hk'
    obtain ⟨t2, hF2, e2⟩ := hF t1 h1
    refine ⟨t2, by rw [hg]; simp only [Option.map_some, hF2], ?_⟩
    exact e2.trans e1
  · exact ⟨t1, hg, e1⟩

theorem CarriesThreads.setSlotLinkWords {B s : SystemState} (h : CarriesThreads B s)
    (o : SeLe4n.ObjId) (sl : SeLe4n.Slot) (f : LinkField) (c : UInt32) (w : UInt64) :
    CarriesThreads B (s.setSlotLinkWords o sl f c w) := by
  rw [setSlotLinkWords_eq_modifyObject _ _ _ _ _ _,
    SystemState.modifyObject_eq_mapValueAt _ _ _]
  refine h.mapValueAt o _ ?_
  intro t _
  exact ⟨_, rfl, rfl⟩

theorem CarriesThreads.linkAddChild {B s : SystemState} (h : CarriesThreads B s) (p c : SlotRef) :
    CarriesThreads B (s.linkAddChild p c) := by
  unfold SystemState.linkAddChild
  dsimp only
  split <;> (repeat apply CarriesThreads.setSlotLinkWords) <;> exact h

theorem CarriesThreads.cdtAddChild {B s : SystemState} (h : CarriesThreads B s) (p c : SlotRef)
    (op : DerivationOp) : CarriesThreads B (s.cdtAddChild p c op) :=
  CarriesThreads.linkAddChild (s := s.modifyCdt _) h p c

theorem CarriesThreads.storeObject_cnode {B s s' : SystemState} (h : CarriesThreads B s)
    (k : SeLe4n.ObjId) (cn0 cn : CNode) (hk : s.objects[k]? = some (.cnode cn0))
    (hS : storeObject k (.cnode cn) s = .ok ((), s')) : CarriesThreads B s' := by
  have hg : s.objects[k]? = some (.cnode cn0) := by
    exact hk
  unfold storeObject at hS
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hS
  rw [← hS]
  have := h.mapValueAt k (fun _ => .cnode cn) (fun _ ht => by rw [hk] at ht; cases ht)
  rw [ObjectStore.insert_eq_mapValueAt_of_findsKey _ (ObjectStore.findsKey_of_getElem? hg)]
  exact this

theorem CarriesThreads.storeCNodeWith {B s : SystemState} (h : CarriesThreads B s)
    (k : SeLe4n.ObjId) (f : CNode → CNode) : CarriesThreads B (s.storeCNodeWith k f) := by
  rcases SystemState.storeCNodeWith_cases s k f with ⟨cn, hk, hS⟩ | e
  · exact h.storeObject_cnode k cn (f cn) hk hS
  · rw [e]; exact h

theorem CarriesThreads.untypedSourceSetFull {B s : SystemState} (h : CarriesThreads B s)
    (src : CSpaceAddr) (cap : Capability) : CarriesThreads B (untypedSourceSetFull s src cap) :=
  untypedSourceSetFull_of (P := CarriesThreads B) h (fun _ => h.storeCNodeWith _ _)

theorem CarriesThreads.ipcTransferSingleCap {B s s' : SystemState} (h : CarriesThreads B s)
    (cap : Capability) (src : SlotRef) (dst : CSpaceAddr)
    (hT : ipcTransferSingleCap cap src dst s = .ok ((), s')) : CarriesThreads B s' := by
  obtain ⟨_, s2, -, -, -, hIns, rfl⟩ := ipcTransferSingleCap_ok_cases hT
  obtain ⟨cn, hC, -, -, hS⟩ := cspaceInsertSlot_ok_decompose _ _ _ _ hIns
  exact ((h.storeObject_cnode _ cn _ ((SystemState.getCNode?_eq_some_iff _ _ _).mp hC)
    hS).cdtAddChild _ _ _).untypedSourceSetFull _ _

theorem CarriesThreads.recordUnwrappedBadge {B s : SystemState} (h : CarriesThreads B s)
    (rtcb : TCB) (i : Nat) (b : SeLe4n.Badge) :
    CarriesThreads B (recordUnwrappedBadge s rtcb i b) := by
  have hO := recordUnwrappedBadge_objects s rtcb i b
  exact fun tid t ht => by rw [hO]; exact h tid t ht

/-- **The transfer carries every thread**. -/
theorem receiveTransferCaps_carriesThreads
    (req : Option (Capability × Array SeLe4n.CPtr))
    (endpointId : Option SeLe4n.ObjId) (target? : Option (TCB × Option CSpaceAddr))
    {B Z Z' : SystemState} {r : CapTransferSummary} (hK : CarriesThreads B Z)
    (h : receiveTransferCaps req endpointId target? Z = .ok (r, Z')) : CarriesThreads B Z' := by
  unfold receiveTransferCaps at h
  rcases req with _ | ⟨root, addrs⟩
  · cases h; exact hK
  · simp only [] at h
    split at h
    · cases h; exact hK
    · rcases target? with _ | ⟨rtcb, slot?⟩
      · cases h; exact hK
      · exact ipcUnwrapCapsLoop_rel (fun a b => ∀ B, CarriesThreads B b → CarriesThreads B a)
          (fun _ _ h => h) (fun _ _ _ h1 h2 B h => h1 B (h2 B h)) _ _ rtcb
          (fun s i b B h => h.recordUnwrappedBadge rtcb i b) _ _ _ _ _ _ _
          (fun _ _ _ _ _ _ hT B h => h.ipcTransferSingleCap _ _ _ hT) h B hK

/-- A run that keeps every thread's binding keeps a thread every record reads
as ready read so. -/
theorem KeepsBindings.keepsReady {B Y : SystemState} {r : SeLe4n.ThreadId}
    (hK : KeepsBindings B Y) (hB : ∀ t, B.getTcb? r = some t → t.ipcState = .ready) :
    ∀ t, Y.getTcb? r = some t → t.ipcState = .ready := fun t h => by
  obtain ⟨t0, h0, e0⟩ := hK r t ((SystemState.getTcb?_eq_some_iff _ _ _).mp h)
  have hI : t.ipcState = t0.ipcState := by
    have h' := congrArg TCB.ipcState (show t.withoutLinks = t0.withoutLinks from e0)
    exact h'
  rw [hI]
  exact hB t0 ((SystemState.getTcb?_eq_some_iff _ _ _).mpr h0)

/-- A run that carries every thread forward carries a thread's IPC state. -/
theorem ipcStateHolds.of_carriesThreads {B Y : SystemState} {r : SeLe4n.ThreadId}
    {P : ThreadIpcState → Prop} (hK : CarriesThreads B Y) (h : ipcStateHolds B r P) :
    ipcStateHolds Y r P := by
  obtain ⟨t0, h0, hp⟩ := h
  obtain ⟨t1, h1, e1⟩ := hK r t0 ((SystemState.getTcb?_eq_some_iff _ _ _).mp h0)
  refine ⟨t1, (SystemState.getTcb?_eq_some_iff _ _ _).mpr h1, ?_⟩
  have hI : t1.ipcState = t0.ipcState := by
    have h' := congrArg TCB.ipcState (show t1.withoutLinks = t0.withoutLinks from e1)
    exact h'
  rw [hI]; exact hp

/-- A thread made ready before a run that keeps every thread's binding is
still ready after it. -/
theorem ready_of_keepsBindings_receiverReady {W Y : SystemState} {r : SeLe4n.ThreadId}
    (hK : KeepsBindings (W.updateTcb r receiverReady) Y)
    {t : TCB} (h : Y.getTcb? r = some t) : t.ipcState = .ready := by
  obtain ⟨t0, h0, e0⟩ := hK r t ((SystemState.getTcb?_eq_some_iff _ _ _).mp h)
  have h0' := (SystemState.getTcb?_eq_some_iff _ _ _).mpr h0
  rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _,
    SystemState.mapTcbInPlace_getTcb?_self] at h0'
  have hI : t.ipcState = t0.ipcState := by
    have h' := congrArg TCB.ipcState (show t.withoutLinks = t0.withoutLinks from e0)
    exact h'
  cases hW : W.getTcb? r with
  | none => rw [hW] at h0'; cases h0'
  | some w =>
    rw [hW] at h0'
    simp only [Option.map_some, Option.some.injEq] at h0'
    rw [hI, ← h0']
    simp only [receiverReady, TCB.ipcState_setIpcState]

/-! ## The call, delivered -/

/-- **A donating call's last writes, with the transfer's report**: the
donation and the replenishment's migration on the state the transfer left,
then the frame carrying the report. -/
@[noinline] def finishCallCapsDonating (capInfo : Nat) (Y : SystemState)
    (caller r : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome : Concurrency.CoreId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) : SystemState :=
  deliverCapsFrame capInfo (migrateSchedContextReplenishment (donateSchedContextInPlace Y caller r scId) scId donorHome
      doneeHome) r layout rf len badgeWord badged

/-- **A call's last write, with the transfer's report**: the frame carrying the
report.  The report comes first, so it is read before the state is handed
over. -/
@[noinline] def finishCallCaps (capInfo : Nat) (Y : SystemState) (r : SeLe4n.ThreadId)
    (layout : SeLe4n.SyscallRegisterLayout)
    (rf : SeLe4n.RegisterFile) (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool) :
    SystemState :=
  deliverCapsFrame capInfo Y r layout
    rf len badgeWord badged

/-- **The call rendezvous that transfers capabilities, delivered**: the
receiver woken without the message and the caller blocked on the reply, the
transfer in place, then the frame with the transfer's
report.  The caller and the receiver enter as the words the transfer reads of
them (`capTransferK`), read before the rendezvous. -/
@[noinline] def performCallCapsDelivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId)
    (svf : SeLe4n.ObjId) (svr : AccessRightSet) (sb : SeLe4n.VAddr)
    (srn : SeLe4n.ObjId) (srg : UInt64) (srz : UInt8) (count : Nat)
    (rvf : SeLe4n.ObjId) (rvr : AccessRightSet) (rb : SeLe4n.VAddr)
    (rrn : SeLe4n.ObjId) (rrg : UInt64) (rrz : UInt8)
    (donate : Bool) (scId : SeLe4n.SchedContextId) (donorHome doneeHome : Concurrency.CoreId) :
    SystemState :=
  let X := storeCallRendezvousReady st endpointId caller r rid core
  capTransferK X endpointId svf svr sb srn srg srz count rvf rvr rb rrn rrg rrz
    fun free dcn dsl n a0 b0 a1 b1 a2 b2 =>
    if donate then
      finishCallCapsDonating
        (capStepsReport endpointId true a0 b0 a1 b1 a2 b2 dcn dsl X n free)
        (capStepsApply endpointId true rvf rvr rb a0 b0 a1 b1 a2 b2 dcn dsl 0 n free X)
        caller r scId donorHome doneeHome layout rf len badgeWord badged
    else
    finishCallCaps (capStepsReport endpointId true a0 b0 a1 b1 a2 b2 dcn dsl X n free)
      (capStepsApply endpointId true rvf rvr rb a0 b0 a1 b1 a2 b2 dcn dsl 0 n free X)
      r layout rf len badgeWord badged

/-- **The staged call rendezvous that transfers capabilities is the delivered
one**, for a message of at most four words read in the caller's registers: the
specification's transfer after the rendezvous, then the
woken receiver's stage with the transfer's report. -/
theorem callRendezvousCaps_eq_delivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId) (ctcb rt : TCB)
    (count : Nat) (scId : SeLe4n.SchedContextId) (donorHome doneeHome : Concurrency.CoreId)
    (hNe : caller ≠ r) (hRT : st.getTcb? r = some rt)
    (hSz : Architecture.regMessageLength layout len ≤ 4) :
    (match receiveTransferCaps (frameCapRequestOf st ctcb count) (some endpointId)
        (capTargetOf st rt)
        (storeCallRendezvous st endpointId caller r rid
          { registers := Architecture.regMessageBody layout rf len,
            badge := SeLe4n.Badge.opt badgeWord badged } core) with
      | .ok (s, st'') =>
        Architecture.stageWokenDelivery
          st'' (some r) s.capInfo
      | .error _ => st) =
      performCallCapsDelivered st endpointId caller r rid layout rf len
        badgeWord badged core ctcb.bufferFrame ctcb.bufferRights ctcb.ipcBuffer
          ctcb.rootNode ctcb.rootGuard ctcb.rootGuardSize count rt.bufferFrame rt.bufferRights
        rt.ipcBuffer rt.rootNode rt.rootGuard rt.rootGuardSize false scId donorHome doneeHome := by
  have hA := ipcBufferReadsAgree_callWoken st endpointId caller r
    rid core
  unfold performCallCapsDelivered
  have hK := capTransferK_eq
    (storeCallRendezvousReady st endpointId caller r rid core)
    endpointId ctcb count rt (fun i Y => if false then
      finishCallCapsDonating i Y caller r scId donorHome doneeHome layout rf len badgeWord
        badged
    else finishCallCaps i Y r layout rf len badgeWord badged)
  dsimp -failIfUnchanged only at hK
  rw [hK, hA.frameCapRequestOf, hA.capTargetOf,
    storeCallRendezvous_eq_hold _ _ _ _ _ _ _ hNe]
  have hX := storeCallRendezvousReady_ready_of_tcb st endpointId caller r rt rid core hRT hNe
  generalize storeCallRendezvousReady st endpointId caller r rid core = X at hX
  rw [receiveTransferCaps_mapTcbInPlace (LinkBlindWrite.withMessageSlots _ _ _) r _ _ _ X]
  obtain ⟨s, Y1, hT⟩ := receiveTransferCaps_ok (frameCapRequestOf st ctcb count)
    (some endpointId) (capTargetOf st rt) X
  rw [hT]
  simp only [mapStepState]
  rw [Architecture.stageWokenDelivery_some,
    stageDeliveredMessage_holdMessage_caps _ _ _ _
      (by rw [Architecture.regMessageBody_size]; exact hSz),
    returnFrameOfMessage_regMessageBody_caps]
  rw [writeDeliveredFrameIfReady_of_ready _ _ (fun _ => _) (ipcStateHolds.of_carriesThreads
    (receiveTransferCaps_carriesThreads _ _ _ (CarriesThreads.refl X) hT) hX).forall]
  rfl

/-! ## The call that links no reply, with a transfer -/

/-- **The call that links no reply and transfers capabilities, delivered**:
the receiver woken without the message and the caller descheduled and
`Inactive` at its restart PC, the transfer in place, then the frame with the
transfer's report.  The caller and the receiver enter as the words the transfer
reads of them (`capTransferK`), read before the rendezvous, and the message as
its four words (`deliverCapsFrameWords`): the caller's own register file is the
one the rewind writes, so no reference to it may be held across that write. -/
@[noinline] def performCallNoReplyCapsDelivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId)
    (layout : SeLe4n.SyscallRegisterLayout) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId)
    (svf : SeLe4n.ObjId) (svr : AccessRightSet) (sb : SeLe4n.VAddr)
    (srn : SeLe4n.ObjId) (srg : UInt64) (srz : UInt8) (count : Nat)
    (rvf : SeLe4n.ObjId) (rvr : AccessRightSet) (rb : SeLe4n.VAddr)
    (rrn : SeLe4n.ObjId) (rrg : UInt64) (rrz : UInt8)
    (w0 w1 w2 w3 : UInt64) : SystemState :=
  let X := storeCallNoReplyReady st endpointId caller r true core
  capTransferK X endpointId svf svr sb srn srg srz count rvf rvr rb rrn rrg rrz
    fun free dcn dsl n a0 b0 a1 b1 a2 b2 =>
    deliverCapsFrameWords (capStepsReport endpointId true a0 b0 a1 b1 a2 b2 dcn dsl X n free)
      (capStepsApply endpointId true rvf rvr rb a0 b0 a1 b1 a2 b2 dcn dsl 0 n free X)
      r layout len badgeWord badged w0 w1 w2 w3

/-- **The staged no-reply call that transfers capabilities is the delivered
one**, for a message of at most four words read in the caller's registers. -/
theorem callNoReplyCaps_eq_delivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId) (ctcb rt : TCB)
    (count : Nat)
    (hSz : Architecture.regMessageLength layout len ≤ 4)
    (hReady : ∃ t, (storeCallNoReplyReady st endpointId caller r true
      core).getTcb? r = some t ∧ t.ipcState = .ready) :
    (match receiveTransferCaps (frameCapRequestOf st ctcb count) (some endpointId)
        (capTargetOf st rt)
        (descheduleInactive (wakeThread (storeSendRendezvous st endpointId r
          { registers := Architecture.regMessageBody layout rf len,
            badge := SeLe4n.Badge.opt badgeWord badged }) r core).1 caller true core) with
      | .ok (s, st'') => Architecture.stageWokenDelivery st'' (some r) s.capInfo
      | .error _ => st) =
      performCallNoReplyCapsDelivered st endpointId caller r layout len
        badgeWord badged core ctcb.bufferFrame ctcb.bufferRights ctcb.ipcBuffer
          ctcb.rootNode ctcb.rootGuard ctcb.rootGuardSize count
        rt.bufferFrame rt.bufferRights rt.ipcBuffer rt.rootNode rt.rootGuard rt.rootGuardSize
        (Architecture.regMessageWord layout rf len 0) (Architecture.regMessageWord layout rf len 1)
        (Architecture.regMessageWord layout rf len 2) (Architecture.regMessageWord layout rf len 3) := by
  have hA := ipcBufferReadsAgree_storeCallNoReplyReady st endpointId caller r true
    core
  unfold performCallNoReplyCapsDelivered
  have hK := capTransferK_eq
    (storeCallNoReplyReady st endpointId caller r true core)
    endpointId ctcb count rt (fun i Y => deliverCapsFrameWords i Y r layout len badgeWord badged
      (Architecture.regMessageWord layout rf len 0) (Architecture.regMessageWord layout rf len 1)
      (Architecture.regMessageWord layout rf len 2) (Architecture.regMessageWord layout rf len 3))
  dsimp -failIfUnchanged only at hK
  rw [hK, hA.frameCapRequestOf, hA.capTargetOf, storeCallNoReply_eq_hold _ _ _ _ _ _ _]
  generalize storeCallNoReplyReady st endpointId caller r true core = X
    at hReady
  rw [receiveTransferCaps_mapTcbInPlace (LinkBlindWrite.withMessageSlots _ _ _) r _ _ _ X]
  obtain ⟨s, Y1, hT⟩ := receiveTransferCaps_ok (frameCapRequestOf st ctcb count)
    (some endpointId) (capTargetOf st rt) X
  obtain ⟨t0, hT0, hR0⟩ := hReady
  obtain ⟨t1, hT1, hS1⟩ := (receiveTransferCaps_carriesThreads _ _ _
    (CarriesThreads.refl X) hT) r t0 ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT0)
  have hR1 : t1.ipcState = .ready := by
    have := congrArg TCB.ipcState hS1
    exact this.trans hR0
  rw [hT]
  simp only [mapStepState]
  rw [deliverCapsFrameWords_eq _ Y1 r layout rf len badgeWord badged t1
      ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hT1) hR1,
    Architecture.stageWokenDelivery_some,
    stageDeliveredMessage_holdMessage_caps _ _ _ _
      (by rw [Architecture.regMessageBody_size]; exact hSz),
    returnFrameOfMessage_regMessageBody_caps]
  rw [writeDeliveredFrameIfReady_of_ready _ _ (fun _ => _) (fun t h => by
    rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr hT1] at h
    cases h; exact hR1)]
  rfl

/-! ## The take of a blocked send, delivered -/

/-- **A take's last write, with the transfer's report**: the receiver's frame
carrying the report, on the state the transfer left.  The message words enter
as words, read from the sender's registers before the take, so no register
file is held across the transfer. -/
@[noinline] def finishTakeCaps (capInfo : Nat) (Y : SystemState) (_s receiver : SeLe4n.ThreadId)
    (layout : SeLe4n.SyscallRegisterLayout) (len : Nat) (w0 w2 w3 w4 w5 : UInt64) :
    SystemState :=
  Y.mapTcbInPlace receiver
    (withFrameWords w0 (regMessageInfoWordCaps layout len capInfo) w2 w3 w4 w5)

/-- **The take of a blocked send that transfers capabilities, delivered**: the
sender popped, made ready and woken, the receiver made ready, the transfer in
place, then the receiver's frame with the
transfer's report, its words `w0`, `w2`..`w5` read from the sender's saved
registers before the take.  The sender and the receiver enter as the words the
transfer reads of them (`capTransferK`), read before the take. -/
@[noinline] def performTakeCapsDelivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (s : SeLe4n.ThreadId) (receiver : SeLe4n.ThreadId) (core : Concurrency.CoreId)
    (layout : SeLe4n.SyscallRegisterLayout) (len : Nat) (w0 w2 w3 w4 w5 : UInt64)
    (svf : SeLe4n.ObjId) (svr : AccessRightSet) (sb : SeLe4n.VAddr)
    (srn : SeLe4n.ObjId) (srg : UInt64) (srz : UInt8) (count : Nat)
    (rvf : SeLe4n.ObjId) (rvr : AccessRightSet) (rb : SeLe4n.VAddr)
    (rrn : SeLe4n.ObjId) (rrg : UInt64) (rrz : UInt8) : SystemState :=
  let X := (wakeThread ((storePopHead st endpointId s).updateTcb
    s receiverReady) s core).1.updateTcb receiver receiverReady
  capTransferK X endpointId svf svr sb srn srg srz count rvf rvr rb rrn rrg rrz
    fun free dcn dsl n a0 b0 a1 b1 a2 b2 =>
    finishTakeCaps (capStepsReport endpointId true a0 b0 a1 b1 a2 b2 dcn dsl X n free)
      (capStepsApply endpointId true rvf rvr rb a0 b0 a1 b1 a2 b2 dcn dsl 0 n free X)
      s receiver layout len w0 w2 w3 w4 w5

/-- **The staged send rendezvous that transfers capabilities is the delivered
one**, for a message of at most four words read in the sender's registers: the
specification's transfer after the rendezvous, then the woken receiver's stage
with the transfer's report. -/
theorem sendRendezvousCaps_eq_delivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (r : SeLe4n.ThreadId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId) (stcb rt : TCB) (count : Nat)
    (hSz : Architecture.regMessageLength layout len ≤ 4) :
    (match receiveTransferCaps (frameCapRequestOf st stcb count) (some endpointId)
        (capTargetOf st rt)
        (wakeThread (storeSendRendezvous st endpointId r
          { registers := Architecture.regMessageBody layout rf len,
            badge := SeLe4n.Badge.opt badgeWord badged }) r core).1 with
      | .ok (s, st'') =>
        Architecture.stageWokenDelivery (clearWokenReceiverStashPure (some r) st'') (some r)
          s.capInfo
      | .error _ => st) =
      performSendCapsDelivered st endpointId r layout rf len badgeWord badged
        core stcb.bufferFrame stcb.bufferRights stcb.ipcBuffer
          stcb.rootNode stcb.rootGuard stcb.rootGuardSize count
          rt.bufferFrame rt.bufferRights rt.ipcBuffer
        rt.rootNode rt.rootGuard rt.rootGuardSize := by
  have hA := ipcBufferReadsAgree_sendWoken st endpointId r core
  unfold performSendCapsDelivered
  have hK := capTransferK_eq
    (wakeThread (storeSendRendezvousReady st endpointId r) r core).1
    endpointId stcb count rt
    (fun i Y => deliverCapsFrame i Y r layout rf len badgeWord badged)
  dsimp -failIfUnchanged only at hK
  rw [hK, hA.frameCapRequestOf, hA.capTargetOf]
  unfold storeSendRendezvousReady
  rw [storeSendRendezvous_eq_with, receiveCompleteTcb_eq_slots, receiveReadyTcb_eq_slots,
    storeSendRendezvousWith_comp _ _ _ _ _, storeSendRendezvousWith_comp _ _ _ _ _]
  simp only [receiveCompleteSlots, clearMessageSlots]
  rw [wakeThread_msg _ _ _ _ _ _ _, wakeThread_msg _ _ _ _ _ _ _]
  dsimp only
  generalize hY0e : (wakeThread (storeSendRendezvousWith st endpointId r ipcReadyTcb) r core).1 = Y0
  rw [receiveTransferCaps_mapTcbInPlace (LinkBlindWrite.withMessageSlots _ _ _) r _ _ _ Y0,
    receiveTransferCaps_mapTcbInPlace (LinkBlindWrite.withMessageSlots _ _ _) r _ _ _ Y0]
  obtain ⟨s, Y1, hT⟩ := receiveTransferCaps_ok (frameCapRequestOf st stcb count) (some endpointId)
    (capTargetOf st rt) Y0
  rw [hT]
  simp only [mapStepState]
  have hD : ∀ M : IpcMessage,
      TCB.withMessageSlots id (fun _ => some M) (fun _ : UInt32 => 0) =
        holdMessage M ∘ TCB.withMessageSlots id (fun _ => none) (fun _ => 0) := fun _ => rfl
  rw [clearWokenReceiverStashPure_mapTcbInPlace _ _ _ (fun _ => rfl),
    hD, ← SystemState.mapTcbInPlace_mapTcbInPlace,
    Architecture.stageWokenDelivery_some,
    stageDeliveredMessage_holdMessage_caps _ _ _ _
      (by rw [Architecture.regMessageBody_size]; exact hSz),
    returnFrameOfMessage_regMessageBody_caps]
  have hY0 : ∀ t, Y0.getTcb? r = some t → t.ipcState = .ready := by
    rw [← hY0e]
    exact wakeThread_keepsReady _ r core (fun t h => by
      unfold storeSendRendezvousWith at h
      rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _,
        SystemState.mapTcbInPlace_getTcb?_self] at h
      obtain ⟨t0, -, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [ipcReadyTcb, TCB.ipcState_setIpcState])
  exact writeDeliveredFrameIfReady_of_ready _ _ _
    (mapTcbInPlace_keepsReady _ r (TCB.withMessageSlots id (fun _ => none) (fun _ => 0))
      (fun _ => rfl)
      ((receiveTransferCaps_keepsBindings _ _ _ (KeepsBindings.refl _) hT).keepsReady hY0))

/-- The take's state before its transfer reads every buffer and CNode where the
receive found it. -/
theorem ipcBufferReadsAgree_takeReady (st : SystemState) (endpointId : SeLe4n.ObjId)
    (s : SeLe4n.ThreadId) (receiver : SeLe4n.ThreadId)
    (core : Concurrency.CoreId) :
    ipcBufferReadsAgree ((wakeThread ((storePopHead st endpointId s).updateTcb
      s receiverReady) s core).1.updateTcb receiver receiverReady) st := by
  have hR : ∀ t : TCB, (receiverReady t).ipcBufferCap = t.ipcBufferCap ∧
      (receiverReady t).ipcBuffer = t.ipcBuffer := fun _ => ⟨rfl, rfl⟩
  exact (ipcBufferReadsAgree_updateTcb _ receiver receiverReady hR).trans
    ((ipcBufferReadsAgree_wakeThread _ s core).trans
      ((ipcBufferReadsAgree_updateTcb _ s receiverReady hR).trans
        (ipcBufferReadsAgree_storePopHead st endpointId s)))

/-! ## The take of a blocked call, delivered -/

end SeLe4n.Kernel
