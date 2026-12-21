/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.ReceiveHandoffWords
import SeLe4n.Kernel.IPC.CrossCore.EndpointCallDonatingInPlace
import SeLe4n.Kernel.IPC.Operations.DonationRefusalCarrying

/-!
# The hand-off of a take that dequeued a linked caller

Where a receive dequeued a caller blocked by a call, the specification's
hand-off (`receiveRendezvousHandoffG`) lends the caller's context to the
receiver, if the call lends one, and walks the receiver's priority chain; on a
reply-receive's leg it first takes the returned context's holder off its core
and walks the chain from the reply's recorded server after the lend.  A
hand-off that succeeds is the written middle of the take (`receiveCallMidW`)
followed by the receiver's walk, asking no guard: each check the
specification makes on the way passed.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.Concurrency

section AnswerSlots

variable (r : SeLe4n.ThreadId) (ρ : SeLe4n.RegisterFile → SeLe4n.RegisterFile)
  (μ : Option IpcMessage → Option IpcMessage) (π : UInt64 → UInt64) (κ : Nat → Nat)

theorem placedCoreOf?_answerSlots (st : SystemState) (t : SeLe4n.ThreadId) :
    placedCoreOf? (st.mapTcbInPlace r (TCB.withAnswerSlots ρ μ π κ)) t = placedCoreOf? st t := by
  unfold placedCoreOf?
  simp only [queuedOn_answer]
  rfl

/-- **The deschedule commutes with the delivery.** -/
theorem descheduleAtPlacement_answer (st : SystemState) (t : SeLe4n.ThreadId) :
    descheduleAtPlacement (st.mapTcbInPlace r (TCB.withAnswerSlots ρ μ π κ)) t =
      (descheduleAtPlacement st t).mapTcbInPlace r (TCB.withAnswerSlots ρ μ π κ) := by
  unfold descheduleAtPlacement descheduleAt
  rw [placedCoreOf?_answerSlots]
  cases placedCoreOf? st t with
  | none => rfl
  | some k => exact removeRunnableOnCore_answer r ρ μ π κ st t k

end AnswerSlots

/-- **A store at a key holding an object of the same kind passes the store
check**: the kind is kept and no VSpace root is written. -/
theorem storeLeavesIndexAndTypes_of_getElem? {st : SystemState} {id : SeLe4n.ObjId}
    {o : KernelObject} (ho : st.objects[id]? = some o) (hv : o.objectType ≠ .vspaceRoot) :
    storeLeavesIndexAndTypes st id o.objectType = true := by
  unfold storeLeavesIndexAndTypes storeKeepsKind
  rw [ho]
  simp [hv]

/-- **A donation that succeeds is the in-place donation**: every check the
specification makes on the way passed, and each slot the in-place writes ask
for holds an object of the kind written (`storeLeavesIndexAndTypes_of_getElem?`),
so the success is `donateSchedContextInPlace`'s state, asking no guard. -/
theorem donateSchedContext_ok_eq {st S : SystemState} {client server : SeLe4n.ThreadId}
    {scId : SeLe4n.SchedContextId}
    (h : donateSchedContext st client server scId = .ok S) :
    S = donateSchedContextInPlace st client server scId := by
  have h0 := h
  unfold donateSchedContext at h
  split at h
  · rename_i sc hSc
    split at h
    · cases h
    · rename_i hBN
      have hB : sc.boundThread = some client := by simpa using hBN
      split at h
      · cases h
      · rename_i donor hC
        split at h
        · cases h
        · rename_i rid pr hPF
          split at h
          · cases h
          · rename_i hRef
            obtain ⟨hNe, hOldR, hSv⟩ := donationPushRefusal?_none_facts hRef
            obtain ⟨hRO, hR, hPrev, hNext, hCaller⟩ : donor.replyObject = some rid ∧
                st.getReply? rid = some pr ∧ pr.prev = none ∧ pr.next = none ∧
                pr.caller ≠ none := by
              unfold donationPushFrame? at hPF
              split at hPF
              · cases hPF
              · rename_i r0 hr0
                split at hPF
                · cases hPF
                · rename_i pr0 hPr
                  split at hPF
                  · cases hPF
                  · rename_i hL
                    split at hPF
                    · cases hPF
                    · rename_i hCl
                      cases hPF
                      simp only [Bool.or_eq_true, Option.isSome_iff_ne_none, not_or,
                        ne_eq, Decidable.not_not] at hL
                      simp only [Option.isNone_iff_eq_none] at hCl
                      exact ⟨hr0, hPr, hL.1, hL.2, hCl⟩
            obtain ⟨srv, hS⟩ := Option.isSome_iff_exists.mp hSv
            have hSRes : server.isReserved = false := by
              unfold lookupTcb at hS; cases h : server.isReserved <;> simp_all
            have hST : st.getTcb? server = some srv := by
              unfold lookupTcb at hS; rw [hSRes] at hS; exact hS
            have hCRes : client.isReserved = false := by
              unfold lookupTcb at hC; cases h : client.isReserved <;> simp_all
            have hCT : st.getTcb? client = some donor := by
              unfold lookupTcb at hC; rw [hCRes] at hC; exact hC
            have hScO := (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hSc
            have hRO' := (SystemState.getReply?_eq_some_iff _ _ _).mp hR
            have hCO := (SystemState.getTcb?_eq_some_iff _ _ _).mp hCT
            have hSO := (SystemState.getTcb?_eq_some_iff _ _ _).mp hST
            have e := donateSchedContext_eq_inPlace st client server scId sc donor srv rid pr
              hSc hB hC hRO hR hPrev hNext hCaller hNe
              (fun old hO => by
                obtain ⟨oR, hOR⟩ := Option.isSome_iff_exists.mp (hOldR old hO)
                have hOO := (SystemState.getReply?_eq_some_iff _ _ _).mp hOR
                exact ⟨⟨oR, hOR⟩, storeLeavesIndexAndTypes_of_getElem? hOO (by simp [KernelObject.objectType]),
                  ObjectStore.findsKey_of_getElem? hOO⟩)
              hST hSRes (storeLeavesIndexAndTypes_of_getElem? hScO (by simp [KernelObject.objectType]))
              (ObjectStore.findsKey_of_getElem? hScO)
              (storeLeavesIndexAndTypes_of_getElem? hRO' (by simp [KernelObject.objectType]))
              (ObjectStore.findsKey_of_getElem? hRO')
              (storeLeavesIndexAndTypes_of_getElem? hCO (by simp [KernelObject.objectType]))
              (ObjectStore.findsKey_of_getElem? hCO)
              (storeLeavesIndexAndTypes_of_getElem? hSO (by simp [KernelObject.objectType]))
            rw [e] at h0
            exact (Except.ok.inj h0).symm
  · cases h

/-- **The rendezvous donation that succeeds, where it lends, is the in-place
lend**: the donation of the resolved context followed by the replenishment
migration between the two threads' home cores. -/
theorem applyRendezvousCallDonation_ok_lend {X Y : SystemState}
    {receiver donor : SeLe4n.ThreadId} {scS : SeLe4n.SchedContextId}
    (hDon : callDonationSchedContext? X donor receiver = some scS)
    (h : applyRendezvousCallDonation X receiver donor = .ok Y) :
    Y = migrateSchedContextReplenishment (donateSchedContextInPlace X donor receiver scS) scS
      (determineTargetCore X donor) (determineTargetCore X receiver) := by
  obtain ⟨donorV, receiverV, hDv, hRv, hCore⟩ :=
    applyRendezvousCallDonation_ok_decompose X Y receiver donor h
  obtain ⟨st', hA, harm⟩ := applyCallDonationOnCore_ok_decompose X Y donorV receiverV _ _ hCore
  subst hDv hRv
  rcases harm with ⟨hNone, _⟩ | ⟨scId', hSome, hEq⟩
  · exact absurd (hDon.symm.trans hNone) (by simp)
  · obtain rfl : scId' = scS := Option.some.inj (hSome.symm.trans hDon)
    rw [applyCallDonation_eq_donate_of_donation X donorV receiverV scId' hSome] at hA
    rw [hEq, donateSchedContext_ok_eq hA]

/-- **A rendezvous donation that lends nothing and succeeds commits nothing.** -/
theorem applyRendezvousCallDonation_ok_self {X Y : SystemState}
    {receiver donor : SeLe4n.ThreadId}
    (hNone : callDonationSchedContext? X donor receiver = none)
    (h : applyRendezvousCallDonation X receiver donor = .ok Y) : Y = X := by
  obtain ⟨donorV, receiverV, hDv, hRv, hCore⟩ :=
    applyRendezvousCallDonation_ok_decompose X Y receiver donor h
  subst hDv hRv
  rw [applyCallDonationOnCore_ok_self_of_no_donation hNone] at hCore
  exact (Except.ok.inj hCore).symm

/-- Two states agreeing off the run-queue links agree on the call donation. -/
theorem callDonationSchedContext?_of_objectsAgreeOffRunLinks {s1 s2 : SystemState}
    (h : s2.objectsAgreeOffRunLinks s1) (c r : SeLe4n.ThreadId) :
    callDonationSchedContext? s2 c r = callDonationSchedContext? s1 c r := by
  rw [callDonationSchedContext?_eq_bindings, callDonationSchedContext?_eq_bindings,
    TCB.map_proj_eq_of_map_withoutRunLinks_eq TCB.schedContextBinding
      (lookupTcb_map_of_objectsAgreeOffRunLinks h c),
    TCB.map_proj_eq_of_map_withoutRunLinks_eq TCB.schedContextBinding
      (lookupTcb_map_of_objectsAgreeOffRunLinks h r)]

/-- The holder's deschedule ahead of a leg's lend agrees with its state off the
run-queue links. -/
theorem receiveLegDeschedule_agree (b : Bool) (holder : SeLe4n.ThreadId) (T : SystemState) :
    (if b then descheduleAtPlacement T holder else T).objectsAgreeOffRunLinks T := by
  split
  · exact descheduleAtPlacement_objectsAgreeOffRunLinks _ _
  · exact .refl _

/-- **The middle of a take commutes with a write of a thread's message slots**
other than the caller's. -/
theorem receiveCallMidW_msg (r : SeLe4n.ThreadId) (ρ : SeLe4n.RegisterFile → SeLe4n.RegisterFile)
    (μ : Option IpcMessage → Option IpcMessage) (π : UInt64 → UInt64) (rr dn : Bool)
    (holder rs : SeLe4n.ThreadId) (X : SystemState) (s receiver : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (donorHome doneeHome core : CoreId) (donating : Bool)
    (hC : r ≠ s) :
    receiveCallMidW rr dn holder rs (X.mapTcbInPlace r (TCB.withMessageSlots ρ μ π)) s receiver
        scId donorHome doneeHome core donating =
      (receiveCallMidW rr dn holder rs X s receiver scId donorHome doneeHome core
        donating).mapTcbInPlace r (TCB.withMessageSlots ρ μ π) := by
  unfold receiveCallMidW
  dsimp only
  have hD : descheduleAtPlacement (X.mapTcbInPlace r (TCB.withMessageSlots ρ μ π)) holder =
      (descheduleAtPlacement X holder).mapTcbInPlace r (TCB.withMessageSlots ρ μ π) :=
    descheduleAtPlacement_answer r ρ μ π id X holder
  have h1 : (if (rr && dn && !decide (holder = receiver)) = true then
        descheduleAtPlacement (X.mapTcbInPlace r (TCB.withMessageSlots ρ μ π)) holder
      else X.mapTcbInPlace r (TCB.withMessageSlots ρ μ π)) =
      (if (rr && dn && !decide (holder = receiver)) = true then descheduleAtPlacement X holder
        else X).mapTcbInPlace r (TCB.withMessageSlots ρ μ π) := by
    split
    · exact hD
    · rfl
  rw [h1]
  generalize (if (rr && dn && !decide (holder = receiver)) = true then
    descheduleAtPlacement X holder else X) = X1
  have h2 : (if donating = true then
        migrateSchedContextReplenishment (donateSchedContextInPlace
          (X1.mapTcbInPlace r (TCB.withMessageSlots ρ μ π)) s receiver scId) scId donorHome doneeHome
      else X1.mapTcbInPlace r (TCB.withMessageSlots ρ μ π)) =
      (if donating = true then
        migrateSchedContextReplenishment (donateSchedContextInPlace X1 s receiver scId) scId
          donorHome doneeHome
      else X1).mapTcbInPlace r (TCB.withMessageSlots ρ μ π) := by
    split
    · rw [donateSchedContextInPlace_msg r ρ μ π X1 s receiver scId hC,
        migrateSchedContextReplenishment_mapTcbInPlace]
    · rfl
  rw [h2]
  split
  · exact propagatePipChainCrossCore_msg r ρ μ π _ rs core
  · rfl

/-- **The hand-off of a dequeued caller that lends, succeeding, is the written
middle and the receiver's walk**: the lend of the caller's context between the
two threads' home cores, read off the state the take left. -/
theorem receiveRendezvousHandoffG_call_lend {rr dn : Bool} {holder rs : SeLe4n.ThreadId}
    {T S2 : SystemState} {receiver d : SeLe4n.ThreadId} {core : CoreId}
    {sc : SeLe4n.SchedContextId}
    (hCall : rendezvousDequeuedCall T d = true)
    (hDon : callDonationSchedContext? T d receiver = some sc)
    (h2 : receiveRendezvousHandoffG rr dn holder rs T receiver d core = .ok S2) :
    S2 = (PriorityInheritance.propagatePipChainCrossCore
      (receiveCallMidW rr dn holder rs T d receiver sc (determineTargetCore T d)
        (determineTargetCore T receiver) core true) receiver core).1 := by
  cases rr
  · rw [receiveRendezvousHandoffG_false] at h2
    unfold applyReceiveRendezvousHandoff at h2
    rw [applyReceiveRendezvousDonation_of_call _ _ _ hCall] at h2
    split at h2
    · cases h2
    · rename_i Y hY
      simp only [hCall, ↓reduceIte, Except.ok.injEq] at h2
      subst h2
      rw [applyRendezvousCallDonation_ok_lend hDon hY]
      rfl
  · unfold receiveRendezvousHandoffG at h2
    rw [if_pos rfl, if_pos hCall] at h2
    have hA := receiveLegDeschedule_agree (dn && !decide (holder = receiver)) holder T
    generalize hX : (if (dn && !decide (holder = receiver)) = true then
      descheduleAtPlacement T holder else T) = X1 at h2 hA
    split at h2
    · cases h2
    · rename_i Y hY
      cases h2
      rw [applyRendezvousCallDonation_ok_lend
          ((callDonationSchedContext?_of_objectsAgreeOffRunLinks hA d receiver).trans hDon) hY,
        determineTargetCore_of_objectsAgreeOffRunLinks hA,
        determineTargetCore_of_objectsAgreeOffRunLinks hA]
      subst hX
      by_cases hR : (rs == receiver) = true
      · have e := eq_of_beq hR
        subst e
        unfold receiveCallMidW
        dsimp only
        rw [beq_self_eq_true rs]
        rfl
      · unfold receiveCallMidW
        dsimp only
        rw [Bool.eq_false_iff.mpr hR]
        rfl

/-- **The hand-off of a dequeued caller that lends nothing, succeeding, is the
written middle and the receiver's walk**: the middle lends nothing, whatever
context and home cores it is handed. -/
theorem receiveRendezvousHandoffG_call_nothing {rr dn : Bool} {holder rs : SeLe4n.ThreadId}
    {T S2 : SystemState} {receiver d : SeLe4n.ThreadId} {core : CoreId}
    (hCall : rendezvousDequeuedCall T d = true)
    (hNone : callDonationSchedContext? T d receiver = none)
    (h2 : receiveRendezvousHandoffG rr dn holder rs T receiver d core = .ok S2)
    (sc : SeLe4n.SchedContextId) (donorHome doneeHome : CoreId) :
    S2 = (PriorityInheritance.propagatePipChainCrossCore
      (receiveCallMidW rr dn holder rs T d receiver sc donorHome doneeHome core false)
      receiver core).1 := by
  cases rr
  · rw [receiveRendezvousHandoffG_false] at h2
    unfold applyReceiveRendezvousHandoff at h2
    rw [applyReceiveRendezvousDonation_of_call _ _ _ hCall] at h2
    split at h2
    · cases h2
    · rename_i Y hY
      simp only [hCall, ↓reduceIte, Except.ok.injEq] at h2
      subst h2
      rw [applyRendezvousCallDonation_ok_self hNone hY]
      rfl
  · unfold receiveRendezvousHandoffG at h2
    rw [if_pos rfl, if_pos hCall] at h2
    have hA := receiveLegDeschedule_agree (dn && !decide (holder = receiver)) holder T
    generalize hX : (if (dn && !decide (holder = receiver)) = true then
      descheduleAtPlacement T holder else T) = X1 at h2 hA
    split at h2
    · cases h2
    · rename_i Y hY
      cases h2
      rw [applyRendezvousCallDonation_ok_self
          ((callDonationSchedContext?_of_objectsAgreeOffRunLinks hA d receiver).trans hNone) hY]
      subst hX
      by_cases hR : (rs == receiver) = true
      · have e := eq_of_beq hR
        subst e
        unfold receiveCallMidW
        dsimp only
        rw [beq_self_eq_true rs]
        rfl
      · unfold receiveCallMidW
        dsimp only
        rw [Bool.eq_false_iff.mpr hR]
        rfl

/-- **A rendezvous donation that lends nothing commits nothing**, on two valid
threads. -/
theorem applyRendezvousCallDonation_ok_of_none {X : SystemState}
    {receiver donor : SeLe4n.ThreadId} {dv rv : SeLe4n.ValidThreadId}
    (hdv : donor.toValid? = some dv) (hrv : receiver.toValid? = some rv)
    (hNone : callDonationSchedContext? X donor receiver = none) :
    applyRendezvousCallDonation X receiver donor = .ok X := by
  unfold applyRendezvousCallDonation
  rw [hdv, hrv]
  apply applyCallDonationOnCore_ok_self_of_no_donation
  rw [SeLe4n.ThreadId.toValid?_some_val_eq donor dv hdv,
    SeLe4n.ThreadId.toValid?_some_val_eq receiver rv hrv]
  exact hNone

/-- **The hand-off of a dequeued caller that lends nothing succeeds**, at the
written middle and the receiver's walk. -/
theorem receiveRendezvousHandoffG_call_nothing_ok {rr dn : Bool} {holder rs : SeLe4n.ThreadId}
    {T : SystemState} {receiver d : SeLe4n.ThreadId} {core : CoreId}
    {dv rv : SeLe4n.ValidThreadId}
    (hdv : d.toValid? = some dv) (hrv : receiver.toValid? = some rv)
    (hCall : rendezvousDequeuedCall T d = true)
    (hNone : callDonationSchedContext? T d receiver = none)
    (sc : SeLe4n.SchedContextId) (donorHome doneeHome : CoreId) :
    receiveRendezvousHandoffG rr dn holder rs T receiver d core =
      .ok (PriorityInheritance.propagatePipChainCrossCore
        (receiveCallMidW rr dn holder rs T d receiver sc donorHome doneeHome core false)
        receiver core).1 := by
  have hOk : ∃ Z, receiveRendezvousHandoffG rr dn holder rs T receiver d core = .ok Z := by
    cases rr
    · rw [receiveRendezvousHandoffG_false]
      unfold applyReceiveRendezvousHandoff
      rw [applyReceiveRendezvousDonation_of_call _ _ _ hCall,
        applyRendezvousCallDonation_ok_of_none hdv hrv hNone]
      exact ⟨_, rfl⟩
    · unfold receiveRendezvousHandoffG
      rw [if_pos rfl, if_pos hCall, applyRendezvousCallDonation_ok_of_none hdv hrv
        ((callDonationSchedContext?_of_objectsAgreeOffRunLinks
          (receiveLegDeschedule_agree _ holder T) d receiver).trans hNone)]
      exact ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ := hOk
  rw [hZ, receiveRendezvousHandoffG_call_nothing hCall hNone hZ sc donorHome doneeHome]

end SeLe4n.Kernel
