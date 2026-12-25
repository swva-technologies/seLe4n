/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.DeliveredInPlace
import SeLe4n.Kernel.IPC.Operations.DonationInPlace

/-!
# A donating call, each object written in its slot

seL4-MCS's `sendIPC` on a call to a passive server: the rendezvous, then
`schedContext_donate` and `reply_push` (`donateSchedContext`).  When every check of the
rendezvous and of the donation passes on the pre-state, each write lands in its slot
(`donateSchedContextInPlace`), the replenishment migration between the donor's and the
server's home cores moves the context's release link in its slot
(`migrateSchedContextReplenishment`, compiled as `migrateReplenishmentWrite`), and a
message of at most four words is written straight into the server's registers
(`performCallDonatingDelivered`): the call builds no object, no message and no table, on
one core or across two. -/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.RobinHood SeLe4n.Kernel.Concurrency

section MessageSlots

variable (r : SeLe4n.ThreadId) (ρ : SeLe4n.RegisterFile → SeLe4n.RegisterFile)
  (μ : Option IpcMessage → Option IpcMessage) (π : UInt64 → UInt64)

theorem hasSufficientBudget_msg (st : SystemState) (t : TCB) :
    hasSufficientBudget (st.mapTcbInPlace r (TCB.withMessageSlots ρ μ π)) t =
      hasSufficientBudget st t := by
  unfold hasSufficientBudget
  simp only [SystemState.getSchedContext?_mapTcbInPlace]

theorem hasSufficientBudget_withMessageSlots (st : SystemState) (t : TCB) :
    hasSufficientBudget st (TCB.withMessageSlots ρ μ π t) = hasSufficientBudget st t := rfl

theorem markCandidacyGainFor_msg (st : SystemState) (tid : SeLe4n.ThreadId) (e : Bool) :
    markCandidacyGainFor (st.mapTcbInPlace r (TCB.withMessageSlots ρ μ π)) tid e =
      (markCandidacyGainFor st tid e).mapTcbInPlace r (TCB.withMessageSlots ρ μ π) := by
  unfold markCandidacyGainFor
  split
  · rfl
  · rcases getTcb?_msg_cases r ρ μ π st tid with h | ⟨_, h⟩ <;> rw [h]
    · cases st.getTcb? tid with
      | none => rfl
      | some t =>
        simp only [hasSufficientBudget_msg]
        split
        · exact markKeyFlagsOver_msg r ρ μ π st _ _ _ _
        · rfl
    · cases st.getTcb? tid with
      | none => rfl
      | some t =>
        simp only [Option.map_some, hasSufficientBudget_msg, hasSufficientBudget_withMessageSlots,
          TCB.withMessageSlots_runCoreCode]
        split
        · exact markKeyFlagsOver_msg r ρ μ π st _ _ _ _
        · rfl

theorem updateSchedContext_msg (st : SystemState) (scId : SeLe4n.SchedContextId)
    (f : SchedContext → SchedContext) :
    (st.mapTcbInPlace r (TCB.withMessageSlots ρ μ π)).updateSchedContext scId f =
      (st.updateSchedContext scId f).mapTcbInPlace r (TCB.withMessageSlots ρ μ π) := by
  rw [SystemState.updateSchedContext_eq_impl]
  unfold SystemState.updateSchedContextImpl
  rw [SystemState.getSchedContext?_mapTcbInPlace]
  split
  · exact modifyObject_msg r ρ μ st _ _ (fun o => by cases o <;> rfl)
  · rfl

theorem lookupTcb_msg (st : SystemState) (x : SeLe4n.ThreadId) (hx : r ≠ x) :
    lookupTcb (st.mapTcbInPlace r (TCB.withMessageSlots ρ μ π)) x = lookupTcb st x := by
  unfold lookupTcb
  rw [SystemState.getTcb?_mapTcbInPlace, ite_eq_right hx]

end MessageSlots

/-- **The donation commutes with a delivery** to a thread other than the donor. -/
theorem donateSchedContextInPlace_msg (r : SeLe4n.ThreadId)
    (ρ : SeLe4n.RegisterFile → SeLe4n.RegisterFile) (μ : Option IpcMessage → Option IpcMessage)
    (π : UInt64 → UInt64) (st : SystemState) (client server : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (hC : r ≠ client) :
    donateSchedContextInPlace (st.mapTcbInPlace r (TCB.withMessageSlots ρ μ π)) client server scId =
      (donateSchedContextInPlace st client server scId).mapTcbInPlace r
        (TCB.withMessageSlots ρ μ π) := by
  unfold donateSchedContextInPlace
  simp only [SystemState.getSchedContext?_mapTcbInPlace, SystemState.getReply?_mapTcbInPlace,
    lookupTcb_msg r ρ μ π st client hC, hasSufficientBudget_msg]
  cases st.getSchedContext? scId with
  | none => rfl
  | some sc =>
    cases lookupTcb st client with
    | none => rfl
    | some donor =>
      try dsimp only
      by_cases hk : donor.replyObjectCode = 0
      · simp only [hk, ↓reduceIte]
      · simp only [hk, ↓reduceIte]
        cases st.getReply? ⟨donor.replyObjectCode⟩ with
        | none => rfl
        | some pr =>
          try dsimp only
          rw [show SeLe4n.ReplyId.ofLinkCode sc.scReplyCode = sc.scReply from rfl]
          cases sc.scReply with
          | none =>
            rcases getTcb?_msg_cases r ρ μ π st server with h | ⟨_, h⟩ <;> rw [h] <;>
              cases st.getTcb? server <;> (try simp only [Option.map_none]) <;>
              try (with_reducible rfl)
            all_goals
              try simp only [Option.map_some, TCB.withMessageSlots_priority,
                TCB.withMessageSlots_domain, hasSufficientBudget_withMessageSlots]
              try dsimp only
              rw [updateSchedContext_msg r ρ μ π _ _ _,
                modifyObject_msg r ρ μ _ _ _
                  (fun o => by cases o <;> rfl),
                updateTcb_msg r ρ μ π _ client _ (fun h => absurd h hC.symm),
                updateTcb_msg r ρ μ π _ server _ ?_,
                markCandidacyGainFor_msg, markKeyChangeParts_msg, markCandidacyGainFor_msg,
                markKeyChangeParts_msg]
            all_goals (repeat (first | (intro _ _; rfl)))
          | some old =>
            rcases getTcb?_msg_cases r ρ μ π st server with h | ⟨_, h⟩ <;> rw [h] <;>
              cases st.getTcb? server <;> (try simp only [Option.map_none]) <;>
              try (with_reducible rfl)
            all_goals
              try simp only [Option.map_some, TCB.withMessageSlots_priority,
                TCB.withMessageSlots_domain, hasSufficientBudget_withMessageSlots]
              try dsimp only
              rw [updateSchedContext_msg r ρ μ π _ _ _,
                modifyObject_msg r ρ μ _ _ _
                  (fun o => by cases o <;> rfl),
                modifyObject_msg r ρ μ _ _ _ (fun o => by cases o <;> rfl),
                updateTcb_msg r ρ μ π _ client _ (fun h => absurd h hC.symm),
                updateTcb_msg r ρ μ π _ server _ ?_,
                markCandidacyGainFor_msg, markKeyChangeParts_msg, markCandidacyGainFor_msg,
                markKeyChangeParts_msg]
            all_goals (repeat (first | (intro _ _; rfl)))

section ReleaseMoves
variable (r : SeLe4n.ThreadId) (g : TCB → TCB)

/-- A context written in its slot commutes with a thread written in its slot. -/
theorem mapSchedContextInPlace_mapTcbInPlace (st : SystemState) (s : SeLe4n.SchedContextId)
    (f : SchedContext → SchedContext) :
    (st.mapTcbInPlace r g).mapSchedContextInPlace s f =
      (st.mapSchedContextInPlace s f).mapTcbInPlace r g :=
  SystemState.mapTcbInPlace_swap_objects st r g _ _ (fun _ o => by cases o <;> rfl)

theorem releaseNextOn_mapTcbInPlace (st : SystemState) :
    (st.mapTcbInPlace r g).releaseNextOn = st.releaseNextOn := by
  funext c s; unfold SystemState.releaseNextOn; rw [SystemState.getSchedContext?_mapTcbInPlace]

theorem releaseAtOn_mapTcbInPlace (st : SystemState) :
    (st.mapTcbInPlace r g).releaseAtOn = st.releaseAtOn := by
  funext c s; unfold SystemState.releaseAtOn; rw [SystemState.getSchedContext?_mapTcbInPlace]

theorem releaseQueuedOn_mapTcbInPlace (st : SystemState) :
    (st.mapTcbInPlace r g).releaseQueuedOn = st.releaseQueuedOn := by
  funext c s; unfold SystemState.releaseQueuedOn; rw [SystemState.getSchedContext?_mapTcbInPlace]

theorem releaseQueuedAnywhere_mapTcbInPlace (st : SystemState) (s : SeLe4n.SchedContextId) :
    (st.mapTcbInPlace r g).releaseQueuedAnywhere s = st.releaseQueuedAnywhere s := by
  unfold SystemState.releaseQueuedAnywhere; rw [SystemState.getSchedContext?_mapTcbInPlace]

theorem releasePredOn_mapTcbInPlace (st : SystemState) :
    (st.mapTcbInPlace r g).releasePredOn = st.releasePredOn := by
  funext c s; unfold SystemState.releasePredOn SystemState.releasePrevOn
  rw [SystemState.getSchedContext?_mapTcbInPlace, SystemState.mapTcbInPlace_scheduler]

theorem releaseSetPrev_mapTcbInPlace (st : SystemState) (n p : UInt64) :
    (st.mapTcbInPlace r g).releaseSetPrev n p = (st.releaseSetPrev n p).mapTcbInPlace r g := by
  unfold SystemState.releaseSetPrev
  split
  · rfl
  · exact mapSchedContextInPlace_mapTcbInPlace r g st _ _

theorem releaseUnlinkOn_mapTcbInPlace (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) :
    (st.mapTcbInPlace r g).releaseUnlinkOn c s = (st.releaseUnlinkOn c s).mapTcbInPlace r g := by
  unfold SystemState.releaseUnlinkOn
  simp only [releaseQueuedOn_mapTcbInPlace, releasePredOn_mapTcbInPlace, releaseSetPrev_mapTcbInPlace,
    releaseNextOn_mapTcbInPlace, SystemState.mapTcbInPlace_scheduler,
    mapSchedContextInPlace_mapTcbInPlace]
  split
  · split <;> rfl
  · rfl

theorem releaseLinkIn_mapTcbInPlace (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId)
    (t : UInt64) :
    (st.mapTcbInPlace r g).releaseLinkIn c s t = (st.releaseLinkIn c s t).mapTcbInPlace r g := by
  unfold SystemState.releaseLinkIn
  simp only [SystemState.releasePredBefore_eq, releaseNextOn_mapTcbInPlace,
    releaseSetPrev_mapTcbInPlace,
    releaseAtOn_mapTcbInPlace, SystemState.mapTcbInPlace_scheduler,
    mapSchedContextInPlace_mapTcbInPlace]
  split <;> rfl

theorem releaseRemoveOn_mapTcbInPlace (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) :
    (st.mapTcbInPlace r g).releaseRemoveOn c s = (st.releaseRemoveOn c s).mapTcbInPlace r g := by
  unfold SystemState.releaseRemoveOn
  rw [releaseUnlinkOn_mapTcbInPlace]; rfl

theorem releaseInsertOn_mapTcbInPlace (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId)
    (t : UInt64) :
    (st.mapTcbInPlace r g).releaseInsertOn c s t = (st.releaseInsertOn c s t).mapTcbInPlace r g := by
  unfold SystemState.releaseInsertOn
  rw [releaseQueuedAnywhere_mapTcbInPlace, SystemState.getSchedContext?_mapTcbInPlace]
  split
  · rfl
  · unfold SystemState.releaseInsertFresh
    rw [releaseLinkIn_mapTcbInPlace]; rfl

/-- **The replenishment migration commutes with a thread written in its slot**:
it moves a context's release link and the ghost queues, and reads no thread. -/
theorem migrateSchedContextReplenishment_mapTcbInPlace (st : SystemState)
    (scId : SeLe4n.SchedContextId) (fromCore toCore : CoreId) :
    migrateSchedContextReplenishment (st.mapTcbInPlace r g) scId fromCore toCore =
      (migrateSchedContextReplenishment st scId fromCore toCore).mapTcbInPlace r g := by
  unfold migrateSchedContextReplenishment
  split
  · rfl
  · rw [releaseQueuedOn_mapTcbInPlace, releaseAtOn_mapTcbInPlace]
    dsimp only
    split
    · rw [releaseRemoveOn_mapTcbInPlace, releaseInsertOn_mapTcbInPlace]; rfl
    · rfl

end ReleaseMoves

/-- **The donation a call makes, checked before any write**: an unbound
receiver, a caller holding a context it is the bound thread of, the context's
slot local, and the frame below it, if any, another reply whose slot is local.
Read off the codes, so the test builds nothing.  Donor and server may be homed
on different cores: the replenishment migration moves the context's release
link in its slot whatever the cores. -/
@[inline] def callDonationReady (st : SystemState) (caller _r : SeLe4n.ThreadId) (ct rt : TCB)
    (rid : SeLe4n.ReplyId) : Bool :=
  rt.scBindingScCode == 0 &&
  (let k := ct.scBindingScCode
   if k = 0 then false else
     storeLeavesIndexAndTypes st (SeLe4n.SchedContextId.toObjId ⟨k⟩) .schedContext &&
     st.objects.findsKey (SeLe4n.SchedContextId.toObjId ⟨k⟩) &&
     (match st.getSchedContext? ⟨k⟩ with
      | some sc => SeLe4n.ThreadId.linkIs sc.boundThreadCode caller &&
          (match sc.scReply with
           | none => true
           | some old => old != rid &&
               storeLeavesIndexAndTypes st old.toObjId .reply &&
               st.objects.findsKey old.toObjId &&
               (st.getReply? old).isSome)
      | none => false))

/-- **A donating call writes only its slots**: the rendezvous's
(`callTakesReplyInPlace`) and the donation's (`callDonationReady`). -/
@[inline] def callDonatesInPlace (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rt : TCB) (rid : SeLe4n.ReplyId) : Bool :=
  callTakesReplyInPlace st endpointId caller r rt rid &&
  (match st.getTcb? caller with
   | some ct => callDonationReady st caller r ct rt rid
   | none => false)

/-- The context a caller runs on, read off its binding's code. -/
@[inline] def callerScId (st : SystemState) (caller : SeLe4n.ThreadId) : SeLe4n.SchedContextId :=
  match st.getTcb? caller with
  | some ct => ⟨ct.scBindingScCode⟩
  | none => ⟨0⟩

/-- The donating call's state: the rendezvous, the donation, then the
replenishment migration from the donor's home core to the server's
(`donorHome`, `doneeHome`, read off the pre-state), each write in its slot. -/
noncomputable def performCallDonating (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (scId : SeLe4n.SchedContextId) (donorHome doneeHome : Concurrency.CoreId)
    (msg : IpcMessage) (core : Concurrency.CoreId) : SystemState :=
  (migrateSchedContextReplenishment
      (donateSchedContextInPlace (storeCallRendezvous st endpointId caller r next rid msg core)
        caller r scId) scId donorHome doneeHome)

/-- `performCallDonating` behind the successor's link word
(`performCallDonatingCode_eq`). -/
@[noinline] def performCallDonatingCode (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (nextCode : UInt64) (rid : SeLe4n.ReplyId)
    (scId : SeLe4n.SchedContextId) (donorHome doneeHome : Concurrency.CoreId)
    (msg : IpcMessage) (core : Concurrency.CoreId) : SystemState :=
  (migrateSchedContextReplenishment
      (donateSchedContextInPlace (storeCallRendezvousCode st endpointId caller r nextCode rid msg
        core) caller r scId) scId donorHome doneeHome)

theorem performCallDonatingCode_eq (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (nextCode : UInt64) (rid : SeLe4n.ReplyId)
    (scId : SeLe4n.SchedContextId) (donorHome doneeHome : Concurrency.CoreId)
    (msg : IpcMessage) (core : Concurrency.CoreId) :
    performCallDonatingCode st endpointId caller r nextCode rid scId donorHome doneeHome msg core =
      performCallDonating st endpointId caller r (SeLe4n.ThreadId.ofLinkCode nextCode) rid scId
        donorHome doneeHome msg core := by
  unfold performCallDonatingCode performCallDonating
  rw [storeCallRendezvousCode_eq]

/-- **The donating call, delivered**: the server woken without the message, the
donation, then the message's frame written into the server's
saved registers. -/
@[noinline] def performCallDonatingDelivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (nextCode : UInt64) (rid : SeLe4n.ReplyId)
    (scId : SeLe4n.SchedContextId) (donorHome doneeHome : Concurrency.CoreId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool)
    (core : Concurrency.CoreId) : SystemState :=
  let X := (migrateSchedContextReplenishment
      (donateSchedContextInPlace (storeCallRendezvousReady st endpointId caller r nextCode rid core)
        caller r scId) scId donorHome doneeHome)
  writeDeliveredFrameIfReady X r (Architecture.regMessageFrameW layout rf len badgeWord badged)
    (fun _ => holdDeliveredBody X r layout rf len badgeWord badged)

/-- A donating call carrying more than four words: held and staged as the
specification does, out of line. -/
@[noinline] def callDonatingStaged (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (nextCode : UInt64) (rid : SeLe4n.ReplyId)
    (scId : SeLe4n.SchedContextId) (donorHome doneeHome : Concurrency.CoreId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badge : Option SeLe4n.Badge)
    (core : Concurrency.CoreId) : SystemState :=
  Architecture.stageWokenDelivery
    (performCallDonatingCode st endpointId caller r nextCode rid scId donorHome
      doneeHome { registers := Architecture.regMessageBody layout rf len, badge := badge } core)
    (some r) 0

/-- The checked call arm's donating rendezvous: delivered for a message of at
most four words, staged otherwise. -/
@[inline] def callRendezvousDonatingDelivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (nextCode : UInt64) (rid : SeLe4n.ReplyId)
    (scId : SeLe4n.SchedContextId) (donorHome doneeHome : Concurrency.CoreId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool)
    (core : Concurrency.CoreId) : SystemState :=
  if Architecture.regMessageLength layout len ≤ 4 then
    performCallDonatingDelivered st endpointId caller r nextCode rid scId donorHome doneeHome layout
      rf len badgeWord badged core
  else callDonatingStaged st endpointId caller r nextCode rid scId donorHome doneeHome layout rf
    len (SeLe4n.Badge.opt badgeWord badged) core

/-- **The staged donating call is the delivered one** for a message of at most
four words. -/
theorem stageWokenDelivery_performCallDonating (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (scId : SeLe4n.SchedContextId) (donorHome doneeHome : Concurrency.CoreId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool)
    (core : Concurrency.CoreId) (hNe : caller ≠ r)
    (hSz : Architecture.regMessageLength layout len ≤ 4)
    (hNext : next ≠ some ⟨0⟩) :
    Architecture.stageWokenDelivery
        (performCallDonating st endpointId caller r next rid scId donorHome doneeHome
          { registers := Architecture.regMessageBody layout rf len,
            badge := SeLe4n.Badge.opt badgeWord badged } core)
        (some r) 0 =
      performCallDonatingDelivered st endpointId caller r (ThreadId.linkCode next) rid scId
        donorHome doneeHome layout rf len badgeWord badged core := by
  unfold performCallDonating performCallDonatingDelivered
  rw [Architecture.regMessageFrameW_eq, storeCallRendezvous_eq_hold _ _ _ _ _ _ _ _ hNe hNext,
    donateSchedContextInPlace_msg _ _ _ _ _ _ _ _ (Ne.symm hNe),
    migrateSchedContextReplenishment_mapTcbInPlace, Architecture.stageWokenDelivery_some,
    stageDeliveredMessage_holdMessage _ _ _
      (by rw [Architecture.regMessageBody_size]; exact hSz),
    Architecture.returnFrameOfMessage_regMessageBody]
  rfl

/-- **The in-place donation keeps the chain**: on the states whose checks pass
it is `donateSchedContext`'s state (`donateSchedContext_eq_inPlace`), so it
carries that transition's chain result. -/
theorem donateSchedContextInPlace_preserves_donationChainWellFormed (st : SystemState)
    (client server : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (sc : SchedContext) (donor srv : TCB)
    (rid : SeLe4n.ReplyId) (pr : Reply)
    (hSc : st.getSchedContext? scId = some sc) (hB : sc.boundThread = some client)
    (hC : lookupTcb st client = some donor) (hRO : donor.replyObject = some rid)
    (hR : st.getReply? rid = some pr) (hPrev : pr.prev = none) (hNext : pr.next = none)
    (hCaller : pr.caller ≠ none) (hNe : sc.scReply ≠ some rid)
    (hOld : ∀ old, sc.scReply = some old →
      (∃ oR, st.getReply? old = some oR) ∧
      storeLeavesIndexAndTypes st old.toObjId .reply = true ∧
      st.objects.findsKey old.toObjId = true)
    (hS : st.getTcb? server = some srv) (hSRes : server.isReserved = false)
    (hLsc : storeLeavesIndexAndTypes st scId.toObjId .schedContext = true)
    (hFsc : st.objects.findsKey scId.toObjId = true)
    (hLr : storeLeavesIndexAndTypes st rid.toObjId .reply = true)
    (hFr : st.objects.findsKey rid.toObjId = true)
    (hLc : storeLeavesIndexAndTypes st client.toObjId .tcb = true)
    (hFc : st.objects.findsKey client.toObjId = true)
    (hLs : storeLeavesIndexAndTypes st server.toObjId .tcb = true)
    (hObjInv : st.objects.invExt) (hChain : donationChainWellFormed st)
    (hScNz : scId.word ≠ 0) :
    donationChainWellFormed (donateSchedContextInPlace st client server scId) :=
  donateSchedContext_preserves_donationChainWellFormed st _ client server scId hObjInv hChain hScNz
    (donateSchedContext_eq_inPlace st client server scId sc donor srv rid pr hSc hB hC hRO hR
      hPrev hNext hCaller hNe hOld hS hSRes hLsc hFsc hLr hFr hLc hFc hLs)

end SeLe4n.Kernel
