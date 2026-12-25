-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n

/-!
# Test-only comparison, hashing and default instances of the kernel's values

WS-KI KI2's rule: a kernel type has no derived or hand-written `DecidableEq`,
`BEq`, `Hashable` or `Inhabited` instance the kernel modules compile unless the
kernel's code or a proof uses it.  The ones only the suites, the harness and
the probes use live here, in a testing module the kernel image does not link,
in the order of the modules that declare their types.
-/

open SeLe4n SeLe4n.Model SeLe4n.Kernel

namespace SeLe4n.Testing

/-! The kernel's own equality and default of these types are proof-only
(`noncomputable`, WS-KI KI2); the suites run comparisons and defaults over
them, so they get computable ones here, which instance resolution prefers as
the later declarations. -/

/-- A register name compared by its number, for the suites. -/
instance : DecidableEq SeLe4n.RegName := fun a b =>
  decidable_of_iff (a.val = b.val) ⟨fun h => by cases a; cases b; cases h; rfl, fun h => h ▸ rfl⟩

deriving instance DecidableEq for SeLe4n.Model.PagePermissions

/-- The zero address, as the kernel's proof-only default. -/
instance : Inhabited SeLe4n.PAddr := ⟨SeLe4n.PAddr.ofWord 0⟩

deriving instance DecidableEq for SeLe4n.Kernel.ReadableStructure,
  SeLe4n.Kernel.CoreDispatch.ContextSwitchSite, SeLe4n.Model.Syscall,
  SeLe4n.Model.LinkField, SeLe4n.Model.TreeField, SeLe4n.Kernel.RefusalSeamClass,
  SeLe4n.Kernel.Architecture.PageTableLevel, SeLe4n.Kernel.Architecture.CacheBarrierKind,
  SeLe4n.Kernel.Architecture.KernelCodeWriteSite, SeLe4n.Kernel.KernelOperation,
  SeLe4n.Platform.RPi5.BCM2712Config, SeLe4n.Irq

deriving instance Inhabited for SeLe4n.Kernel.Concurrency.RwLockState, SeLe4n.ReplyId,
  SeLe4n.SchedContextId, SeLe4n.InterruptLineSet, SeLe4n.Model.SyscallId,
  SeLe4n.Kernel.Architecture.TlbInvalidation,
  SeLe4n.Kernel.Architecture.TlbShootdownDescriptor,
  SeLe4n.Kernel.Architecture.SyscallReturnFrame

/-- The null capability pointer, as the kernel's proof-only default. -/
instance : Inhabited SeLe4n.CPtr := ⟨SeLe4n.CPtr.ofNat 0⟩

/-- The empty reply object, as the kernel's proof-only default. -/
instance : Inhabited SeLe4n.Kernel.Reply := ⟨SeLe4n.Kernel.Reply.empty SeLe4n.ReplyId.sentinel⟩

/-- Taints compared as the compiled kernel compares them. -/
instance : DecidableEq SeLe4n.Kernel.DeclassificationTaint :=
  SeLe4n.Kernel.DeclassificationTaint.decEqImpl

/-- A register name hashed by its number, for the suites. -/
instance : Hashable SeLe4n.RegName := ⟨fun r => hash r.val⟩

/-- A register value hashed by its word, for the suites. -/
instance : Hashable SeLe4n.RegValue := ⟨fun r => hash r.word⟩

/-- Faults compared by the suites' decidable equality. -/
instance : BEq SeLe4n.Model.Fault := instBEqOfDecidableEq

/-- Whether a sequence covers a kind, for the suites. -/
instance (s : SeLe4n.Kernel.Architecture.CacheBarrierSequence)
    (k : SeLe4n.Kernel.Architecture.CacheBarrierKind) : Decidable (s.covers k) :=
  inferInstanceAs (Decidable (k ∈ s.leaves))

end SeLe4n.Testing

namespace SeLe4n.Kernel.RobinHood

instance [BEq α] [Hashable α] : Inhabited (RHTable α β) where
  default := RHTable.empty minPracticalRHCapacity (by decide)

/-- Two RHTables are equal if they have the same size and every entry in each
    table exists with the same value in the other. The reverse fold ensures
    symmetry: `(a == b) = (b == a)` for well-formed tables with unique keys.

    **AK8-J (WS-AK / DS-M04):** `LawfulBEq (RHTable α β)` is NOT provided as
    an instance. Proofs requiring lawful entry-wise equality must supply
    `[LawfulBEq β]` at the call site and establish the `LawfulBEq` proof
    inline (or import an ad-hoc witness from a deployment-specific module).
    See the file-level docstring above for the full contract. -/
instance [BEq α] [Hashable α] [LawfulBEq α] [BEq β] : BEq (RHTable α β) where
  beq a b :=
    a.size == b.size &&
    a.fold (init := true) (fun acc k v =>
      acc && match b.get? k with
        | some v' => v == v'
        | none => false) &&
    b.fold (init := true) (fun acc k v =>
      acc && match a.get? k with
        | some v' => v == v'
        | none => false)

end SeLe4n.Kernel.RobinHood

namespace SeLe4n.Testing

deriving instance Inhabited for SeLe4n.Irq

deriving instance Inhabited for SeLe4n.ObjectKind

deriving instance DecidableEq for SeLe4n.KindedObjId

deriving instance Inhabited for SeLe4n.KindedObjId

deriving instance Inhabited for SeLe4n.Kernel.Architecture.BarrierKind

deriving instance DecidableEq for SeLe4n.Kernel.Concurrency.SharingDomain

deriving instance Inhabited for SeLe4n.Kernel.Concurrency.SharingDomain

deriving instance Inhabited for SeLe4n.RegName

deriving instance Inhabited for SeLe4n.RegValue

deriving instance DecidableEq for SeLe4n.SystemRegisterFile

deriving instance DecidableEq for SeLe4n.InterruptLineSet

deriving instance DecidableEq for SeLe4n.SystemRegisterIndex

deriving instance DecidableEq for SeLe4n.SyscallRegisterLayout

end SeLe4n.Testing

namespace SeLe4n.Model

/-- WS-RR RR4.2: the default fault is the null VM fault — a fault value is
never `default` on any kernel path, but `Inhabited` lets `Fault` sit inside
`getD`-style total readers. -/
instance : Inhabited Fault := ⟨.vmFault 0 0 false⟩

end SeLe4n.Model

namespace SeLe4n.Testing

deriving instance Inhabited for SeLe4n.Model.FaultContext

deriving instance DecidableEq for SeLe4n.Model.FaultRegisterWindow

deriving instance Inhabited for SeLe4n.Model.FaultRegisterWindow

deriving instance DecidableEq for SeLe4n.Model.ThreadFault

deriving instance Inhabited for SeLe4n.Model.ThreadFault

end SeLe4n.Testing

namespace SeLe4n.Model

instance : Inhabited ThreadFaultWords := ⟨{}⟩

end SeLe4n.Model

namespace SeLe4n.Testing

deriving instance DecidableEq for SeLe4n.Kernel.Budget

deriving instance DecidableEq for SeLe4n.Kernel.Period

deriving instance DecidableEq for SeLe4n.Kernel.ReplenishmentEntry

end SeLe4n.Testing

namespace SeLe4n.Kernel

instance : Inhabited SchedContextBinding where
  default := .unbound

end SeLe4n.Kernel

namespace SeLe4n.Erased

instance {α : Sort u} [Inhabited α] : Inhabited (Erased α) := ⟨mk default⟩

end SeLe4n.Erased

namespace SeLe4n.Kernel.DeclassificationTaint

instance : Inhabited DeclassificationTaint := ⟨empty⟩

end SeLe4n.Kernel.DeclassificationTaint

namespace SeLe4n.Testing

deriving instance DecidableEq for SeLe4n.Model.AccessRight

deriving instance DecidableEq for SeLe4n.Model.FrameMapping

deriving instance DecidableEq for SeLe4n.Model.MappedPage

deriving instance DecidableEq for SeLe4n.Model.TransferCap

deriving instance DecidableEq for SeLe4n.Model.IpcTimeoutResult

deriving instance Inhabited for SeLe4n.Model.ThreadState

deriving instance DecidableEq for SeLe4n.Model.IntrusiveQueue

deriving instance Inhabited for SeLe4n.Model.Syscall

deriving instance DecidableEq for SeLe4n.Model.SyscallDecodeResult

end SeLe4n.Testing

namespace SeLe4n.Model

instance : Hashable PagePermissions where
  hash p := mixHash (hash p.read) (mixHash (hash p.write) (mixHash (hash p.execute)
            (mixHash (hash p.user) (hash p.cacheable))))

end SeLe4n.Model

namespace SeLe4n.Testing

deriving instance DecidableEq for SeLe4n.Model.DerivationOp

deriving instance DecidableEq for SeLe4n.Model.CapDerivationEdge

end SeLe4n.Testing

namespace SeLe4n.Model.ObjectStore

instance : Inhabited ObjectStore := ⟨{}⟩

end SeLe4n.Model.ObjectStore

namespace SeLe4n.Kernel.RunQueueEnds

instance : Inhabited RunQueueEnds := ⟨empty⟩

end SeLe4n.Kernel.RunQueueEnds

namespace SeLe4n.Testing

deriving instance Inhabited for SeLe4n.Kernel.ReplenishQueue

end SeLe4n.Testing

namespace SeLe4n.Kernel.Architecture.TlbShootdownState

instance : Inhabited TlbShootdownState := ⟨initial⟩

end SeLe4n.Kernel.Architecture.TlbShootdownState

namespace SeLe4n.Testing

deriving instance Inhabited for SeLe4n.Kernel.Architecture.ShootdownRoundLockId

deriving instance Inhabited for SeLe4n.Kernel.Architecture.ICacheInvalidation

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.PhysicalWrite

end SeLe4n.Testing

namespace SeLe4n.Kernel.Architecture.PhysicalWriteLedger

instance : Inhabited PhysicalWriteLedger := ⟨empty⟩

end SeLe4n.Kernel.Architecture.PhysicalWriteLedger

namespace SeLe4n.Testing

deriving instance DecidableEq for SeLe4n.Kernel.RenderedDeclassificationBasis

deriving instance DecidableEq for SeLe4n.Kernel.RefusalLedger

end SeLe4n.Testing

namespace SeLe4n.Kernel.RefusalLedger

instance : Inhabited RefusalLedger := ⟨initial⟩

end SeLe4n.Kernel.RefusalLedger

namespace SeLe4n.Testing

deriving instance Inhabited for SeLe4n.Kernel.RefusalSeamClass

deriving instance DecidableEq for SeLe4n.Model.PerCoreFlags

end SeLe4n.Testing

namespace SeLe4n.Model.PerCoreFlags

instance : Inhabited PerCoreFlags := ⟨none⟩

end SeLe4n.Model.PerCoreFlags

namespace SeLe4n.Testing

deriving instance DecidableEq for SeLe4n.Model.TimeoutError

deriving instance DecidableEq for SeLe4n.Model.TlbEntry

end SeLe4n.Testing

namespace SeLe4n.Model

instance : Inhabited TlbState where
  default := TlbState.empty

end SeLe4n.Model

namespace SeLe4n.Testing

deriving instance BEq for SeLe4n.Model.ICacheLine

deriving instance DecidableEq for SeLe4n.Model.ICacheLine

end SeLe4n.Testing

namespace SeLe4n.Model

instance : Inhabited ICacheState where
  default := ICacheState.empty

end SeLe4n.Model

namespace SeLe4n.Testing

deriving instance Inhabited for SeLe4n.Kernel.Architecture.PageTableLevel

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.Shareability

deriving instance Inhabited for SeLe4n.Kernel.Architecture.Shareability

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.AccessPermission

deriving instance Inhabited for SeLe4n.Kernel.Architecture.AccessPermission

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.PageAttributes

deriving instance Inhabited for SeLe4n.Kernel.Architecture.PageAttributes

end SeLe4n.Testing

namespace SeLe4n.Kernel.Architecture

instance : BEq PageTableLevel where
  beq a b := match a, b with
    | .l0, .l0 | .l1, .l1 | .l2, .l2 | .l3, .l3 => true
    | _, _ => false

instance : BEq Shareability where
  beq a b := match a, b with
    | .nonShareable, .nonShareable
    | .outerShareable, .outerShareable
    | .innerShareable, .innerShareable => true
    | _, _ => false

instance : BEq AccessPermission where
  beq a b := match a, b with
    | .rwEL1, .rwEL1 | .rwAll, .rwAll
    | .roEL1, .roEL1 | .roAll, .roAll => true
    | _, _ => false

instance : BEq PageAttributes where
  beq a b :=
    a.attrIndex == b.attrIndex && a.ap == b.ap && a.sh == b.sh &&
    a.af == b.af && a.pxn == b.pxn && a.uxn == b.uxn &&
    a.contiguous == b.contiguous && a.dirty == b.dirty

end SeLe4n.Kernel.Architecture

namespace SeLe4n.Testing

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.PageTableDescriptor

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.IpcBufferRead.IpcBufferReadError

deriving instance Inhabited for SeLe4n.Kernel.Architecture.ReturnShape

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SyscallOutcome

deriving instance Inhabited for SeLe4n.Kernel.Architecture.FaultRestartFrame

deriving instance DecidableEq for SeLe4n.Kernel.CapDataKind

deriving instance BEq for SeLe4n.Kernel.Architecture.CacheLineState

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.CacheLineState

deriving instance Inhabited for SeLe4n.Kernel.Concurrency.SgiKind

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.DCacheMaintenance

deriving instance Inhabited for SeLe4n.Kernel.Architecture.DCacheMaintenance

deriving instance Inhabited for SeLe4n.Kernel.Architecture.KernelCodeWriteSite

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.CoherentAgent

deriving instance DecidableEq for SeLe4n.Model.SchedPoint

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SyscallArgDecode.MintReplyCapArgs

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SyscallArgDecode.CSpaceDeleteArgs

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SyscallArgDecode.UntypedRetypeArgs

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SyscallArgDecode.VSpaceMapArgs

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SyscallArgDecode.PageMapArgs

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SyscallArgDecode.VSpaceUnifyInstructionArgs

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SyscallArgDecode.NotificationWaitArgs

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SyscallArgDecode.SchedContextConfigureArgs

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SyscallArgDecode.SchedContextBindArgs

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SyscallArgDecode.SchedContextUnbindArgs

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SyscallArgDecode.TcbBindNotificationArgs

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SyscallArgDecode.TcbUnbindNotificationArgs

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SyscallArgDecode.IrqControlGetArgs

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SyscallArgDecode.AsidControlMakePoolArgs

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SyscallArgDecode.IrqHandlerSetNotificationArgs

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SyscallArgDecode.SuspendArgs

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SyscallArgDecode.ResumeArgs

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SyscallArgDecode.SetPriorityArgs

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SyscallArgDecode.SetMCPriorityArgs

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SyscallArgDecode.SetAffinityArgs

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SyscallArgDecode.AuditReadArgs

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SyscallArgDecode.AuditDrainArgs

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SyscallArgDecode.SetSpaceArgs

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SyscallArgDecode.PageTableMapArgs

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.SynchronousExceptionClass

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.ExceptionContext

deriving instance Inhabited for SeLe4n.Kernel.Architecture.ExceptionContext

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.FaultReplyOutcome

deriving instance Inhabited for SeLe4n.Kernel.Architecture.FaultReplyOutcome

deriving instance DecidableEq for SeLe4n.Model.CapType

deriving instance DecidableEq for SeLe4n.Kernel.CancelledMiddleCallerPolicy

deriving instance DecidableEq for SeLe4n.Kernel.CarveRequest

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.ArchAssumption

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.AdapterErrorKind

deriving instance Inhabited for SeLe4n.Kernel.Concurrency.MemoryOrder

deriving instance Inhabited for SeLe4n.Kernel.Concurrency.AtomicLocation

deriving instance Inhabited for SeLe4n.Kernel.Concurrency.MemoryEvent

deriving instance Inhabited for SeLe4n.Kernel.Concurrency.MemoryTrace

deriving instance Inhabited for SeLe4n.Kernel.Concurrency.AccessMode

deriving instance DecidableEq for SeLe4n.Kernel.Concurrency.RwLockOp

deriving instance DecidableEq for SeLe4n.Kernel.Concurrency.ConcreteRwLockOp

deriving instance Inhabited for SeLe4n.Kernel.Concurrency.LockKind

deriving instance Inhabited for SeLe4n.Kernel.Concurrency.LockId

deriving instance Inhabited for SeLe4n.Kernel.Concurrency.LockKey

end SeLe4n.Testing

namespace SeLe4n.Kernel.Concurrency.LockSet

/-- WS-SM SM3.B: structural equality on `LockSet` reduces to equality
on the `pairs` field.

The well-formedness witness `hUniqueKeys` is a `Nodup` proof, which
is propositionally unique (proof irrelevance for Props), so two
`LockSet`s with the same `pairs` are definitionally equal at the
structure level.

Audit-pass-1 cleanup: removed a no-op `simp only at h` that was a
leftover from an earlier proof attempt — the `obtain` destructuring
reduces `s₁.pairs` and `s₂.pairs` to `p₁` and `p₂` automatically,
so `h` is already `p₁ = p₂` after destructuring. -/
instance : DecidableEq LockSet := fun s₁ s₂ =>
  if h : s₁.pairs = s₂.pairs then
    .isTrue (by
      obtain ⟨p₁, h₁⟩ := s₁
      obtain ⟨p₂, _h₂⟩ := s₂
      subst h
      rfl)
  else
    .isFalse (fun heq => h (heq ▸ rfl))

end SeLe4n.Kernel.Concurrency.LockSet

namespace SeLe4n.Testing

deriving instance DecidableEq for SeLe4n.Kernel.SuspendDonationCancelMembers

deriving instance DecidableEq for SeLe4n.Kernel.FaultHandlerTarget

deriving instance DecidableEq for SeLe4n.Kernel.FaultDisposition

deriving instance Inhabited for SeLe4n.Kernel.FaultDisposition

deriving instance DecidableEq for SeLe4n.Kernel.FaultDeliveryResult

deriving instance Inhabited for SeLe4n.Kernel.FaultDeliveryResult

deriving instance DecidableEq for SeLe4n.Kernel.IfObserver

end SeLe4n.Testing

namespace SeLe4n.Kernel

/-- WS-SM SM9.A.1a: decidable, like the predicate it generalises — an audit
consumer can check a concrete snapshot. -/
instance (st : SystemState) : Decidable (declassificationTrailWellFormed st = true) :=
  inferInstanceAs (Decidable (_ = true))

end SeLe4n.Kernel

namespace SeLe4n.Testing

deriving instance Inhabited for SeLe4n.Kernel.ReadableStructure

deriving instance Inhabited for SeLe4n.Kernel.AuditReadField

deriving instance Inhabited for SeLe4n.Kernel.RefusalReadField

deriving instance DecidableEq for SeLe4n.Kernel.DeclassifiedHopAuthorization

deriving instance Inhabited for SeLe4n.Kernel.DeclassifiedHopAuthorization

deriving instance DecidableEq for SeLe4n.Kernel.DeclassifiedHopRecord

deriving instance DecidableEq for SeLe4n.Kernel.ContentFlowClass

deriving instance DecidableEq for SeLe4n.Kernel.TaintPlan

deriving instance DecidableEq for SeLe4n.Kernel.SignalDelivery

deriving instance DecidableEq for SeLe4n.Kernel.SyscallGate

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.InFlightContext

deriving instance Inhabited for SeLe4n.Kernel.Architecture.InFlightContext

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.FpAccessOutcome

deriving instance Inhabited for SeLe4n.Kernel.Architecture.FpAccessOutcome

deriving instance Inhabited for SeLe4n.Kernel.Architecture.RestoreTarget

deriving instance BEq for SeLe4n.Platform.DeviceTreeParseError

deriving instance DecidableEq for SeLe4n.Platform.RPi5.MmioReadKind

deriving instance Inhabited for SeLe4n.Platform.RPi5.MmioReadKind

deriving instance DecidableEq for SeLe4n.Platform.RPi5.MmioWriteKind

deriving instance Inhabited for SeLe4n.Platform.RPi5.MmioWriteKind

deriving instance DecidableEq for SeLe4n.Platform.RPi5.MmioRegionDesc

deriving instance Inhabited for SeLe4n.Platform.RPi5.MmioRegionDesc

end SeLe4n.Testing

namespace SeLe4n.Platform.RPi5.MmioRegionDesc

instance : DecidableEq MmioRegionDesc := inferInstance

end SeLe4n.Platform.RPi5.MmioRegionDesc

namespace SeLe4n.Testing

deriving instance BEq for SeLe4n.Platform.RPi5.BarrierKind

deriving instance DecidableEq for SeLe4n.Platform.RPi5.BarrierKind

deriving instance DecidableEq for SeLe4n.Kernel.Concurrency.PerCoreStatsSnapshot

deriving instance Inhabited for SeLe4n.Kernel.Concurrency.PerCoreStatsSnapshot

deriving instance Inhabited for SeLe4n.Kernel.CoreDispatch.ContextSwitchSite

deriving instance DecidableEq for SeLe4n.Kernel.FrozenOps.FrozenOpBranch

deriving instance Inhabited for SeLe4n.Kernel.FrozenOps.FrozenOpBranch

end SeLe4n.Testing
