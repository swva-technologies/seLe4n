-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Testing.ObjectComparison

/-!
# Test-only `Repr` and `ToString` of the kernel's values

WS-KI KI2's rule: a kernel type has no `Repr` or `ToString` the kernel modules
compile.  Only the suites, the harness and the probes print a kernel value, so
the instances live here, in a testing module the kernel image does not link,
in the order of the modules that declare their types.

The spare cells and a table's entries are shown by name and by byte count;
the address space, the page table and the object are derived over them.
-/

open SeLe4n SeLe4n.Model SeLe4n.Kernel

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.Kernel.RobinHood.RHEntry

end SeLe4n.Testing

namespace SeLe4n.Kernel.RobinHood

instance [Repr α] [Repr β] : Repr (RHTable α β) where
  reprPrec t _ :=
    f!"RHTable(size={t.size}, capacity={t.capacity}, slots={repr t.slots})"

end SeLe4n.Kernel.RobinHood

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.ObjId

end SeLe4n.Testing

namespace SeLe4n.ObjId

instance : ToString ObjId where
  toString id := toString id.toNat

end SeLe4n.ObjId

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.ThreadId

end SeLe4n.Testing

namespace SeLe4n.ThreadId

instance : ToString ThreadId where
  toString tid := toString tid.toNat

end SeLe4n.ThreadId

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.DomainId

end SeLe4n.Testing

namespace SeLe4n.DomainId

instance : ToString DomainId where
  toString id := toString id.toNat

end SeLe4n.DomainId

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.Priority

end SeLe4n.Testing

namespace SeLe4n.Priority

instance : ToString Priority where
  toString prio := toString prio.toNat

end SeLe4n.Priority

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.Irq

end SeLe4n.Testing

namespace SeLe4n.Irq

instance : ToString Irq where
  toString irq := toString irq.toNat

end SeLe4n.Irq

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.SchedContextId

end SeLe4n.Testing

namespace SeLe4n.SchedContextId

instance : ToString SchedContextId where
  toString id := toString id.toNat

end SeLe4n.SchedContextId

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.ReplyId

end SeLe4n.Testing

namespace SeLe4n.ReplyId

instance : ToString ReplyId where
  toString id := toString id.toNat

end SeLe4n.ReplyId

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.CPtr

end SeLe4n.Testing

namespace SeLe4n.CPtr

instance : ToString CPtr where
  toString ptr := toString ptr.toNat

end SeLe4n.CPtr

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.Slot

end SeLe4n.Testing

namespace SeLe4n.Slot

instance : ToString Slot where
  toString slot := toString slot.toNat

end SeLe4n.Slot

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.Badge

end SeLe4n.Testing

namespace SeLe4n.Badge

instance : ToString Badge where
  toString badge := toString badge.toNat

end SeLe4n.Badge

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.ASID

end SeLe4n.Testing

namespace SeLe4n.ASID

instance : ToString ASID where
  toString asid := toString asid.toNat

end SeLe4n.ASID

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.VAddr

end SeLe4n.Testing

namespace SeLe4n.VAddr

instance : ToString VAddr where
  toString addr := toString addr.toNat

end SeLe4n.VAddr

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.PAddr

end SeLe4n.Testing

namespace SeLe4n.PAddr

instance : ToString PAddr where
  toString addr := toString addr.toNat

end SeLe4n.PAddr

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.ObjectKind

deriving instance Repr for SeLe4n.KindedObjId

deriving instance Repr for SeLe4n.Kernel.Architecture.BarrierKind

deriving instance Repr for SeLe4n.Kernel.Concurrency.SharingDomain

deriving instance Repr for SeLe4n.RegName

end SeLe4n.Testing

namespace SeLe4n.RegName

instance : ToString RegName where
  toString r := toString r.toNat

end SeLe4n.RegName

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.RegValue

end SeLe4n.Testing

namespace SeLe4n.RegValue

instance : ToString RegValue where
  toString r := toString r.toNat

end SeLe4n.RegValue

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.MemoryKind

deriving instance Repr for SeLe4n.MemoryRegion

end SeLe4n.Testing

namespace SeLe4n

/-- `RegisterFile`'s trace form: the program counter and stack pointer, as the
trace harness has always printed it. -/
instance : Repr RegisterFile where
  reprPrec rf _ := s!"RegisterFile(pc={rf.pc.toNat}, sp={rf.sp.toNat})"

end SeLe4n

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.SystemRegisterFile

deriving instance Repr for SeLe4n.FpContext

deriving instance Repr for SeLe4n.InterruptLineSet

deriving instance Repr for SeLe4n.SystemRegisterIndex

deriving instance Repr for SeLe4n.MachineConfig

deriving instance Repr for SeLe4n.SyscallRegisterLayout

deriving instance Repr for SeLe4n.Model.LookupFault

deriving instance Repr for SeLe4n.Model.KernelError

deriving instance Repr for SeLe4n.Model.Fault

deriving instance Repr for SeLe4n.Model.FaultContext

deriving instance Repr for SeLe4n.Model.FaultRegisterWindow

deriving instance Repr for SeLe4n.Model.ThreadFault

deriving instance Repr for SeLe4n.Model.ThreadFaultWords

deriving instance Repr for SeLe4n.Kernel.Budget

deriving instance Repr for SeLe4n.Kernel.Period

deriving instance Repr for SeLe4n.Kernel.ReplenishmentEntry

deriving instance Repr for SeLe4n.Kernel.SchedContext

deriving instance Repr for SeLe4n.Kernel.SchedContextBinding

end SeLe4n.Testing

namespace SeLe4n.Kernel.DeclassificationTaint

/-- WS-SM SM9.D.1: the external rendering — the data fields, since the proof
field has no content.  Hand-written for the same reason `DecidableEq` is. -/
instance : Repr DeclassificationTaint where
  reprPrec T _ := Std.Format.text s!"taint(saturated := {T.saturated}, tags := {T.tags})"

end SeLe4n.Kernel.DeclassificationTaint

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.Kernel.TaintWords

deriving instance Repr for SeLe4n.Model.AccessRight

end SeLe4n.Testing

namespace SeLe4n.Model.AccessRightSet

instance _root_.SeLe4n.Model.instReprAccessRightSet : Repr AccessRightSet where
  reprPrec s _ := "{ word := " ++ repr s.word ++ " }"

instance : ToString AccessRightSet where
  toString s := toString (s.toList.map reprStr)

end SeLe4n.Model.AccessRightSet

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.Model.CapTarget

deriving instance Repr for SeLe4n.Model.SlotRef

deriving instance Repr for SeLe4n.Model.FrameMapping

end SeLe4n.Testing

namespace SeLe4n.Model

instance : Repr Capability := ⟨fun c _ =>
  "{ target := " ++ repr c.target ++ ", rights := " ++ repr c.rights ++ ", badge := " ++
    repr c.badgeWord ++ ", badged := " ++ repr c.badged ++ ", asid := " ++ repr c.mapAsid ++
    ", vaddr := " ++ repr c.mapVaddr ++ ", epoch := " ++ repr c.mapEpoch ++ ", mapped := " ++
    repr c.mapped ++ ", freeIndex := " ++ repr c.freeIndexWord ++ ", guard := " ++
    repr c.cnodeGuard ++ ", guardSize := " ++ repr c.cnodeGuardSize ++ " }"⟩

end SeLe4n.Model

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.Model.TransferCap

deriving instance Repr for SeLe4n.Model.IpcMessage

deriving instance Repr for SeLe4n.Model.IpcTimeoutResult

deriving instance Repr for SeLe4n.Model.ThreadIpcState

deriving instance Repr for SeLe4n.Model.ThreadState

deriving instance Repr for SeLe4n.Model.QueuePPrev

deriving instance Repr for SeLe4n.Model.QueuePPrevTag

deriving instance Repr for SeLe4n.Model.IntrusiveQueue

deriving instance Repr for SeLe4n.Model.Endpoint

deriving instance Repr for SeLe4n.Model.NotificationState

deriving instance Repr for SeLe4n.Model.Notification

deriving instance Repr for SeLe4n.Model.UntypedObject

deriving instance Repr for SeLe4n.Model.SyscallId

end SeLe4n.Testing

namespace SeLe4n.Model.SyscallId

instance : ToString SyscallId where
  toString
    | .send            => "send"
    | .receive         => "receive"
    | .call            => "call"
    | .reply           => "reply"
    | .cspaceMint      => "cspaceMint"
    | .cspaceCopy      => "cspaceCopy"
    | .cspaceMove      => "cspaceMove"
    | .cspaceDelete    => "cspaceDelete"
    | .vspaceMap       => "vspaceMap"
    | .vspaceUnmap     => "vspaceUnmap"
    | .notificationSignal => "notificationSignal"
    | .notificationWait   => "notificationWait"
    | .replyRecv          => "replyRecv"
    | .schedContextConfigure => "schedContextConfigure"
    | .schedContextBind      => "schedContextBind"
    | .schedContextUnbind    => "schedContextUnbind"
    | .tcbSuspend            => "tcbSuspend"
    | .tcbResume             => "tcbResume"
    | .tcbSetPriority        => "tcbSetPriority"
    | .tcbSetMCPriority      => "tcbSetMCPriority"
    | .tcbSetIPCBuffer       => "tcbSetIPCBuffer"
    | .tcbSetAffinity        => "tcbSetAffinity"
    | .tcbBindNotification   => "tcbBindNotification"
    | .tcbUnbindNotification => "tcbUnbindNotification"
    | .mintReplyCap          => "mintReplyCap"
    | .vspaceUnifyInstruction => "vspaceUnifyInstruction"
    | .declassify            => "declassify"
    | .auditRead             => "auditRead"
    | .auditDrain            => "auditDrain"
    | .declassifySignal      => "declassifySignal"
    | .cspaceRevoke          => "cspaceRevoke"
    | .untypedRetype         => "untypedRetype"
    | .tcbSetSpace           => "tcbSetSpace"
    | .pageTableMap          => "pageTableMap"
    | .pageTableUnmap        => "pageTableUnmap"
    | .yield                 => "yield"
    | .schedContextConsumed  => "schedContextConsumed"
    | .schedContextYieldTo   => "schedContextYieldTo"
    | .irqHandlerAck         => "irqHandlerAck"
    | .irqControlGet         => "irqControlGet"
    | .irqHandlerSetNotification => "irqHandlerSetNotification"
    | .irqHandlerClear       => "irqHandlerClear"
    | .schedContextUnbindObject => "schedContextUnbindObject"
    | .asidPoolAssign        => "asidPoolAssign"
    | .asidControlMakePool   => "asidControlMakePool"

end SeLe4n.Model.SyscallId

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.Model.Syscall

deriving instance Repr for SeLe4n.Model.MessageInfo

end SeLe4n.Testing

namespace SeLe4n.Model.MessageInfo

instance : ToString MessageInfo where
  toString mi :=
    s!"MessageInfo(len={mi.length}, caps={mi.extraCaps}, unwrapped={mi.capsUnwrapped}, label={mi.label})"

end SeLe4n.Model.MessageInfo

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.Model.SyscallDecodeResult

deriving instance Repr for SeLe4n.Kernel.Reply

deriving instance Repr for SeLe4n.Model.PagePermissions

deriving instance Repr for SeLe4n.Model.FrameObject

deriving instance Repr for SeLe4n.Model.DerivationOp

deriving instance Repr for SeLe4n.Model.CapDerivationEdge

deriving instance Repr for SeLe4n.Model.KernelObjectType

open SeLe4n.Model

instance : Repr TableEntries := ⟨fun t n => reprPrec t.bytes.size n⟩

instance : Repr WordArray := ⟨fun a _ => repr a.bytes.toList⟩

instance {n : Nat} : Repr (WordVec n) := ⟨fun v _ => repr v.arr⟩

instance {n : Nat} : Repr (CapArray n) := ⟨fun a _ => repr a.view⟩

/-- A proof-only field has no runtime value to show. -/
instance {α : Type u} : Repr (SeLe4n.Erased α) := ⟨fun _ _ => "proof-only"⟩

deriving instance Repr for TCB

deriving instance Repr for CNode

deriving instance Repr for AsidPool

deriving instance Repr for VSpaceRoot

deriving instance Repr for PageTableObject

deriving instance Repr for KernelObject

deriving instance Repr for SeLe4n.Model.LinkField

end SeLe4n.Testing

namespace SeLe4n.Kernel.RunQueue

instance : Repr RunQueue where reprPrec rq _ := repr rq.toList

end SeLe4n.Kernel.RunQueue

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.Kernel.ReplenishQueue

deriving instance Repr for SeLe4n.Kernel.Architecture.TlbInvalidation

deriving instance Repr for SeLe4n.Kernel.Architecture.TlbShootdownDescriptor

deriving instance Repr for SeLe4n.Kernel.Architecture.ShootdownRoundLockId

deriving instance Repr for SeLe4n.Kernel.Architecture.ShootdownQueueLockId

deriving instance Repr for SeLe4n.Kernel.Architecture.ICacheInvalidation

deriving instance Repr for SeLe4n.Kernel.Architecture.PhysicalWrite

end SeLe4n.Testing

namespace SeLe4n.Kernel.SecurityDomain

instance : Repr SecurityDomain where
  reprPrec d _ := "{ id := " ++ repr d.id ++ " }"

instance : ToString SecurityDomain where
  toString d := s!"domain({d.id})"

end SeLe4n.Kernel.SecurityDomain

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.Kernel.DeclassificationBasis

deriving instance Repr for SeLe4n.Kernel.RenderedDeclassificationBasis

deriving instance Repr for SeLe4n.Kernel.DeclassificationActor

deriving instance Repr for SeLe4n.Kernel.DeclassificationEvent

deriving instance Repr for SeLe4n.Kernel.RefusalSlot

deriving instance Repr for SeLe4n.Kernel.RefusalLedger

deriving instance Repr for SeLe4n.Kernel.RefusalSeamClass

end SeLe4n.Testing

namespace SeLe4n.Model.and

/-- S2-A: Low-priority blanket `ToString` from `Repr`. Enables standard
string interpolation (`s!"{x}"`) for all types with `Repr` instances.
Explicit `ToString` instances take precedence due to priority 10. -/
instance (priority := 10) instToStringOfReprFallback [Repr α] : ToString α where
  toString := reprStr

end SeLe4n.Model.and

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.Model.DomainScheduleEntry

deriving instance Repr for SeLe4n.Model.TlbEntry

deriving instance Repr for SeLe4n.Model.ICacheLine

deriving instance Repr for SeLe4n.Kernel.Confidentiality

deriving instance Repr for SeLe4n.Kernel.Integrity

deriving instance Repr for SeLe4n.Kernel.SecurityLabel

deriving instance Repr for SeLe4n.Kernel.Architecture.PageTableLevel

deriving instance Repr for SeLe4n.Kernel.Architecture.Shareability

deriving instance Repr for SeLe4n.Kernel.Architecture.AccessPermission

deriving instance Repr for SeLe4n.Kernel.Architecture.PageAttributes

deriving instance Repr for SeLe4n.Kernel.Architecture.PageTableDescriptor

deriving instance Repr for SeLe4n.Kernel.Architecture.IpcBufferRead.IpcBufferReadError

deriving instance Repr for SeLe4n.Kernel.Architecture.ReturnShape

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallReturnFrame

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallOutcome

deriving instance Repr for SeLe4n.Kernel.Architecture.FaultRestartFrame

deriving instance Repr for SeLe4n.Kernel.CapDataKind

deriving instance Repr for SeLe4n.Kernel.Architecture.CacheLineState

deriving instance Repr for SeLe4n.Kernel.Architecture.CacheBarrierKind

deriving instance Repr for SeLe4n.Kernel.Architecture.CacheBarrierSequence

deriving instance Repr for SeLe4n.Kernel.Concurrency.SgiKind

deriving instance Repr for SeLe4n.Kernel.Architecture.DCacheMaintenance

deriving instance Repr for SeLe4n.Kernel.Architecture.KernelCodeWriteSite

deriving instance Repr for SeLe4n.Kernel.Architecture.CoherentAgent

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.CNodeOpArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.CSpaceCopyArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.CSpaceMintArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.MintReplyCapArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.CSpaceDeleteArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.UntypedRetypeArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.VSpaceMapArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.PageMapArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.VSpaceUnifyInstructionArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.NotificationWaitArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.SchedContextConfigureArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.SchedContextBindArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.SchedContextUnbindArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.TcbBindNotificationArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.TcbUnbindNotificationArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.IrqControlGetArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.AsidControlMakePoolArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.IrqHandlerSetNotificationArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.SuspendArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.ResumeArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.SetPriorityArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.SetMCPriorityArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.SetIPCBufferArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.SetAffinityArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.AuditReadArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.AuditDrainArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.SetSpaceArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SyscallArgDecode.PageTableMapArgs

deriving instance Repr for SeLe4n.Kernel.Architecture.SynchronousExceptionClass

deriving instance Repr for SeLe4n.Kernel.Architecture.ExceptionContext

deriving instance Repr for SeLe4n.Kernel.Architecture.FaultReplyOutcome

deriving instance Repr for SeLe4n.Model.CapType

deriving instance Repr for SeLe4n.Kernel.CancelledMiddleCallerPolicy

deriving instance Repr for SeLe4n.Kernel.CarveRequest

deriving instance Repr for SeLe4n.Kernel.Architecture.ArchAssumption

deriving instance Repr for SeLe4n.Kernel.Architecture.AdapterErrorKind

deriving instance Repr for SeLe4n.Kernel.Liveness.ThreadExitReason

deriving instance Repr for SeLe4n.Kernel.Liveness.DeploymentSchedulingConfig

deriving instance Repr for SeLe4n.Kernel.StateField

deriving instance Repr for SeLe4n.Kernel.Concurrency.MemoryOrder

deriving instance Repr for SeLe4n.Kernel.Concurrency.AtomicLocation

deriving instance Repr for SeLe4n.Kernel.Concurrency.MemoryEvent

deriving instance Repr for SeLe4n.Kernel.Concurrency.MemoryTrace

deriving instance Repr for SeLe4n.Kernel.Concurrency.AccessMode

deriving instance Repr for SeLe4n.Kernel.Concurrency.RwLockState

deriving instance Repr for SeLe4n.Kernel.Concurrency.RwLockOp

deriving instance Repr for SeLe4n.Kernel.Concurrency.ConcreteRwLockOp

deriving instance Repr for SeLe4n.Kernel.Concurrency.LockKind

deriving instance Repr for SeLe4n.Kernel.Concurrency.LockId

deriving instance Repr for SeLe4n.Kernel.Concurrency.LockKey

end SeLe4n.Testing

namespace SeLe4n.Kernel.Concurrency.LockSet

instance : Repr LockSet where
  reprPrec s n := reprPrec s.pairs n

end SeLe4n.Kernel.Concurrency.LockSet

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.Kernel.SuspendDonationCancelMembers

deriving instance Repr for SeLe4n.Kernel.FaultHandlerTarget

deriving instance Repr for SeLe4n.Kernel.FaultDisposition

deriving instance Repr for SeLe4n.Kernel.EnforcementClass

deriving instance Repr for SeLe4n.Kernel.FaultDeliveryResult

deriving instance Repr for SeLe4n.Kernel.IfObserver

deriving instance Repr for SeLe4n.Kernel.KernelOperation

deriving instance Repr for SeLe4n.Kernel.ReadableStructure

deriving instance Repr for SeLe4n.Kernel.AuditReadField

deriving instance Repr for SeLe4n.Kernel.RefusalReadField

deriving instance Repr for SeLe4n.Kernel.DeclassifiedHopAuthorization

deriving instance Repr for SeLe4n.Kernel.DeclassifiedHopRecord

deriving instance Repr for SeLe4n.Kernel.ContentFlowClass

deriving instance Repr for SeLe4n.Kernel.TaintFlowEdge

deriving instance Repr for SeLe4n.Kernel.TaintPlan

deriving instance Repr for SeLe4n.Kernel.SignalDelivery

deriving instance Repr for SeLe4n.Kernel.SyscallGate

end SeLe4n.Testing

namespace SeLe4n.Kernel.RadixTree

instance : Repr CNodeRadix where
  reprPrec r _ :=
    f!"CNodeRadix(radix={r.radixWidth}, slots={r.slots.size})"

end SeLe4n.Kernel.RadixTree

namespace SeLe4n.Model

/-- `Repr FrozenVSpaceRoot`: the ASID and the table page (its entries are 8 KiB
of words, and the ghost views have no runtime value to show). -/
instance : Repr FrozenVSpaceRoot where
  reprPrec v _ :=
    s!"⟨asid := {reprStr v.asid}, tableBase := {reprStr v.tableBase}⟩"

end SeLe4n.Model

namespace SeLe4n.Testing

deriving instance Repr for SeLe4n.Platform.Boot.RequiredMmioWindow

deriving instance Repr for SeLe4n.Platform.DeviceTreeParseError

deriving instance Repr for SeLe4n.Platform.DeviceEntry

deriving instance Repr for SeLe4n.Platform.InterruptControllerInfo

deriving instance Repr for SeLe4n.Platform.DeviceTree

deriving instance Repr for SeLe4n.Platform.FdtHeader

deriving instance Repr for SeLe4n.Platform.FdtMemoryRegion

deriving instance Repr for SeLe4n.Platform.FdtRangeEntry

deriving instance Repr for SeLe4n.Platform.RPi5.BCM2712Config

deriving instance Repr for SeLe4n.Platform.RPi5.MmioReadKind

deriving instance Repr for SeLe4n.Platform.RPi5.MmioWriteKind

deriving instance Repr for SeLe4n.Platform.RPi5.MmioRegionDesc

deriving instance Repr for SeLe4n.Platform.RPi5.BarrierKind

deriving instance Repr for SeLe4n.Platform.RPi5.RPi5Platform

deriving instance Repr for SeLe4n.Platform.FFI.DeviceTreeBootRefusal

deriving instance Repr for SeLe4n.Platform.Sim.SimPlatform

deriving instance Repr for SeLe4n.Platform.Sim.SimRestrictivePlatform

deriving instance Repr for SeLe4n.Platform.Sim.SimSingleCorePlatform

deriving instance Repr for SeLe4n.Platform.QemuVirt.QemuVirtPlatform

deriving instance Repr for SeLe4n.Kernel.Concurrency.PerCoreStatsSnapshot

deriving instance Repr for SeLe4n.Kernel.CoreDispatch.ContextSwitchSite

deriving instance Repr for SeLe4n.Kernel.Architecture.TlbShootdownLockId

deriving instance Repr for SeLe4n.Kernel.FrozenOps.FrozenOpBranch

end SeLe4n.Testing
