# WS-VZ — Hypervisor support: the kernel side of Odo

> **Workstream**: WS-VZ (the kernel support the Odo virtual machine monitor
> needs). Not WS-HV: the identifier-naming gate derives its families from the
> workstream registry, and an `HV` family would claim the proof hypotheses
> named `hv0` and `hv1` in seven existing modules.
> **Status**: **IN PROGRESS** — registered at `v0.37.77`. VZ1.1 landed at
> `v0.37.195`; VZ1.2's pin is met (F12).
> **Queue**: a track of its own beside WS-PK, WS-CB, WS-UR and WS-ET (the
> owner's card, 2026-12-29), replacing the end of the queue (2026-11-30, a
> card of 2026-12-01). Three consequences, decided on that card: VZ1 lands
> inside the kernel's hardware layer rewrite, the Lean layer that replaces
> the Rust HAL behind architecture, interrupt-controller, timer and board
> interfaces (§4); WS-ET's time bound covers the entries this plan adds in
> its own pass rather than before their first dispatch; and the labels of
> VZ2 are appended before WS-SX closes. The kernel-wide windows (32-bit
> object ids, then the core count, then the hardware interfaces, then the
> unit file layout) run in that order and this plan's rows keep clear of
> them (§4). WS-SX SX74.1, SX77.1 and SX77.2 (Odo X13, X16, X17) move to the
> front of WS-SX, since Odo's initialiser needs them before any guest.
> **Baseline**: `v0.37.75` (`e7aa16e`). Every `file:line` below was re-read
> against it, except those of VZ2.4, VZ7.2, VZ7.3 and VZ8 (the SMMU phase,
> added at `v0.37.228`), which were read at `v0.37.227` (`4680693b`), F16–F21.
> **Source**: Odo's WS-VM plan, `docs/planning/ODO_VMM_WORKSTREAM_PLAN.md` in
> `swva-technologies/odo`: its phases VM5–VM9, its kernel rows VM19.2–VM19.4, its
> needs X1, X2, X3 and X6, its facts F1–F4, F7, F8, its decisions and its
> theorems T1 and T2. §7 maps every row here to the Odo row it implements.
> **Rows**: VZ1.1–VZ10.4, 128 rows in ten phases, numbered in the order they
> are implemented. A row consumes only lower-numbered rows; its *Needs* cell
> names those it consumes beyond the row above it. No two rows run in
> parallel, with stated exceptions (VZ1.1, VZ8.1, VZ8.2; §4).
> **Decisions**: D1–D12 are the owner's (2026-11-30; D5 amended by the owner on
> 2026-12-23), D13–D17 the owner's for the SMMU phase (2026-12-28; D15 amended by the
> owner on 2026-12-29), and none is
> reopened by any row. P1–P11 are this plan's choices inside them; each says what an
> overrule would move.
> **Axioms and `sorry`**: none. Hardware behaviour a proof rests on is a
> named field of a platform boundary contract, never an `axiom`.

## 1. The problem

seLe4n has no virtualisation. The Raspberry Pi 5's firmware enters the kernel
at EL2, and the kernel's first act is to leave it (F1). Odo runs unmodified
arm64 guests on seLe4n, and only the kernel can give it a second translation
stage, a virtual CPU, the switch between a guest and a native thread, the
virtual interrupt interface and the delivery of a guest's exits. This
workstream adds exactly that surface, under every standing rule of the
kernel: a kernel entry allocates nothing, every transition is a deterministic
executable function with explicit refusals, Operations and Invariant stay
split, and every invariant joins `proofLayerInvariantBundle` with a
non-interference theorem for every new step.

Everything a guest can talk to at length (the interrupt distributor, device
models, the firmware interface) stays in Odo, in user space, with no more
authority than its capabilities.

## 2. Facts the rows rest on

Each fact is stated once and cited by its number. Where the tree differs from
Odo's plan, the tree is right and the difference is named.

- **F1. The boot leaves EL2.** `.L_enter_el1` (`rust/sele4n-hal/src/boot.S:518-556`)
  masks interrupts, writes `HCR_EL2 := RW` alone (`:524-528`), sets up EL2 for a
  non-virtualised EL1 (`CPTR_EL2 = 0x33FF`, `CNTHCTL_EL2 = 0x3`,
  `CNTVOFF_EL2 = 0`, `MDCR_EL2`) and returns at EL1h, reporting the entry
  level in `x9` (`:461-469`). `build.rs` pins that sequence item for item and
  refuses a write to any EL2 register anywhere else (`scan_el1_entry`,
  `rust/sele4n-hal/build.rs:11695`).
- **F2. The exception model has two levels and no reader.** `ExceptionLevel`
  (`SeLe4n/Kernel/Architecture/ExceptionModel.lean:192`, Odo cites `:190`) is
  `el0 | el1`, and no declaration reads it. Odo's `exceptionLevelFromSpsr` no
  longer exists: only a stale audit note names it
  (`SeLe4n/Kernel/Architecture/InterruptDispatch.lean:442`). What keeps a
  native thread out of EL1 today is a HAL fact with no model counterpart: a
  user resume's saved program status is masked to its condition flags, so the
  `eret` lands at EL0t (`sanitise_user_spsr`, `rust/sele4n-hal/src/trap.rs:373`;
  the model keeps PSTATE out of a handler's reach, `:810`).
- **F3. Objects, locks and the conformance table.** `KernelObject` has ten
  kinds (`SeLe4n/Model/Object/Structures.lean:3826-3839`; the type tags at
  `:3858`). The lock hierarchy is `LockKind`, levels 0–11, `tcb` at 3 and
  `vspaceRoot` at 8 (`SeLe4n/Kernel/Concurrency/Locks/Kind.lean:78-90`). The
  seL4 conformance table records no VCPU capability
  (`SeLe4n/Testing/Sel4ConformanceTable.lean:128`) and records seLe4n's own
  operations as `.modelOnly` rows (`:113`, `:435-440`).
- **F4. The ABI.** Invocation labels are `OperationId.label?`
  (`SeLe4n/Model/Object/Types.lean:5535`): seL4's generated numbers for
  aarch64 with MCS and SMP and without the hypervisor option, then seLe4n's own
  from 57. The last label today is 66 (`tcbSetAffinity`); Odo says "57 and
  up", which is where seLe4n's own begin, not where the next one goes. The
  Rust mirror is `rust/sele4n-types/src/syscall.rs:266`. Fault tags follow the
  MCS layout: `VMFault` is 6, and 7, 8 and 9 are seL4's `VGICMaintenance`,
  `VCPUFault` and `VPPIEvent` (`SeLe4n/Kernel/Architecture/Fault.lean:341-352`).
- **F5. Translation and memory.** The native walk is four levels from L0
  (`pageTableWalk`, `SeLe4n/Kernel/Architecture/PageTable.lean:456`) over the
  descriptor model at `:125-251`. A frame has one size, a base, `isDevice`
  and its mapping epoch (`FrameObject`; its sticky write-or-execute mode,
  WS-SX SX43, was removed at `v@@VERSION@@`). A RAM frame
  maps only cacheable (`frameMappingAdmissible`, `SeLe4n/Kernel/API.lean:4293`);
  a device untyped backs no kernel object (`UntypedObject.isDevice`,
  `SeLe4n/Model/Object/Types.lean:4638`). Mapping records are held to the
  tables by `liveMappingsRecorded` (`SeLe4n/Model/MappingRecords.lean:108`);
  table writes go through the physical-write ledger
  (`SeLe4n/Kernel/Architecture/PhysicalWrite.lean:60`). TLB coherence is
  `tlbConsistent` (`SeLe4n/Kernel/Architecture/TlbModel.lean:70`), carried
  across cores by `tlbShootdownBroadcast` and its ASID form
  (`TlbShootdownProtocol.lean:514`, `:1537`); every TLB operation the HAL
  issues is an `…E1` form (`rust/sele4n-hal/src/tlb.rs:202-374`). ASIDs come
  from seL4's two-level pools (`SeLe4n/Model/AsidPoolTable.lean`; the
  `AsidManager` bump allocator was retired at v0.37.111).
- **F6. Interrupts and time.** The timer's interrupt number is written twice,
  30 in Lean (`timerInterruptId`, `InterruptDispatch.lean:60`) and 30 in the
  HAL (`TIMER_PPI_ID`, `rust/sele4n-hal/src/gic.rs:102`). The GIC driver
  knows the distributor and the CPU interface only (`gic.rs:6-33`). An
  interrupt line's handler capability lives in its node's slot (`irqNodeAddr`,
  `SeLe4n/Model/State.lean:1273`). The counter offset is written 0 at boot
  (`boot.S:534`); the hardware partition plan closes the machine-timer channel
  with a per-domain offset (`HARDWARE_PARTITION_ISOLATION_PLAN.md:49`), and
  with `E2H` and `TGE` both set the offset does not apply to native EL0, so
  that closure is available to guests only.
- **F7. The PSCI conduit.** `select_conduit` picks `smc` or `hvc` from the
  entry level (`rust/sele4n-hal/src/psci.rs:74`, `:248`), and an EL2 entry
  already uses `smc`. The registered row that remains is the **EL1** entry's
  inferred conduit, owned by WS-BP BP8 (`docs/REGISTERED_DEBT.md:158`). Odo's
  VM5.6 would close it; it cannot, because an EL2-resident kernel never takes
  the EL1 path's decision.
- **F8. FP/SIMD.** The lazy switch is `fpAccessOnCore`
  (`SeLe4n/Kernel/Architecture/FpContext.lean:143`), with the HAL's buffers in
  `rust/sele4n-hal/src/fp_context.rs`; at EL1 the trap is `CPACR_EL1`'s, and
  `CPTR_EL2.TFP` is 0 (`boot.S:485-492`).
- **F9. The Lean runtime.** The kernel links Lean compiled to C with a Rust
  runtime that was a module of the HAL crate
  (`rust/sele4n-hal/src/lean_runtime/`). Odo's monitor cores link the same way
  (Odo F8, D2), and need it as a crate (Odo X6). *VZ1.1 landed at
  `v0.37.195`: it is the crate `sele4n-lean-runtime`
  (`rust/sele4n-lean-runtime/src/`).*
- **F10. Boundary contracts.** Hardware facts the proofs use are fields of
  `RuntimeBoundaryContract` and `InterruptBoundaryContract`
  (`SeLe4n/Kernel/Architecture/Assumptions.lean:75`, `:86-92`).
- **F11. The bundle and the flow proofs.** `proofLayerInvariantBundle` has 23
  conjuncts (`SeLe4n/Kernel/Architecture/Invariant.lean:214-237`); every step
  is a `NonInterferenceStep` constructor
  (`SeLe4n/Kernel/InformationFlow/Invariant/Composition.lean:36`); the
  enforcement boundary's size is a proved count
  (`SeLe4n/Kernel/InformationFlow/Enforcement/Soundness.lean:501`).
- **F12. Gates.** The heap gate is the exerciser driver
  `heap-allocations-per-syscall` (`scripts/qemu_exerciser_lib.sh:37`), with
  each carve's cell pin in `carve_cells` (`:287`). The QEMU lanes already boot
  `virt` at EL1 and at EL2 (`scripts/test_qemu.sh:305`,
  `scripts/qemu_boot_lib.sh:74`). seLe4n pins rpi5_machine at `3f8ea1d`
  (`scripts/setup_rpi5_machine.sh:42`, moved at `v0.38.27`, past `6c97138`), which carries
  the EL2 suite of Odo VM4.1–VM4.6 (`tests/guest/suite/stage2.c`, `vgic.c`,
  `traps.c`, `vhe.c`, `timer.c`) and the virtual-interface fix of `1d0ec36`.
  `vhe.c` runs code written for EL1 at EL2 under the host extensions by
  EL1's register names, `tlbi vmalle1` included: the property §4 builds on.
- **F13. User programs.** The eight Tier-4 gates that need a user program
  close with SM10's root task, "a user-level driver program the image links"
  (`docs/REGISTERED_DEBT.md:180`). Nothing loads separately built programs,
  which Odo's X2 needs.
- **F14. The board** (rpi5_machine `docs/hardware/bcm2712.md:15-28`, Odo F4).
  Four Cortex-A76 cores: host extensions, 16-bit VMIDs, 40-bit physical
  addresses, no nested virtualisation, no fine-grained traps. A GIC-400 with
  the virtualisation extensions: maintenance on INTID 25, the EL2 physical
  timer on 26, the EL1 virtual timer on 27, the EL2 virtual timer unconnected.
  The list-register count is `GICH_VTR.ListRegs + 1`, four on a GIC-400.

- **F15. 4 KiB frames cap guest memory.** Every frame is a kernel object, and
  at most `maxObjects` = 65,536 exist (`SeLe4n/Model/State.lean:2695`, read at
  `v0.37.177`). All the 4 KiB frames that can exist cover 256 MiB, less what
  every other object takes, so all guests together stay below that. A guest
  with 1 GiB of RAM would need 262,144 frames; at 2 MiB it needs 512.

The facts below, F16–F21, were read for VZ8 (the SMMU phase) and VZ2.4
against `v0.37.227` (`4680693b`), odo-drive `8a55946` and Arm's standard
IHI 0070 issue H.a (dated 2026-03-06, the issue served on 2026-12-28).

- **F16. The model has no DMA.** `CoherentAgent` has one constructor, `core`
  (`SeLe4n/Kernel/Architecture/PerCoreCacheModel.lean:977`), and
  `modeledCoherentAgents_no_dma_master` (`:995`) is a tripwire whose own
  docstring asks that the agent and its buffer protocol be modelled in the
  cut that adds a device. The proof-layer bundle has 22 conjuncts at
  `v0.37.227` (`SeLe4n/Kernel/Architecture/Invariant.lean:214`; F11 counted
  23 at the baseline).
- **F17. The boot withholds what the kernel drives.**
  `MachineConfig.kernelDevices` (`SeLe4n/Machine.lean:2708`) with
  `untypedClearOfKernelDevices` (`SeLe4n/Platform/Boot.lean:1305`) hands out
  no untyped over a device the kernel drives. `qemuVirtMmioRegions`
  (`SeLe4n/Platform/QemuVirt/Board.lean:126`) lists the UART and the GIC's two
  windows, and no SMMU; the board's list is `mmioRegions`
  (`SeLe4n/Platform/RPi5/Board.lean:358`). The device tree reader is
  `SeLe4n/Platform/DeviceTree.lean`; it reads no `iommu-map` or `iommus`
  property.
- **F18. Patterns VZ8 reuses.** The shootdown's acknowledgement by
  generation (`SeLe4n/Kernel/Architecture/TlbShootdownWait.lean`;
  `ack_round`, `wait_all_acked_bounded`,
  `rust/sele4n-hal/src/shootdown.rs:344`, `:1019`), whose timeout halts the
  kernel; the preemptible invocations (`invocationPreemptible`,
  `SeLe4n/Kernel/RefusalCarryingInvocation.lean:1333`) and WS-ET's ET4
  contract; the physical-write ledger (`PhysicalWrite`,
  `PhysicalWriteLedger`, `SeLe4n/Kernel/Architecture/PhysicalWrite.lean:60`,
  `:311`), which the ledger-bound work in flight at `v0.37.227` gives a fixed
  1,024-entry buffer; mapping records (`liveMappingsRecorded`,
  `SeLe4n/Model/MappingRecords.lean:125`); the covert-channel registry, CC-1
  to CC-9 (`acceptedCovertChannelsPerCore`,
  `SeLe4n/Kernel/InformationFlow/CovertChannelPerCore.lean:697`, count pinned
  at `:716`); lock levels 0–11 (`LockKind`,
  `SeLe4n/Kernel/Concurrency/Locks/Kind.lean:78`).
- **F19. odo-drive** (`swva-technologies/odo-drive`, MIT, Lean 4.37.1) at
  `8a559465801dc295912d753208685929b7e30a4e`, version 0.1.19, still the head
  of its `main` on 2026-12-28. The library `OdoDrive` imports only Lean core
  and itself. Its SMMU model is two files: `Hardware/Bus/Spec.lean` (195
  lines: spans, traces, `Hardware`, what a device can touch) and
  `Hardware/Smmu/Spec.lean` (267 lines: registers, `Settled`, `Hasty`,
  `Held`, `Streams`, `Walk`, `Off`, `Reaches`). It is stated over a **trace**
  of a driver's register and memory actions, not over a machine state, and it
  describes a linear stream table, stage 2 only, a command queue of four
  places and three commands (`CMD_CFGI_ALL`, `CMD_TLBI_NSNH_ALL`,
  `CMD_SYNC`); any other command or setting makes every place reachable
  (`Strange`, `Walk.order`). `close` (`Smmu/Closing/Spec.lean`) sets
  `GBPA.ABORT` through `GBPA.Update`, then `CR0` to 0, then `IRQ_CTRL` to 0,
  each only once the previous change is acknowledged, and brings no memory
  back. The driver maps each device's two ranges to themselves (device
  address = physical address), serves 16 devices one request at a time, and
  polls with a clock. seLe4n has no Lake package (`lake-manifest.json`,
  `"packages": []`) and WS-VZ's D12 adds none.
- **F20. What Arm's standard says** (IHI 0070 H.a; section numbers are that
  issue's):
  - *Off is not over* (6.3.9.6): completing `SMMUEN` 1→0 makes **new**
    transactions bypass or abort by `GBPA`; it invalidates no cache, marks
    stalled transactions for termination without waiting for them
    ("software must wait … in an IMPLEMENTATION DEFINED manner"), and
    transactions buffered in the interconnect are outside the SMMU's control.
    With `SMMUEN` 0 and `CMDQEN` 1 the command queue still runs, and a
    maintenance command completed then guarantees its entries are gone, since
    nothing is inserted while `SMMUEN` is 0 (6.3.9.6, 3.11).
  - *What a completed sync says* (3.21.1, 3.21.3): a TLB or configuration
    invalidation, completed by a later `CMD_SYNC`, completes only when **no
    access can become visible to its shareability domain using addresses or
    attributes the configuration observed after the invalidation does not
    describe**; client transactions that used the invalidated entries are
    globally visible by then.
  - *The valid bit is not ordered* (3.21.3.1): fill a structure with `V` 0,
    `DSB`, `CMD_CFGI_*`, `CMD_SYNC`; then set `V`, `DSB`, `CMD_CFGI_*`,
    `CMD_SYNC`.
  - *One change at a time* (6.3.9, 6.3.17): a `CR0` or `IRQ_CTRL` field must
    not be changed again before `CR0ACK` or `IRQ_CTRLACK` shows the last
    change. The other handshakes: `GBPA` (and `GMPAM`, `GBPMPAM`) through
    their `Update` bit; `CR0.VMW` must not change while a VMID invalidation
    may be in progress (6.3.9.1). *Guarded* registers (`STRTAB_BASE`,
    `STRTAB_BASE_CFG`, `CR1`'s attributes; the queue bases behind their
    enables) are written only while their enable is 0: up to SMMUv3.1 a write
    while enabled is CONSTRAINED UNPREDICTABLE and may make the SMMU fetch
    stream table entries from an UNPREDICTABLE address; from SMMUv3.2 it is
    ignored.
  - *Private VMIDs* (`CR2.PTM`, under `IDR0.BTM`): with `PTM` 1 the SMMU is
    **not required** to honour broadcast TLB maintenance; it may still do so.
    So a private pool never relies on a processor's invalidation, and a
    processor's invalidation may still evict SMMU entries: harmless to
    isolation, a timing channel.
  - The SMMU's tables must be wholly in Normal memory (3.21.3). When
    `S_IDR1.SECURE_IMPL` is 1, Secure streams are governed by the Secure
    interface, which the Non-secure kernel cannot reach (6.3.9.6).
  - Invalidating every Non-secure TLB entry takes `CMD_TLBI_EL2_ALL` **and**
    `CMD_TLBI_NSNH_ALL` (3.11); odo-drive's flush issues the second only. That
    is enough only if what firmware left in the `EL2` stream worlds cannot be
    used once `CMD_CFGI_ALL` has completed: VZ8.1 settles it.
  - odo-drive cites "sections 3.11 and 6.3.9.6" for *off is not over* in its
    `docs/SOURCES.md` and "3.21 and 6.3.9.6" in `Hardware/Smmu/Spec.lean:22`.
    The rule is in 6.3.9.6; 3.11 (reset and enable) and 3.21 (structure
    access) each hold part of the context. VZ8.1 corrects the citation.
- **F21. QEMU.** `virt` places the SMMU at `0x0905_0000` (`hw/arm/virt.c`,
  QEMU `master` on 2026-12-28) with PCIe behind it when started with
  `iommu=smmuv3`; its SMMU reports `IDR0.COHACC` 1 and no broadcast TLB
  maintenance, so the non-coherent and `PTM` paths can be tested only
  against a stand-in (VZ8.19). The Raspberry Pi 5 has no SMMU in front of PCIe
  or RP1 (F14, Odo F5): VZ8 gives the first hardware target nothing.

## 3. Decisions

### 3.1 The owner's (2026-11-30)

Each restates the owner's constraint; a row that cites it is written against
it.

- **D1. Exception level.** The kernel stays at EL2 with the host extensions
  (`HCR_EL2.E2H = 1`). Native threads run at EL0 in the EL2&0 regime with
  `TGE = 1`, keeping today's one-stage translation, ASIDs and W^X rules.
  Guests run in the EL1&0 regime under a second stage. Entered at EL1 (QEMU
  `virt` without virtualisation), the kernel runs as today and refuses to
  create hypervisor objects. The first phase moves the kernel to EL2 and
  changes no behaviour; every existing gate is its regression test.
- **D2. Interface.** seLe4n-native, not seL4's ARM VCPU API, designed whole
  in one early row as types only and not dispatched: every operation, label,
  exit tag and message layout, as Lean definitions `sele4n-abi` mirrors, with
  a table comparing each to seL4's nearest operation and saying why it
  differs. New labels come after seLe4n's last, so no label moves; the
  conformance table records them as seLe4n's own.
- **D3. Guest address space.** A new object kind beside `vspaceRoot`,
  sharing the page-table object and the walk code, with its own stage-2
  descriptor encoding, its own identifiers (VMIDs from a fixed pool, no
  rollover) and its own invariants.
- **Since `v@@VERSION@@` the frame has no write-or-execute mode** (the owner
  removed it 2027-01-01, as seL4), so D4's native W^X, P4, F5 and SMMU rule 6
  below, which reuse that mode, must be redesigned before VZ4 and VZ8 start:
  user space keeps native pages W^X now.
- **D4. W^X.** Native per-frame W^X is unchanged. A guest's second stage may
  map RAM read-write-execute. Guest memory is never executable in a native
  address space, and never mapped in two guest spaces unless a shared-region
  capability says so. Device frames map only with device attributes.
- **D5. Guest physical addresses.** 39 bits: a three-level second stage
  starting at level 1, one root table. 4 KiB pages and 2 MiB blocks before the
  first guest runs; 1 GiB blocks later. *Amended by the owner (2026-12-23):*
  2 MiB blocks were to come later too, until F15 was measured.
- **D6. Handled in the kernel without the monitor.** Only: saving, restoring
  and delivering the virtual timer, with a per-VCPU counter offset; blocking a
  VCPU that executes `WFI` until a virtual interrupt is deliverable or a
  per-VCPU deadline passes; refilling list registers from a bounded,
  priority-ordered overflow set in the VCPU; the existing lazy FP/SIMD switch.
  Every other exit goes to the monitor, except the SMCCC calls D11 names.
- **D7. Exit message.** One fault message carries the syndrome, the faulting
  guest physical address and the value of the register the syndrome names.
  The reply may set at most that register and advance the program counter by
  zero or one instruction. *Revised by the owner, 2026-12-27 (Odo's test
  bench, Odo D8):* an `HVC` or `SMC` exit also carries the call's arguments
  `X0`–`X3`, and its reply may set `X0`, where a power call returns its
  result. *Revised by the owner, 2026-12-30:* a call's reply may set any of
  `X0`–`X3`, since the SMC Calling Convention returns up to four values (the
  random number service returns its entropy in `X1`–`X3`); a call exit
  carries the four arguments and no syndrome, its tag saying which
  instruction it was.
- **D8. I/O shortcuts, built up front.** A **doorbell**: a guest space holds a
  fixed-capacity table of guest address ranges, each bound to a notification
  and badge by a capability-checked operation; a guest write to a registered
  range signals the notification and resumes the guest with no exit.
  *Refined, 2026-12-30 (the owner's review of the interface):* an entry is
  an address and an access width, and may also name the value written, so
  the queues of one virtio-mmio device, which share one notify address, each
  have a doorbell of their own (§6.1). A
  **virtual interrupt line capability**: names one VM and one virtual
  interrupt, is minted only by the holder of that VM's VCPUs, and its single
  operation raises or lowers that interrupt and nothing else.
- **D9. Interrupt controller.** GIC-400, list-register count read from
  `GICH_VTR` at boot. Hardware-linked list registers for passthrough
  interrupts. The distributor is emulated in user space.
- **D10. Trap configuration.** The guest values of `HCR_EL2`, `MDCR_EL2`,
  `CPTR_EL2` and `CNTHCTL_EL2` are model constants no operation changes,
  chosen so a guest reaches no debug, performance-monitor,
  implementation-defined or EL2 state. AArch32 guests are refused. *Revised
  by the owner, 2026-12-27 (Odo X12, Odo D22):* one bit is chosen per VM when
  its guest space is created and fixed for the VM's life: `MDCR_EL2.TDE` is
  clear unless the VM is created as debugged, so a guest's own `BRK`,
  watchpoint and single-step exceptions stay in the guest. The debug
  registers stay trapped (`TDA`, `TDOSA`, `TDRA` set explicitly).
- **D11. Speculation.** Branch-predictor hardening on every switch between
  VCPUs of different domains; the SMCCC architecture-workaround calls answered
  in the kernel.
- **D12. Dependencies.** None added: no crate, no tool. *Amended by the owner
  (2026-12-28, D15; restated 2026-12-29):* the Lean library `DmaIsolation` of the
  package `dma-isolation`, pinned, for the SMMU phase.

### 3.2 This plan's choices

Each is made inside the owner's decisions; an overrule moves only the rows it
names.

- **P1. Fault tags after seL4's.** The exit tags are 10 and up. seL4's 7, 8
  and 9 stay reserved with seL4's meaning, so a reader of seL4's tag table is
  never told a different layout under a number seL4 uses. *Moves:* VZ2.2.
- **P2. Each phase joins its invariants to the bundle before its dispatch
  row.** Odo joins them all at VM9.11. A transition that goes live must have
  its invariants in the bundle every kernel entry's theorems already carry,
  so each phase has a bundle row (VZ3.12, VZ4.15, VZ5.12) before it
  dispatches, and VZ6.16 closes the last conjuncts and states T1 and T2.
- **P3. A guest's first instruction runs with its exits.** VCPU binding and
  the resume into a guest go live in VZ5.13, beside the exit entry, not in
  the VCPU phase (Odo VM7.10): a guest that ran before its exits are
  delivered would take an exception the kernel has no answer for. VZ4's gate
  switches VCPU state in and out without running a guest instruction.
- **P4. Guest memory is a frame mode.** "Guest memory" (D4) is a third value
  of the frame's sticky mode beside write and execute (F5): set by the first
  guest mapping, refusing every native executable mapping and every second
  guest space without a shared-region capability, cleared only by a retype.
  The frame's holder issues a shared-region capability with the grant right
  (VZ2.1's guest frame share); it owns the one mapping made through it, and
  deleting it removes that mapping.
  *Moves:* VZ2.1, VZ3.5, VZ3.6.
- **P5. Lock kinds.** `vcpu` sits after `tcb` and `guestSpace` after
  `vspaceRoot` in `LockKind` (F3); a virtual interrupt line capability names
  no object and takes no lock. The relative order of the existing kinds is
  unchanged. *Moves:* VZ3.2, VZ4.1.
- **P6. Fixed capacities.** A guest space holds 32 doorbells and 64 interrupt
  routes; a VCPU's overflow set holds 32 virtual interrupts. Each is a model
  constant whose bounded-work theorem is stated over the constant; raising one
  is a row of its own. *Moves:* VZ2.1, VZ5.5, VZ6.2, VZ6.11.

### 3.3 The owner's, for the SMMU phase (2026-12-28)

Put to the owner on cards after F16–F21 were checked. They govern VZ2.4,
VZ7.2–VZ7.3 as restated, and VZ8.

- **D13. Place.** Kernel ownership of an Arm SMMUv3 is phase VZ8 of this
  workstream, right after VZ7, planned now so that VZ7, still unbuilt, and
  VZ8 share one interface (VZ2.4). It does not jump the queue: the board has
  no SMMU (F21). Until VZ8 lands, a small user program separate from every
  device driver holds the SMMU with odo-drive's driver; VZ8.20 retires it.
- **D14. A device space holds frames mapped one by one,** in stage-2 tables
  that share VZ3.1's descriptor code and VZ3.2's walk, in the format of a
  guest space (D5: 39 bits, three levels, one root table). Each map or unmap
  is a short kernel entry, and a revoke cuts off only the frames it reaches.
  Refined by the owner the same day:
  1. Frames of 4 KiB and 2 MiB (VZ5.17, VZ5.18); a block is never split.
  2. One frame capability owns one device mapping, as for a processor
     mapping, so delete and revoke find it through its mapping record; a
     driver that also maps the frame in its own address space uses a copied
     capability, as in seL4.
  3. The space is an object apart from the streams, with its own VMID (P9)
     (a guest space bound to a group is the exception, §VZ8);
     several groups may bind to one space. It is never the driver's own
     address space either, so a hostile device cannot overwrite its driver's
     code or stack.
  4. A live entry is never changed in place: a map writes only an empty
     entry, and an unmap clears, then flushes; a change of rights is an unmap
     and a map. A map needs no TLB invalidation, since the SMMU caches valid
     translations only (3.21.1). Stream table entries are cached valid or not
     (3.21.3), so a bind still takes F20's two-step order, and with `COHACC`
     0 every table write is cleaned before a device may use it.
  5. One confirmed flush generation covers every unmap recorded before it: a
     completed `CMD_SYNC` covers every command consumed before it, so a large
     revoke pays for few syncs. Each unmap still queues its invalidation (or
     the space takes one `CMD_TLBI_S12_VMALL`), and the queue's size bounds a
     batch before its preemption point.
  6. A frame a device may write is never executable in a native space: a
     device-writable mapping counts as a write mapping in the frame's sticky
     write-or-execute mode (F5, WS-SX SX43).
  7. Each mapping is read-only or read-write, of RAM only (never a device
     frame, so there is no peer-to-peer access through a device space), and
     never of kernel memory. Rules 6 and 7 are a device space's; a guest
     space follows D4 and D17.
- **D15. The SMMU's model is its own pinned Lean package.** *Amended by the
  owner on 2026-12-29 ("its own small package"); it first named odo-drive's
  library.* The hardware description, odo-drive's `Hardware/Bus/Spec.lean`
  and `Hardware/Smmu/Spec.lean` of F19 as extended by VZ8.2, lives in
  `swva-technologies/arm-smmu-model` (package `dma-isolation`, library `DmaIsolation`: the shared, vendor-neutral `DmaIsolation.Bus` and the SMMU's own `DmaIsolation.Arm.SmmuV3`; MIT, Lean core
  only, no code that runs, every fact cited to its section of Arm's standard
  in its `docs/SOURCES.md`). seLe4n requires it alone (no Rust crate) at one
  commit, and odo-drive requires the same one in place of its own copy, so
  both owners of an SMMU rest on one model. The kernel runs only its own
  code: its shutdown is its own (VZ8.6), and odo-drive's `close` and request
  machine stay in odo-drive. This amends D12 for this one library. What the
  kernel needs added to the model is added in the package first. The package
  is for any hardware that limits which memory a device reaches by DMA: one
  shared part and one folder per hardware (today Arm SMMUv3, version 0.2.0),
  so a later kernel port can add, say, the RISC-V IOMMU without touching the
  Arm model.
- **D16. No confirmation is never success.** While no invalidation of a
  translation is confirmed, the memory behind it stays held, for good if need
  be; the SMMU is given no new memory, and the call answers an error.
  Translation is switched off only as F20's handshake rules allow, and never
  counts as the confirmation. The kernel does not halt.
- **D17. Guests own devices from the first version.** A group may be bound
  to a guest space as well as to a device space, and every theorem is stated
  for any device address. The owner left the design to this plan ("the most
  optimal implementation of my choices", 2026-12-28); it is VZ8's
  *Guest-owned devices*, with the alternatives it rejected.

### 3.4 This plan's choices for the SMMU phase

- **P7. An SMMU that will not shut stops the boot.** If the kernel owns an
  SMMU and firmware's last change is never acknowledged, or the closing flush
  is never confirmed, no memory from firmware's time counts as free, so the
  boot halts with a diagnostic before the first user program. No domain
  exists yet, so this halts nothing D16 protects. *Moves:* VZ8.6.
- **P8. The SMMU's optional machinery stays off.** No stall (a fault
  terminates), no event queue, no page requests, no substreams, no
  stage 1, no ATS (`STE.EATS` 0, and `CR0.ATSCHK` set wherever `IDR0.ATS` is
  1), no MSI (`IRQ_CTRL` stays 0; completion is read from `CMDQ_CONS`). Each
  is one debt row (`docs/REGISTERED_DEBT.md`, table C), not a gap.
  *Moves:* VZ8.8, VZ8.17.
- **P9. VMIDs of device spaces are a pool of their own,** apart from guest
  spaces' (VZ3.3), with `CR2.PTM` 1 where `IDR0.BTM` is 1. No proof relies on
  a processor's broadcast invalidation reaching the SMMU, and the eviction it
  may still cause is a registered channel (F20). Device spaces take no ASID,
  so the ASID pools and their delete (WS-SX SX53.4, not on `main` at
  `v0.37.227`) are untouched. *Moves:* VZ8.4, VZ8.14.
- **P10. Lock kinds.** `deviceSpace` after `guestSpace` (P5), and the SMMU's
  command queue as the finest kind, after `replenishQueue`, since every
  operation that writes a device space then issues commands. *Moves:* VZ8.4.
- **P11. Stream groups are boot data.** The kernel does no PCI discovery. The
  deployment states which streams the board cannot tell apart (behind one
  bridge without Access Control Services, or able to reach each other below
  the SMMU) as one group; a group is issued whole and bound to one device
  space. That the stated groups are closed under peer-to-peer reach is a
  named contract field. *Moves:* VZ8.5.

## 4. Schedule, dependencies and what it needs from outside

Phases run in order, rows in order within a phase.

**Placement beside the other work (the owner's card, 2026-12-29).** VZ2 and
VZ3.1 are types and a model with no kernel-wide edit, and start at once.
VZ1.3's model half, VZ1.4, VZ1.6 and VZ1.8 landed together at `v0.38.18`, after
the hardware layer's primitive step; VZ1.3's second half (the level the kernel
runs at, read off `CurrentEL` after the boot sequence, recorded in the installed
boot state, with the install theorems restated; the host-extension bit needs no
record of its own, since the running level is EL2 exactly when the entry was
EL2 and the core has them) landed next at `v0.38.19`, before the entry-and-exit
step, so that the entry is written against a state that records the level it
runs at; VZ1.7 lands with the primitive and shootdown rows it re-reads, and
VZ1.5 and VZ1.9 in the entry-and-exit step, so the one entry is written and
tested at EL2 once;
VZ1.10 follows it (Odo M1). Under the host extensions every native register
name the kernel uses reaches the EL2 register unchanged, so the layer has no
build-time level: the level is VZ1.3's boot fact, read by the boot sequence,
the timer's interrupt number, the PSCI conduit and the retype of a guest
space or VCPU. The interfaces name from the start, and later rows build: a
priority drop separate from deactivation (D9), a virtual half of the
interrupt-controller interface (VZ6), a stage-2 walk start level and
descriptor form (VZ3), VMID-carrying invalidation and a translation context
on the cross-core invalidation (VZ3.9), the guest entry with `_EL12`,
`HCR_EL2` and `VTTBR_EL2` primitives (VZ4.17, VZ5.14), and a per-core word
naming the loaded VCPU. Each later row named "HAL" is written as primitives
and drivers of that layer. VZ3.2 and VZ4.1's object kinds, with VZ2.4's
`deviceSpace`, are added in one change after the 32-bit id window, so the
kernel's matches over object kinds are edited once. VZ3.9 follows the layer's
cross-core invalidation step, VZ4.10 the core-count window. Every new unit is
written in the Spec, Impl, Refinement and Theorems layout. The 2 MiB frames,
reclaim-if-empty and the capacity measurement are VZ5.17–VZ5.24, after the
first guest exit (Odo M2) and before VZ6, which Odo's first Linux guest also
needs (Odo X8).

The stated exceptions to phase order:
**VZ1.1 may land at any time before the workstream opens**, because Odo's
VM2.3 needs it early and it changes no kernel behaviour; its acceptance is
the kernel image's own pins unchanged. **VZ8.1 and VZ8.2 may also land at any
time**: they change only the package of D15 and odo-drive, which the user
program of D13 uses today, so an early comparison with Arm's standard serves
it too.

| Need | From | Consumed by | State at baseline |
|------|------|-------------|-------------------|
| Odo X1: a queue slot and registration | this plan | — | registered here (`docs/REGISTERED_DEBT.md`, `docs/agent_guide/WORKSTREAM_CONTEXT.md`) |
| Odo X2: a root task that starts separately built user programs | SM10 | Odo VM10.8; no HV row | absent (F13); registered as table B debt |
| Odo X3: SMP closure, for guests on more than one core | WS-SM | VZ4.10, VZ6.20 | in flight |
| Odo X6: the Lean runtime as a crate a user program links | VZ1.1 | Odo VM2.3 | landed at `v0.37.195`: the crate `sele4n-lean-runtime` (F9) |
| rpi5_machine's virtualisation fidelity tests (Odo VM4.1–VM4.7) | rpi5_machine | **VZ1.2**, which moves seLe4n's pin (the seLe4n half of Odo VM4.8) | VM4.1–VM4.6 met at the pin `6c97138` (its suite's stage-2, VMID, trap, virtual GIC and host-extension tests, and `1d0ec36`'s virtual-interface fix); VM4.7 needs the board; VM4.1 on `virt` open (Odo's debt register) |
| The SMMU's model, compared with Arm's standard and extended (D15) | `dma-isolation` | VZ8.3 | VZ8.1 and VZ8.2 done in `dma-isolation` 0.1.0 to 0.2.0 (its PRs 1 to 4); odo-drive moves onto it in its own pull request |
| Odo's benchmark profile (Odo VM19.1) | Odo | VZ10.1–VZ10.3 | not started |

What Odo needs from the kernel beyond this plan's rows (Odo's §7; the owner's
list of 2026-12-26). Each is one row, which names the Odo item back:

| Odo item | Kernel row |
|----------|-----------|
| X9: non-interference for the observer's own steps over a whole trace | WS-PK PK4 (`INVARIANT_ACROSS_ENTRIES_PLAN.md`) |
| X10, X14: more than two isolated labels; labels from a manifest | WS-SX SX53.6 and SX53.8 (`SEL4_ABI_FIDELITY_PLAN.md`) |
| X12: guest debug exceptions left in the guest | VZ2.1, VZ4.4 (D10 as revised) |
| X13: a call that sets a thread's registers | WS-SX SX74.1 |
| X16: cleaning a page to the point of coherency; a cleared frame cleaned before a guest gets it | WS-SX SX77.1; WS-UC UC8 |
| X17: a call that describes an untyped and tells an empty slot from a full one | WS-SX SX77.2 |
| X18: uncached RAM for devices that do not snoop the caches | WS-UR (`docs/REGISTERED_DEBT.md`, "Uncached RAM for non-coherent DMA"), after WS-CB and before WS-ET |
| Test bench item 10: an `HVC` exit's arguments and its reply's `X0` (`X0`–`X3` since the owner's revision of 2026-12-30) | VZ2.2 (D7 as revised) |
| Test bench item 11: asking after and withdrawing an injected interrupt | VZ6.3, VZ6.4 |

**Every row's gate runs on `raspi5b` and on `virt` with and without
virtualisation.** On `virt` entered at EL1 the gate checks the refusal: the
retype of a guest space or a VCPU answers `illegalOperation`, and nothing
else changes. Every new kernel entry reads 0 on the heap gate, and every new
carve reads its object's cells on its pin (F12).

## 5. The obligations, and the row that closes each

Each is a named theorem in the row that closes it. A transition goes live
only after the rows that prove it (P2, P3).

| Obligation | Theorem | Row |
|------------|---------|-----|
| VMID uniqueness | `vmidUnique` | VZ3.3 |
| Guest space well-formed; guest memory exclusive (D4, P4); no kernel memory reachable through a guest space | `guestSpaceWellFormed`, `guestMemoryExclusive`, `guestSpaceExcludesKernelMemory` | VZ3.6 |
| Stage-2 descriptor round trip, table, page and block forms | `stage2Descriptor_roundTrip` | VZ3.1, VZ5.18 |
| No capability to a frame that is not wholly cleared | `frameCleared_before_capability` | VZ5.20 |
| TLB coherence with VMID-tagged entries; one guest address and one VMID invalidated across cores | `tlbConsistent` restated; `guestAddressShootdown_coherent`, `vmidShootdown_coherent` | VZ3.8, VZ3.9 |
| VCPU, thread and guest space binding symmetry | `vcpuBindingSymmetric` | VZ4.2 |
| Fixed trap configuration | `guestTrapConfigurationFixed` | VZ4.4 |
| No thread resumed at EL2 or in AArch32, under every register write an invocation or a fault reply can make | `noReturnToHypervisorLevel` | VZ4.6, VZ5.4 |
| The world switch restores what a VCPU observes | `worldSwitch_restores` | VZ4.9 |
| A VCPU loaded on at most one core | `vcpuLoadedOnAtMostOneCore` | VZ4.10 |
| The guest step, confined under the stage-2 contract, with its non-interference theorem | `guestStep_confined`, `guestStep_nonInterference` | VZ5.10, VZ5.11 |
| Doorbell lookup bounded by its capacity | `doorbellLookup_bounded` | VZ5.5 |
| List registers well formed; list-register round trip | `listRegistersWellFormed`, `listRegister_roundTrip` | VZ6.2, VZ6.1 |
| Overflow refill bounded by its capacity | `overflowRefill_bounded` | VZ6.2 |
| Virtual timer liveness | `virtualTimer_delivered` | VZ6.5 |
| A blocked VCPU with a deliverable interrupt is runnable | `waitingVcpu_wakes` | VZ6.7 |
| The hardware link between an IRQ node and its list register | `hardwareLinkAgrees` | VZ6.9 |
| The interrupt line capability changes only its own interrupt in its own VM | `interruptLine_confined` | VZ6.12 |
| Every teardown path (delete, revoke, untyped reset, unbind, suspend) leaves no stale mapping record, binding, doorbell or interrupt link | one preservation theorem per path and record | VZ3.7, VZ5.17, VZ4.3, VZ5.8, VZ6.10 |
| A non-interference theorem for every new step; VCPU and guest-space state carry their domain's label and are erased by projection for other observers | one `NonInterferenceStep` constructor per step | VZ3.10, VZ3.11, VZ5.19, VZ4.13, VZ4.14, VZ5.9, VZ5.11, VZ6.14, VZ6.15 |
| Every hypervisor invariant a conjunct of `proofLayerInvariantBundle`, established by boot, preserved by every step (Odo T1); every step non-interfering (Odo T2) | `hypervisorBundle_preserved`, `hypervisorNonInterference` | VZ6.16 |
| A merge of buddy untypeds never deletes a live object | `reclaimIfEmpty_refuses_live`, `reclaimIfEmpty_resets` | VZ5.22 |
| Every register a guest can reach is switched, trapped or constant | the register-set gate | VZ4.5 |
| A device reaches only memory its device space maps, mapped with capabilities still live; no kernel object, table or queue is reachable by any device; a requester reaches only its own group's space | `deviceSpaceWithinHolderMemory`, `deviceSpaceExcludesKernelMemory`, `deviceGroupReachesOnlyItsSpace` | VZ7.2 (windows), VZ8.11 (SMMU) |
| On every path that takes memory back, the translation unit has confirmed the cut before the bytes can be reused; an SMMU's report that it is off is never enough | `deviceCutOff_before_reuse`, one theorem per path; `smmuFlushPending_holdsMemory` | VZ7.3 (windows), VZ8.7, VZ8.9 (SMMU) |
| The SMMU's registers are withheld from every untyped once the kernel owns it, and the boot shuts it with a confirmed flush before any user program runs | `smmuRegistersWithheld`, `bootSmmuShut` | VZ8.5, VZ8.6 |
| The device step, confined under the SMMU contract, with its non-interference theorem; the DMA tripwire replaced by them | `deviceStep_confined`, `deviceStep_nonInterference` | VZ8.12, VZ8.13 |
| Every hardware fact the SMMU proofs rest on matches Arm's standard, section by section | the table of VZ8.1 | VZ8.1 |
| A partitioned domain runs only on its cores, and its core-private state depends only on its own steps | `domainRunsOnlyOnItsCores`, `partitionedCorePrivateState_isolated` | VZ9.1, VZ9.2 |

## 6. The rows

Columns: **Needs** lists the lower rows a row consumes beyond the one above
it. **Done when** is the acceptance; a theorem it names is stated and proved
in that row. **Size**: **S** a small change, **M** up to about a week. No row
is larger; a row whose first measurement says it is larger is split before
it lands, and the rows after it renumbered.

### VZ1 — The kernel resident at EL2 (no virtualisation)

The kernel moves to EL2 and nothing else changes. No new object, label or
lock.

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VZ1.1 | The Lean runtime (`rust/sele4n-hal/src/lean_runtime/`, F9) becomes a workspace crate the HAL depends on; the allocator and the panic path stay the linking program's, supplied through the crate's interface. Crate name describes what it is (no row ID). May land before the workstream opens (§4). **Landed at `v0.37.195`**: the crate `sele4n-lean-runtime`; its `Platform` trait names the allocator, the diagnostic line and the halt, installed once by `lean_runtime_platform!` (the kernel's in `rust/sele4n-hal/src/lean_platform.rs`); its C entry points compile under its `exports` feature, which `hw_target` turns on | — | the kernel image's survivor and reach pins are unchanged; the cross-build and heap gates read as before; a host test links the crate without the HAL; `THIRD_PARTY_LICENSES.md` unchanged (no dependency) | M |
| VZ1.2 | Move seLe4n's rpi5_machine pin (`scripts/setup_rpi5_machine.sh:42`) to the commit carrying Odo VM4.1–VM4.7. **Met for VM4.1–VM4.6** by the pin `6c97138` (F12), which the pin `3f8ea1d` contains; the pin moves again only if VM4.7, read on the board, changes the model | Odo VM4.1–VM4.7 | every QEMU lane passes on the new pin | S |
| VZ1.3 | Model: `ExceptionLevel` gains `el2`, and the trap entry classifies the level an exception came from (F2); the boot contract records the entry level and whether the host extensions are present; the stale audit note naming a deleted function (`InterruptDispatch.lean:442`) is rewritten to the new model | VZ1.2 | every theorem over the exception model is restated and proved; the trace fixture is unchanged | M |
| VZ1.4 | Boot: entered at EL2 on a core with the host extensions (`ID_AA64MMFR1_EL1.VH`), stay: `HCR_EL2 = RW, E2H, TGE`; `CPTR_EL2` and `CNTHCTL_EL2` in their host-extension layouts; `VBAR_EL2`, `SCTLR_EL2`; secondaries the same. Entered at EL1, or at EL2 without the extensions, the path is today's. `scan_el1_entry` (F1) pins both sequences and still refuses an EL2 write elsewhere, tested by breaking the relation | VZ1.3 | `raspi5b` and `virt,virtualization=on` report EL2 on all four cores; `virt` at EL1 is unchanged | M |
| VZ1.5 | Vectors and trap decode at EL2: the syndrome classes of native EL0 exceptions under `TGE`; the user-resume status mask (F2) lands at EL0t AArch64 in the EL2&0 regime; each redirected register name the HAL uses is a table row with the register it reaches | VZ1.4 | the table is a HAL constant the cross-build gate checks against the disassembly, failing when a row is broken | M |
| VZ1.6 | The timer's interrupt is a boot fact with one owner, read by the Lean platform binding and the HAL: INTID 26 at EL2, 30 at EL1 (F6). The native EL0 counter offset is recorded as not applied under `E2H`/`TGE` (F6) | VZ1.4 | the timer gates pass at both levels; neither side holds a second copy of the number | S |
| VZ1.7 | Translation in the EL2&0 regime: `TCR_EL2`, `TTBR0_EL2`/`TTBR1_EL2`, `MAIR_EL2`, 16-bit ASIDs, every TLB operation the HAL issues (F5) and the shootdown path re-read and re-pinned | VZ1.4 | the TLB and shootdown gates pass at EL2 | M |
| VZ1.8 | The PSCI conduit becomes a boot fact beside the entry level (VZ1.3), and `select_conduit` (F7) reads it; the EL1 entry's registered row stays WS-BP BP8's | VZ1.3, VZ1.4 | secondaries start by the recorded conduit at both levels | S |
| VZ1.9 | FP/SIMD trapping and the lazy switch at EL2 (`CPTR_EL2.FPEN` in the host layout, F8); the speculation barriers (`csdb`, `sb`, `rust/sele4n-hal/src/barriers.rs:178`, `:198`) re-read at EL2 | VZ1.4 | the FP gates and the FP-free object check pass at both levels | S |
| VZ1.10 | Gates: every QEMU lane with the kernel at EL2 on `raspi5b`, and on `virt` with and without virtualisation; every fixture change carries its rationale | VZ1.5–VZ1.9 | Odo milestone M1; the heap gate reads 0 on every entry at both levels | M |
| VZ1.11 | Documentation: specification (the boot section's EL2 path), claim index, deployment and hardware guides, workstream context, debt register | VZ1.10 | the documentation rules' list is satisfied in the same change | S |

### VZ2 — The interface, designed whole (types only, nothing dispatched)

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VZ2.1 | Every operation of §6.1 with its label (labels 67 to 90 and 93 to 97, after the last label in use, 66, F4; 91 and 92 go to WS-SX SX77.2's untyped description and slot query, which land first), the capability it is invoked on, the right that capability must carry, its argument words, its extra capabilities and the right each of those must carry; the object type tags (`guestSpace` 11, `vcpu` 12); the guest space's creation-time debugged flag (D10 as revised, Odo X12); the capability targets of a virtual interrupt line and a shared region (D4, P4); the doorbell's match word (D8 as refined), the injection flags and the interrupt state the query answers; the capacities of P6; all mirrored in `sele4n-abi` / `sele4n-types`. The operations, kinds and targets are enumerations of their own beside `OperationId`, `KernelObjectType` and `CapTarget` until VZ3.2 and VZ4.1 add the object kinds, after the 32-bit object id window, so the kernel's matches are edited once; theorems keep the numbers apart until then | VZ1 | the definitions build; each label, tag and word decodes back to what encoded it, and none is one the kernel already uses; the Lean and Rust encodings agree through one shared fixture | M |
| VZ2.2 | Exit and reply messages (D7, P1). Tags: guest-memory exit 10 (syndrome, guest physical address, the value of the register the syndrome names, 0 where it names none), guest-instruction exit 11 (syndrome and that value), maintenance exit 12 (the interrupt the guest ended), virtual private-interrupt event 13 (the interrupt), `HVC #0` 14 and `SMC #0` 15 (the arguments `X0`–`X3`). No exit carries a constant word, so every exit is at most four words and travels in message registers alone. A call with a nonzero immediate is an instruction exit with its whole syndrome, since the SMC Calling Convention issues every call with immediate 0. The reply: a flags word (advance the program counter by 0 or 1 instruction; write `X0`, `X1`, `X2`, `X3`) and one word per register written. A memory or instruction exit's reply writes at most the named register; a call's any of `X0`–`X3` (D7 as revised on 2026-12-30). Each layout is one definition the model and `sele4n-abi` both read | VZ2.1 | encode and decode round-trip in Lean and in Rust, and agree with each other | M |
| VZ2.3 | The comparison table, each operation and tag against seL4's nearest (`seL4_ARM_VCPU_*`, `seL4_ARM_VSpace`/`Page_Map` on a stage-2 root, `VGICMaintenance`, `VCPUFault`, `VPPIEvent`, the SMMUv2 invocations) with why it differs; the conformance table records every new label as seLe4n's own (F3) and seL4's hypervisor labels stay absent | VZ2.2 | the owner has reviewed the table; the conformance suite passes | S |
| VZ2.4 | Device spaces, shared by VZ7 and VZ8 (D13), types only. A **translation unit** is a root complex's inbound windows (VZ7) or an SMMU (VZ8). The object type tag `deviceSpace` (13): what the devices bound to it may reach, frames at device addresses (D14, D17). Two capability targets: `deviceControl`, minted once per translation unit at boot and held by the root task, as `IRQControl` is; and `deviceGroup`, naming one unit and one group of requesters the unit cannot tell apart (P11). Operations, with labels in VZ2.1's range: issue a group (on `deviceControl`, into an empty slot); bind a group (on a device space or a guest space, with the group capability; binding a group that is bound elsewhere moves it, cut off first, VZ8.7) and unbind it; map a frame (on the frame, with the device space; device address, rights and an attributes word, 0 in this version) and unmap it (on the frame). What a unit can express is the unit's property, so a map the unit cannot express is refused (an SMMU takes any 4 KiB frame; a window takes what VZ7.1 measures). Nothing here reads VZ7.1's result | VZ2.3 | as VZ2.1 | S |

#### 6.1 The interface, and how it compares with seL4's

The interface is the units `SeLe4n/Kernel/Hypervisor/Interface/` (VZ2.1,
VZ2.4) and `SeLe4n/Kernel/Hypervisor/ExitMessage/` (VZ2.2), mirrored by
`rust/sele4n-types/src/hypervisor.rs` and `rust/sele4n-abi/src/exit.rs`, the
two held to one table, `tests/fixtures/hypervisor_interface.expected`. Until
the object kinds join the kernel's types, the theorems hold the numbering
apart: no label is one `OperationId.label?` answers
(`HypervisorOp.label_ne_operationLabel`), and every tag is past
`KernelObjectType`'s and `CapTarget`'s. The conformance table records every
label below as seLe4n's own (`hypervisorLabelRows`).

seL4's nearest is its aarch64 interface with `CONFIG_ARM_HYPERVISOR_SUPPORT`
(the VCPU invocations, a VSpace whose root is a stage-2 table, the fault tags
7 to 9) and, for device spaces, its SMMUv2 interface (`CONFIG_ARM_SMMU`).
Every label below is seLe4n's own; none of seL4's hypervisor or SMMU labels is
used. Rights are those of the capability an operation is invoked on, by the
kernel's rule (`operationRequiredRight`): write for an operation that changes
kernel state, read for the register read and the interrupt query, and none
for the frame maps and unmaps (the frame's rights mask the mapping's, as
`Page_Map` and `Page_Unmap` ask none) and for the reclaim (an untyped
capability carries none, as `Untyped_Retype` asks none). The right each extra
capability must carry is in its column; a destination CNode and an IRQ
handler need none, as in seL4.

| Label | Operation | Invoked on (right) | Extra capabilities (right) | Words | seL4's nearest | Why it differs |
|-------|-----------|--------------------|----------------------------|-------|----------------|----------------|
| 67 | guest table map | page table (write) | guest space (write) | guest address | `ARMPageTableMap` into a stage-2 VSpace | A guest space is its own kind (D3), so the map names it; the native label keeps its meaning |
| 68 | guest table unmap | page table (write) | — | — | `ARMPageTableUnmap` | Each arm's footprint and proofs are the guest space's |
| 69 | guest frame map | frame or shared region (none) | guest space (write) | guest address, rights, attributes | `ARMPageMap` into a stage-2 VSpace | Execute is a right of its own, since a guest page may be writable and executable (D4); the memory type follows the frame; the attributes word is 0, reserved for WS-UR |
| 70 | guest frame unmap | frame or shared region (none) | — | — | `ARMPageUnmap` | Invoked on the capability that owns the mapping, as seL4 and the native unmap are, so only its holder can remove it |
| 71 | guest frame share | frame (grant) | destination CNode | index, depth | none | D4 and P4: a frame that is guest memory maps into a second guest space only through a shared-region capability, which owns that one mapping |
| 72, 73 | doorbell register, unregister | guest space (write) | notification (write) / — | index, address, width and match, match value / index | none | D8: a guest write to a registered address signals with no exit; seL4 sends every such write to the monitor. An entry may match the value written, so the queues of one virtio-mmio device, which share one notify address, each have their own doorbell (Linux's `ioeventfd` with `DATAMATCH`). The caller names the entry, so nothing searches the table (P6: 32) |
| 74, 75 | interrupt route set, clear | guest space (write) | VCPU (write) / — | index, interrupt / index | none | seL4's monitor picks the VCPU for every shared interrupt; a route lets a line capability raise one without the monitor (P6: 64) |
| 76 | VCPU bind | VCPU (write) | thread (write), guest space (write) | — | `ARMVCPUSetTCB` | The three are bound in one step, so no thread runs a VCPU against a space it was not bound with |
| 77 | VCPU unbind | VCPU (write) | — | — | none (seL4 unbinds by deletion or rebinding) | An explicit teardown path with its own preservation theorem (VZ4.3) |
| 78, 79 | VCPU read, write registers | VCPU (read / write) | — | mask (and values) | `ARMVCPUReadReg`, `ARMVCPUWriteReg` | A batch named by a mask, not one register per call. Registers 0 to 23 are seL4's `seL4_VCPUReg` numbers, then `PAR_EL1` and `CSSELR_EL1`, which a guest changes and seL4 does not switch; `ISR_EL1` is read only; a write is validated (VZ4.6) |
| 80 | VCPU inject | VCPU (write) | — | interrupt, priority, group, flags | `ARMVCPUInjectIRQ` | The kernel places it, in a list register or the overflow set (D6, P6: 32), so the monitor never manages list registers. The flags ask for a maintenance exit when the guest ends it (VZ6.4) and give a software-generated interrupt's source VCPU, which a GICv2 list register carries |
| 81, 82 | VCPU query, withdraw interrupt | VCPU (read / write) | — | interrupt | none (seL4's monitor reads its own list-register copy) | VZ6.3, for a monitor that emulates the distributor (Odo item 11): the query answers absent, pending, active or active and pending; the withdrawal takes back an interrupt still pending, so a level line lowered before the guest acknowledged it disappears (Odo VM13.2) |
| 83, 84 | VCPU link, unlink interrupt | VCPU (write) | IRQ handler | interrupt, priority / — | none | Hardware-linked list registers for passthrough (D9): the guest's end of interrupt reaches the physical line with no exit |
| 85 | VCPU set deadline | VCPU (write) | — | counter value | none | D6: a `WFI` blocks in the kernel until an interrupt is deliverable or the deadline passes |
| 86 | VCPU watch private interrupt | VCPU (write) | — | interrupt, on or off | none (seL4 always reports its virtual PPIs) | VZ6.6: the monitor says which private interrupts it wants as events; the rest stay in the kernel |
| 87 | VCPU acknowledge event | VCPU (write) | — | interrupt | `ARMVCPUAckVPPI` | Same meaning |
| 88, 89 | interrupt line mint, set | VCPU / line (write) | destination CNode / — | interrupt, index, depth / level | none | D8: a capability that raises or lowers one interrupt of one VM and nothing else, minted only by the holder of the VM's VCPUs |
| 90 | device group issue | translation unit control (write) | destination CNode | group, index, depth | `ARMSIDControlGetSID` | A group is the requesters the unit cannot tell apart, issued whole from boot data (P11) |
| 93, 94 | device group bind, unbind | device space or guest space (write) | group (write) | — | `ARMSIDBindCB`, `ARMSIDUnbindCB` | A device space is apart from every address space (D14.3), and a guest space may own devices (D17); binding a bound group moves it; no context-bank capability |
| 95, 96 | device frame map, unmap | frame (none) | device space (write) / — | device address, rights, attributes / — | `ARMPageMap`, `ARMPageUnmap` into an assigned VSpace | The frame capability owns its one device mapping: read-only or read-write, never executable, RAM only (D14); the attributes word matches the guest map's |
| 97 | untyped reclaim | untyped (none) | — | — | none | VZ5.22's reclaim-if-empty, numbered here so the workstream's labels are assigned in one place |

| Exit or object | seLe4n | seL4's nearest | Why it differs |
|----------------|--------|----------------|----------------|
| Guest-memory exit | tag 10: syndrome, guest physical address, the named register's value | `VMFault` (6): address, instruction pointer, prefetch flag, status | One message per exit (D7); the monitor gets the value a store writes without a second call |
| Guest-instruction exit | tag 11: syndrome, the named register's value | `VCPUFault` (8): the syndrome | The value comes with it |
| Call exits | tag 14 (`HVC #0`), 15 (`SMC #0`): `X0`–`X3` | `VCPUFault` (8), then a register read per argument | The arguments come with it, and the tag says which instruction, so no word is spent on the syndrome |
| Maintenance exit | tag 12: the virtual interrupt the guest ended | `VGICMaintenance` (7): the list register's index | The list registers are the kernel's (D6), so the monitor is told the interrupt, not a slot |
| Private interrupt event | tag 13: the interrupt | `VPPIEvent` (9): the interrupt | Same content; seL4's numbers 7 to 9 stay reserved with seL4's meaning (P1) |
| Exit reply | flags and up to four values | a fault reply resumes; registers and the program counter are written by separate calls | One reply writes the named register, or `X0`–`X3` after a call (the SMC Calling Convention returns up to four values, such as the random number service), and advances by zero or one instruction |
| Guest space | object tag 11; creation flags in the retype's size word, bit 0 debugged (D10 as revised) | a VSpace in the stage-2 format | Its own kind with its own invariants and VMIDs (D3) |
| VCPU | object tag 12 | `seL4_ARM_VCPUObject` | — |
| Device space | object tag 13 | none (SMMUv2 reuses a VSpace) | D14.3 |
| Line, unit control, group, shared region | capability target words 8, 9, 10, 11 | none; SMMUv2's stream id and its control | D8, P11, D4 |

**The doorbell's match.** An entry names an address, an access width of 1,
2, 4 or 8 bytes, aligned to it, and optionally a value. A guest store matches
it when it writes that address with that width and, if the entry has a value,
writes that value; any other store there is an ordinary guest-memory exit.
Two entries conflict, and the second registration is refused, when their
byte ranges overlap, unless both name the same address and width and each
matches a different value. A registration over a mapped page is refused, as
before (VZ5.5).

### VZ3 — Guest address spaces

Lock: `guestSpace`, after `vspaceRoot` (P5). A stage-2 intermediate table is
the existing `pageTable` object (D3).

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VZ3.1 | Model: the stage-2 descriptor (`S2AP`, execute-never, `MemAttr`, shareability, access flag; table and page forms), its encoding and decoding beside the native model (F5). **Landed at `v0.38.3`** as the unit `SeLe4n/Kernel/Architecture/Stage2Descriptor/` (`Spec`, `Theorems`), with the block form as well, so the decoder reads every word the hardware accepts; VZ5.18 keeps the block's mappings, alignment and invariants | VZ2 | `stage2Descriptor_roundTrip` | M |
| VZ3.2 | Model: the guest space object (D3): its root table (one 4 KiB level-1 table, D5), its VMID as a word, its mapping records, its doorbell and route tables (empty until VZ5, VZ6); the `guestSpace` kind and type tag; its lock kind (P5); its carve size; the walk shared with the native one by taking the start level as an argument | VZ3.1 | the retype model builds one from an untyped; the native walk's theorems hold at start level 0 unchanged | M |
| VZ3.3 | VMIDs: a fixed pool sized from `ID_AA64MMFR1_EL1.VMIDBits` as a boot fact (65,535 usable on the board, F14; 0 reserved for no guest), taken when a guest space is carved and returned when it is retired; an empty pool refuses the carve; no rollover | VZ3.2 | `vmidUnique` | M |
| VZ3.4 | Operations (not dispatched): map and unmap a stage-2 intermediate table, total, refusals in seL4's error terms | VZ3.3 | each is a total function; every refusal is checked before the first write | M |
| VZ3.5 | Operations (not dispatched): map and unmap a 4 KiB frame at a guest address with `guestMappingAdmissible`: RAM maps Normal write-back with any of read, write, execute; a device frame only with device attributes and never executable (D4); the frame's mode becomes guest memory (P4), and a frame in any other mode is refused; the unmap is invoked on the frame or shared-region capability that owns the mapping. A shared region (P4) issued from a guest-memory frame, mapped into a second guest space and removed with its capability | VZ3.4 | each is total; the native `frameMappingAdmissible` refuses an executable mapping of guest memory | M |
| VZ3.6 | Invariants with their preservation by VZ3.4–VZ3.5: `guestSpaceWellFormed`, `guestMemoryExclusive` (D4, P4), `guestSpaceExcludesKernelMemory`; `liveMappingsRecorded` extended to stage-2 records | VZ3.5 | each invariant has a preservation theorem for every operation that can touch it | M |
| VZ3.7 | Teardown: delete and revoke of a guest space, a stage-2 table and a frame, and an untyped reset over any of them, leave no stale stage-2 mapping record and return the VMID | VZ3.6 | one preservation theorem per path | M |
| VZ3.8 | TLB model: entries tagged by VMID; `tlbConsistent` restated over native and stage-2 entries; invalidation of one guest address and of one VMID on one core | VZ3.7 | the TLB coherence theorems hold with the new entries | M |
| VZ3.9 | Cross-core invalidation of one guest address and one VMID through `tlbShootdownBroadcast` (F5) | VZ3.8 | `guestAddressShootdown_coherent`, `vmidShootdown_coherent`; the per-core TLB invariants hold | M |
| VZ3.10 | Information flow: a guest space and its tables carry their domain's label and are erased by projection for other observers; non-interference for the table map and unmap | VZ3.7 | one `NonInterferenceStep` constructor per operation, each proved | M |
| VZ3.11 | Non-interference for the frame map and unmap and for each teardown path of VZ3.7 | VZ3.10 | one constructor per step, each proved | M |
| VZ3.12 | The bundle (P2): VZ3.6's invariants and `vmidUnique` become conjuncts of `proofLayerInvariantBundle`, established by boot (no guest space exists) and framed by every existing kernel step | VZ3.9, VZ3.11 | the bundle's count pins move with rationale; `test_full.sh` passes | M |
| VZ3.13 | Decode and dispatch go live: the retype accepts `guestSpace` (refused at an EL1 entry, D1); the labels of VZ3.4–VZ3.5; conformance rows; enforcement-boundary pins | VZ3.12 | the negative-state suite refuses every inadmissible mapping and the EL1 retype; the enforcement-boundary count moves with rationale | M |
| VZ3.14 | HAL: `VTCR_EL2` for D5 (`T0SZ = 25`, start level 1, 4 KiB granule, 40-bit output, 16-bit VMID); stage-2 table writes through the physical-write ledger; the invalidation sequences of VZ3.8–VZ3.9 | VZ3.13 | the cross-build gate passes; the sequences match the model's by a derived check | M |
| VZ3.15 | QEMU gate: an exerciser builds a guest space, maps tables and frames, reads the translations back with the processor's address-translation instruction, and deletes it | VZ3.14 | passes on `raspi5b` and `virt` (EL2); refused on `virt` at EL1; the heap gate reads 0 on every new entry; the carve reads its object's cells | M |
| VZ3.16 | `sele4n-sys` wrappers with typed handles; specification, claim index, workstream context | VZ3.15 | host and cross tests pass; the documentation rules' list is satisfied | S |

### VZ4 — The VCPU and the world switch

Lock: `vcpu`, after `tcb` (P5). A VCPU is held by value: every field is a
word or a fixed array of words.

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VZ4.1 | Model: the VCPU object: the guest's EL1 system registers as an enumerated type (`SCTLR`, `TTBR0`, `TTBR1`, `TCR`, `MAIR`, `AMAIR`, `CONTEXTIDR`, `VBAR`, `ESR`, `FAR`, `AFSR0`, `AFSR1`, `PAR`, `SPSR`, `ELR`, `SP_EL1`, `TPIDR_EL1`, `CNTKCTL`, `CPACR`), the virtual processor identity (`VMPIDR`), the bound thread and guest space as code words; the `vcpu` kind, type tag, lock kind and carve size | VZ3 | the retype model builds one; reading a field builds no heap cell (checked on the compiled form) | M |
| VZ4.2 | Binding: a VCPU binds to one thread and one guest space in one operation; unbinding; both not dispatched. The thread's side of the binding needs a word in the TCB, and since SX74.1 the TCB's cells take 1,880 of the 1,960 bytes its 2 KiB carve leaves after the range's 88-byte header, so the binding word fits. Keep the TCB within that carve: make further room by packing TCB fields or shrinking the range header, never by doubling the TCB to 4 KiB | VZ4.1 | `vcpuBindingSymmetric`, preserved by bind and unbind | M |
| VZ4.3 | Teardown: delete of the VCPU, its thread or its guest space; suspend; revoke; untyped reset; each leaves no stale binding | VZ4.2 | one preservation theorem per path | M |
| VZ4.4 | The fixed trap configuration (D10) as model constants, each bit's reason beside it: `HCR_EL2` = `VM`, `SWIO`, `FMO`, `IMO`, `AMO`, `FB`, `BSU` inner-shareable, `TSC`, `TWI`, `TIDCP`, `TID3`, `TACR`, `TSW`, `TLOR`, `RW` (AArch64 only) and `E2H` set, `TGE` clear; `MDCR_EL2` = `TDA`, `TDOSA`, `TDRA` (set explicitly: a clear `TDE` no longer implies them), `TPM`, `TPMCR`, `HPMN = 1` (0 is CONSTRAINED UNPREDICTABLE without FEAT_HPMN0, which the Cortex-A76, an Armv8.2 core, lacks; `TPM` and `TPMCR` trap the guest's accesses either way), and `TDE` per VM: clear, set only for a VM created as debugged, fixed for its life (D10 as revised, Odo X12); `MDSCR_EL1` held at 0 while a guest that is not debugged runs (its reset value is UNKNOWN and `TDA` traps the guest's write); `CPTR_EL2` = `TTA`, `TAM`, FP per the lazy switch; `CNTHCTL_EL2` = the guest's physical timer and counter trapped. `CPTR_EL2.TTA` and `TAM` trap nothing on the Cortex-A76 (no AMU, no system-register trace interface) and stay set for other cores. Each bit is held to rpi5_machine's per-bit test (Odo VM4.6) | VZ4.1 | `guestTrapConfigurationFixed`: no operation changes them, and `TDE` is the VM's creation-time choice; a guest `BRK` in a VM not created as debugged reaches the guest's own EL1 vector, with a negative test | M |
| VZ4.5 | Register-set completeness. seL4's proofs assume the hardware has no register its model lacks, and its caveats note that hypervisor register sets grow with each architecture revision. A gate reads a checked-in extract of Arm's machine-readable system-register specification for the board's architecture and features (Armv8.2-A, the A76's options, F4), recorded with its source release and digest, and requires every register an EL1 or EL0 guest can reach to be switched with the VCPU (VZ4.1), trapped by the fixed configuration (VZ4.4), or proved constant across guests. The extract is data read by the Python standard library, not a tool (D12); its licence is checked before it is committed | VZ4.4 | the gate passes; deleting one register from VZ4.1's enumeration, or clearing one trap bit of VZ4.4 that covers a register, fails it | M |
| VZ4.6 | Where a thread may return: a native thread at EL0t; a thread with a bound VCPU at EL1h, EL1t or EL0t; never EL2, never AArch32. The status mask the HAL applies today (F2) becomes the model's | VZ4.2 | `noReturnToHypervisorLevel` preserved by every register write an existing invocation can make | M |
| VZ4.7 | VCPU registers read and write in batches named by a mask, validated under VZ4.6 (not dispatched) | VZ4.6 | each is total; a write that would break VZ4.6 is refused | M |
| VZ4.8 | The world switch in the model: which VCPU each core's hardware holds; save and load | VZ4.4, VZ4.7 | save then load is the identity on every field | M |
| VZ4.9 | The lazy case: a VCPU stays loaded across a native kernel path and a switch to a native thread with no VCPU | VZ4.8 | `worldSwitch_restores`: what a VCPU observes after being switched out and in is what it had | M |
| VZ4.10 | Migration: a VCPU's thread is an ordinary thread with a scheduling context; an affinity change saves the VCPU first | VZ4.9 | `vcpuLoadedOnAtMostOneCore` | M |
| VZ4.11 | The per-core invariant suite extended over loaded VCPU state | VZ4.10 | the per-core preservation theorems hold | M |
| VZ4.12 | FP/SIMD: a guest uses its thread's FP context and the existing lazy switch (F8); no second mechanism | VZ4.11 | the FP theorems hold unchanged; no new FP state exists | S |
| VZ4.13 | Information flow: VCPU state carries its thread's label and is erased by projection for other observers; non-interference for bind, unbind and each teardown path | VZ4.3, VZ4.11 | one constructor per step, each proved | M |
| VZ4.14 | Non-interference for the register read and write and for the switch | VZ4.13 | one constructor per step, each proved | M |
| VZ4.15 | The bundle (P2): `vcpuBindingSymmetric`, `vcpuLoadedOnAtMostOneCore`, `guestTrapConfigurationFixed`, `noReturnToHypervisorLevel` become conjuncts, established by boot and framed by every existing step | VZ4.14 | the bundle's count pins move with rationale; `test_full.sh` passes | M |
| VZ4.16 | Decode and dispatch go live for the VCPU retype (refused at an EL1 entry) and the register batches; binding stays undispatched until VZ5.13 (P3) | VZ4.15 | the negative-state suite covers every refusal | M |
| VZ4.17 | HAL: the switch (the guest's EL1 registers through their `_EL12` names, `VMPIDR_EL2`, `VTTBR_EL2`), checking VZ4.6 before every return; no guest instruction runs yet | VZ4.16 | the cross-build and FP-free gates pass | M |
| VZ4.18 | QEMU gate: an exerciser loads a VCPU's state on each core, switches it out and in, migrates it, and reads it back | VZ4.17 | passes on `raspi5b` and `virt` (EL2); the heap gate reads 0 on a switch in each direction; the carve reads its cells | M |
| VZ4.19 | `sele4n-sys` wrappers; documentation | VZ4.18 | host and cross tests pass; the documentation rules' list is satisfied | S |

### VZ5 — Guest exits, the reply, the doorbell and the guest step; then 2 MiB frames and reclaim-if-empty

VZ5.1–VZ5.16 reach the first guest exit (Odo M2). VZ5.17–VZ5.24, numbered
VZ3.17–VZ3.24 until 2026-12-29, follow it so that M2 does not wait on them;
they consume VZ3 and VZ5.16 only.

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VZ5.1 | Model: the classification of an exception taken from a guest, total over every `ESR_EL2` exception class, with one arm for what the kernel does not recognise carrying the raw syndrome | VZ4 | `guestExitClass_total` | M |
| VZ5.2 | A stage-2 abort as a guest-memory exit (VZ2.2): the guest physical address from `HPFAR_EL2` and the fault address's page offset; the named register's value when the syndrome is valid | VZ5.1 | the layout is VZ2.2's one definition | M |
| VZ5.3 | A trapped instruction (system register access, `HVC`, `SMC` other than the calls of VZ6.13, the unrecognised arm) as a guest-instruction exit; an `HVC #0` or `SMC #0` as a call exit carrying `X0`–`X3` (VZ2.2), a call with a nonzero immediate as an instruction exit | VZ5.1 | as VZ5.2 | M |
| VZ5.4 | The reply: at most the register the pending exit's own syndrome names, or any of `X0`–`X3` after a call exit (D7 as revised), never one the reply names, and a program-counter advance of 0 or 1 instruction | VZ5.2, VZ5.3 | `exitReply_writesOnlyNamedRegister`; `noReturnToHypervisorLevel` preserved by the reply | M |
| VZ5.5 | The doorbell table (D8, P6): register and unregister, each capability-checked (the notification's send right; an address not aligned to its width, an entry over a mapped page, or one conflicting with another entry by §6.1's rule is refused); the lookup matches a store by address, width and, where the entry names one, the value written | VZ5.1 | `doorbellLookup_bounded`: the lookup's steps are bounded by the capacity; each refusal is checked before the first write | M |
| VZ5.6 | Doorbell delivery: a guest write abort that matches a registered entry signals the entry's notification with its badge, advances the guest one instruction and resumes it, with no exit; a read, a write that matches no entry, or a write the flow policy refuses for that pair of domains, is an ordinary guest-memory exit | VZ5.5 | the delivery is the existing signal (`notificationSignal`, `SeLe4n/Kernel/IPC/Operations/Endpoint.lean:10376`) composed with the advance | M |
| VZ5.7 | Preservation of the bundle by exit delivery and reply, reusing the fault IPC theorems, all in place | VZ5.4 | the theorems; the state-hold and allocation gates pass on the compiled forms | M |
| VZ5.8 | Preservation by doorbell registration, unregistration and delivery; teardown: deleting the guest space or the notification, or revoking the capability a doorbell was registered with, leaves no stale entry | VZ5.6, VZ5.7 | one preservation theorem per operation and path | M |
| VZ5.9 | Non-interference for exit delivery, reply and the doorbell: a doorbell is a signal from the guest's domain to the notification's, admitted only where the flow policy permits it | VZ5.8 | one constructor per step, each proved | M |
| VZ5.10 | The guest step in the model: a guest running between two exits is an adapter step that changes only memory its guest space maps writable and its own VCPU, under a named stage-2 contract field of the platform binding beside `RuntimeBoundaryContract` (F10) | VZ5.1 | `guestStep_confined` | M |
| VZ5.11 | The guest step's non-interference theorem | VZ5.10 | `guestStep_nonInterference` | M |
| VZ5.12 | The bundle (P2): the pending-exit record's well-formedness and the doorbell table's (`doorbellEntriesUnmapped`, `doorbellNotificationsLive`) become conjuncts, established by boot and framed by every existing step | VZ5.9, VZ5.11 | the bundle's count pins move with rationale; `test_full.sh` passes | M |
| VZ5.13 | Decode and dispatch go live: VCPU bind and unbind (P3), the doorbell operations, and the exit reply; the fault entry in Lean is extended for an exception taken from a guest | VZ5.12 | the negative-state suite covers every refusal | M |
| VZ5.14 | HAL: entry to a guest (`HCR_EL2` to the guest value, `TGE` cleared, `VTTBR_EL2`, `eret` to EL1) and back; the exception vector tells a guest exception from a native one by the state the core has loaded; the doorbell in place | VZ5.13 | the cross-build gate passes | M |
| VZ5.15 | QEMU gate: an exerciser guest issues `HVC` and touches an unmapped address; an exerciser handler receives each exit and replies, and the guest observes the reply; a guest write to a doorbell wakes a waiting thread without the handler running | VZ5.14 | Odo milestone M2 on `raspi5b` and `virt` (EL2); the heap gate reads 0 on every new entry | M |
| VZ5.16 | `sele4n-sys` types for exits and replies; conformance rows; documentation | VZ5.15 | host and cross tests pass; the documentation rules' list is satisfied | S |
| VZ5.17 | Model: a frame's size (D5, F15), 4 KiB or 2 MiB, a field of the frame object; the 2 MiB carve, aligned to its own size; byte accounting, W^X mode and teardown over both sizes; not reachable from decode | VZ3.7 | every existing frame theorem holds at both sizes; the retype refuses a misaligned 2 MiB carve | M |
| VZ5.18 | Model: the block descriptor in the second stage and in native spaces, where it is never executable (a monitor maps its guest's RAM too); map and unmap of a 2 MiB frame (not dispatched); the invariants of VZ3.6 and the invalidations of VZ3.8–VZ3.9 over blocks | VZ3.9, VZ5.17 | `stage2Descriptor_roundTrip` over the block form; each VZ3.6 invariant is preserved at both sizes; a block and a table never claim one entry | M |
| VZ5.19 | Non-interference for the 2 MiB carve, map, unmap and teardown; the bundle's conjuncts restated over both sizes (P2) | VZ3.12, VZ5.18 | each step has its constructor, proved; the bundle's pins move with rationale; `test_full.sh` passes | M |
| VZ5.20 | **Done ahead in WS-UC UC8** (moved 2026-12-26, since the untyped-backed cells need cleared ranges first); this row checks that the 2 MiB frames of VZ3 are cleared by it. What UC8 took: clearing as seL4 does it: an untyped reset clears the part below its free index in fixed chunks with a preemption point after each (seL4 `resetUntypedCap`, `src/object/untyped.c`); the boot hands out untypeds marked fully used, so their first retype clears them (seL4 `src/kernel/boot.c`); a carve no longer zeroes a frame, page table or VSpace root (`CarveRequest.scrubAt`, `SeLe4n/Kernel/Lifecycle/Operations/RetypePerform.lean:38`), and a frame's creation only cleans the cache, as seL4's does. The preemption follows WS-ET's contract | VZ5.19 | `frameCleared_before_capability`: every byte a new object or frame covers is zero; the longest stretch with interrupts masked is one chunk, under WS-ET's bound | M |
| VZ5.21 | 2 MiB frames go live: decode, dispatch, conformance rows, HAL, wrappers, and a QEMU gate that maps 1 GiB into one guest space | VZ3.16, VZ5.20 | passes on `raspi5b` and `virt` (EL2) with 512 frames; the heap gate reads 0 outside the carve, and the carve reads its object's cells | M |
| VZ5.22 | Reclaim-if-empty: an untyped operation that refuses unless every descendant of the untyped is a child untyped with no descendant of its own, and otherwise deletes those children and resets the untyped, as one bounded step. It is the merge of two buddy blocks that Odo's grant core (the block tree of [Cada](https://github.com/swva-technologies/cada), Odo MM6) needs: a grant core whose tree is stale gets a refusal instead of revoking a running VM's objects. seL4 has only revoke, which deletes every descendant. Model, preservation and non-interference; not dispatched | VZ5.21 | `reclaimIfEmpty_refuses_live`: the operation refuses whenever any descendant is not an empty child untyped, and then changes nothing; `reclaimIfEmpty_resets`: otherwise the untyped's free index is 0 and no capability to its bytes survives; one `NonInterferenceStep` constructor, proved | M |
| VZ5.23 | Reclaim-if-empty goes live: its label (97, assigned by VZ2.1), decode, conformance row, `sele4n-sys` wrapper and a QEMU scenario that splits an untyped into two children, carves into one and is refused, deletes the object and then merges | VZ5.22 | the scenario passes on `raspi5b` and `virt`; the refusal changes nothing; the heap gate reads 0 | S |
| VZ5.24 | Object capacity, measured: Odo's demand for its reference manifest (Odo MM2.5) against `maxObjects` (`SeLe4n/Model/State.lean:2695`). If the demand exceeds it, the object table's size becomes a boot fact computed from the RAM the untypeds cover, so the object count follows memory as in seL4, and every theorem citing the constant is restated over the boot fact (WS-UC's D4 is revisited with the owner first) | VZ5.21, Odo MM2.5 | a recorded measurement; if the limit moved, the boot sizes the table on QEMU's 1 GiB and the board's 16 GiB configurations and every bound over `maxObjects` holds over the boot fact | M |

### VZ6 — Virtual interrupts and time, the line capability, speculation, closure

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VZ6.1 | Model: the virtual interface state in the VCPU (list registers, their count a boot fact read from `GICH_VTR`, F14; priority mask; active priorities) and the list-register encoding (virtual and physical identifier, priority, state, group, hardware bit) | VZ5 | `listRegister_roundTrip` | M |
| VZ6.2 | The overflow set (D6, P6): bounded, ordered by priority, refilled into free list registers on entry; injection past capacity is an explicit refusal | VZ6.1 | `listRegistersWellFormed` (no virtual interrupt present twice across the registers and the set); `overflowRefill_bounded` | M |
| VZ6.3 | Injection (identifier, priority, group and VZ2.1's flags: whether the monitor is told when the guest ends it, and a software-generated interrupt's source VCPU, which a GICv2 list register carries) with explicit refusals; into a VCPU loaded on another core through the existing cross-core seam. Beside it, for a monitor that emulates the distributor (Odo item 11 of 2026-12-26), two operations naming an interrupt by its identifier, which is never present twice: a **query** answering its state (absent, pending, active, or active and pending) from the list registers and the overflow set, and a **withdrawal** of an interrupt still pending, refused once the guest has acknowledged it | VZ6.2 | `listRegistersWellFormed` preserved by all three; a withdrawn interrupt is in neither the registers nor the set; the query changes nothing; the cross-core case delivers before the target next enters its guest | M |
| VZ6.4 | The maintenance interrupt (INTID 25) as an exit to the VCPU's handler only for the conditions the refill cannot serve, enumerated in the row (an end of interrupt on an entry injected with the notify flag, VZ6.3; the third need of Odo item 11) | VZ6.3 | each condition is listed; each has a negative test | M |
| VZ6.5 | The virtual timer: control, compare value and counter offset are VCPU state switched with it; its interrupt (INTID 27) is delivered to the loaded VCPU in the kernel (D6) | VZ6.3 | `virtualTimer_delivered`: an enabled, unmasked timer whose deadline passed has its interrupt pending | M |
| VZ6.6 | The virtual private-interrupt event exit (VZ2.2) for a private interrupt the monitor asked to see with VZ2.1's watch operation, and its acknowledgement; an unwatched private interrupt stays in the kernel | VZ6.5 | the event is delivered once until acknowledged | S |
| VZ6.7 | `WFI`: a guest that waits is blocked in the kernel until a virtual interrupt is deliverable or its deadline passes | VZ6.5 | `waitingVcpu_wakes`: a blocked VCPU with a deliverable interrupt is runnable | M |
| VZ6.8 | The per-VCPU deadline: one settable deadline serves the virtual timer and a monitor's emulated timer, held in the existing timeout machinery; the core's idle counter advances while a guest waits | VZ6.7 | the deadline wakes the VCPU at the computed tick; the idle counter's theorem holds | M |
| VZ6.9 | Hardware-linked interrupts (D9): a physical line whose handler capability the monitor holds is injected linked, so the guest's completion deactivates it without a trap; the deactivation is a named field of the interrupt boundary contract (F10) | VZ6.3 | `hardwareLinkAgrees`: the IRQ node (F6) and the list register name each other | M |
| VZ6.10 | Unlinking on every teardown path: VCPU delete, unbind and suspend; handler clear and delete; revoke; untyped reset | VZ6.9 | one preservation theorem per path | M |
| VZ6.11 | The virtual interrupt line capability (D8): its capability target (a guest space and one virtual interrupt), the route table (P6) and its set operation, and the mint, invoked only on a VCPU of that guest space; route entries and line capabilities torn down with the VCPU and the guest space | VZ6.3 | the mint is refused for any other guest space; one teardown theorem per path | M |
| VZ6.12 | The line's single operation: raise or lower its interrupt on the routed VCPU | VZ6.11 | `interruptLine_confined`: it changes only the pending state of its own interrupt in its own VM | M |
| VZ6.13 | Speculation (D11): the SMCCC version, feature and architecture-workaround calls answered in the kernel, from the board's `ID_AA64PFR0_EL1.CSV2` and the firmware's own answers recorded at boot; branch-predictor hardening on a switch between VCPUs of different domains | VZ6.12 | a guest's discovery call reports them; the hardening sequence is on the path the model marks | M |
| VZ6.14 | Non-interference for injection, refill, the maintenance exit and the line capability | VZ6.13 | one constructor per step, each proved | M |
| VZ6.15 | Non-interference for the timer, the event exit, `WFI`, the deadline and the hardware link. The per-VCPU counter offset gives each domain's guests their own virtual time, the closure of the machine-timer channel for guests (F6); the covert-channel registry is updated | VZ6.14 | one constructor per step, each proved | M |
| VZ6.16 | Closure (P2): the virtual interface, timer, link and route invariants become conjuncts; every hypervisor invariant is established by boot and preserved by every step; Odo's T1 and T2 stated as named theorems | VZ6.15 | `hypervisorBundle_preserved`, `hypervisorNonInterference`; the bundle's count pins move with rationale; `test_full.sh` passes | M |
| VZ6.17 | Decode and dispatch go live for VZ6.3–VZ6.13 | VZ6.16 | the negative-state suite covers every refusal | M |
| VZ6.18 | HAL: the virtual interface driver (`GICH_*` at the device tree's addresses, list registers, maintenance interrupt) | VZ6.17 | the cross-build gate passes | M |
| VZ6.19 | HAL: the virtual timer and its offset, `WFI` blocking, the hardening sequence | VZ6.18 | the cross-build and FP-free gates pass | M |
| VZ6.20 | QEMU gates: injection, the timer, an idle guest, VCPUs on four cores; rpi5_machine's interrupt and timer tests run as guests | VZ6.19 | every gate passes on `raspi5b` and `virt` (EL2); the heap gate reads 0 on every new entry | M |
| VZ6.21 | `sele4n-sys` wrappers; README and specification describe the hypervisor surface; claim index, deployment guide | VZ6.20 | the documentation rules' list is satisfied | S |

### VZ7 — Device memory access confined without an SMMU

seL4's verified configurations trust every device that masters the bus, and
none supports an SMMU (seL4 `CAVEATS.md`, *Devices, DMA, and
Device-Untypeds*). The board has no SMMU in front of PCIe or RP1 (F4; Odo
F5), and RP1 carries the Ethernet, USB and SD paths Odo's drivers use. Each
root complex translates inbound addresses through programmable windows. This
phase makes those windows kernel-owned, so a driver's device reaches only
memory the driver holds. Odo's D12 keeps bus-mastering devices from guests;
this phase is what takes Odo's own drivers out of the trusted base of every
VM they serve.

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VZ7.1 | Decide from Odo VM4.9's result on the board: whether an inbound window narrower than DRAM confines every RP1 master, the windows' count, size and alignment, and whether the root complex can bind a window to one requester (bus/device/function), so one RP1 master cannot use another's window. If they do not confine, the phase closes here with the reason recorded and Odo's D12 stands | VZ6, Odo VM4.9 | a recorded decision, with the board measurement it rests on | S |
| VZ7.2 | Model: the inbound windows as the translation unit behind VZ2.4's interface: a `deviceGroup` capability names one root complex and, where VZ7.1 found the root complex binds a window to a requester, that requester; where it cannot, the group is every requester of the root complex, so one holder (one driver or one broker) owns all its masters. A device space bound to the group is carried out by the windows; a map is refused unless the windows can express the space with it. The root complex's registers withheld from every device untyped the boot hands out (F17); the hardware's confinement a named field of the platform boundary contract, never an `axiom` | VZ7.1 | over windows: `deviceSpaceWithinHolderMemory`, every programmed window covers only memory the space's frames name and the frames' capabilities are live; `deviceSpaceExcludesKernelMemory`; `deviceGroupReachesOnlyItsSpace`, no requester reaches through a window programmed for another group's space. The statements are VZ8's, stated over the unit | M |
| VZ7.3 | Operations: bind, unbind, map and unmap carried out by programming and clearing windows, each capability-checked and refused before the first write; teardown: deleting a capability, revoking or resetting the memory behind a frame, deleting the space, each clears the window before the bytes can be reused | VZ7.2 | `deviceCutOff_before_reuse` over windows, one theorem per path; each refusal is checked before the first write | M |
| VZ7.4 | Information flow and the bundle: a window carries its holder's label; non-interference for program, clear and teardown; the window invariants become conjuncts (P2) | VZ7.3 | one constructor per step, each proved; the bundle's count pins move with rationale; `test_full.sh` passes | M |
| VZ7.5 | Live: labels, decode, conformance rows, the HAL's root-complex register writes, and a gate: on the board, a device programmed through a window cannot reach memory outside it, nor through another holder's window while both are enabled (on QEMU, as far as rpi5_machine models RP1, Odo X4) | VZ7.4 | the gate passes; the heap gate reads 0 on every new entry | M |
| VZ7.6 | `sele4n-sys` wrappers; specification, threat model and claim index name the confinement and the contract field it rests on | VZ7.5 | the documentation rules' list is satisfied | S |

### VZ8 — Device memory access confined by an SMMU

Whoever programs an SMMU decides which memory every device behind it
reaches, the kernel's own included, so its holder is trusted as much as the
kernel. And only the kernel knows when memory changes hands. This phase
gives the kernel an Arm SMMUv3 (D13), so a revoke cuts a device off before
the bytes are used again without any user program getting that order right,
and the isolation theorems cover devices that read and write memory by
themselves. The board has no SMMU (F21): the phase is for other boards, and
until one is in hand it is tested on QEMU's `virt` and against a stand-in.
Finding devices on PCI, choosing who gets which device, and every device
driver stay outside the kernel.

seL4 has an SMMUv2 driver in the kernel (`src/arch/arm/object/smmu.c`), with
capabilities for streams and context banks, and no verified configuration
supports it (seL4 `CAVEATS.md`); its `smmu_tlb_sync` gives up after a fixed
number of polls and reports nothing, which D16 forbids. pKVM on Arm keeps the
SMMU's stream table and command queue in the hypervisor for the same reason
this phase keeps them in the kernel.

**What Odo sees** (VZ2.4's interface, the same on every board): the root task
holds one `deviceControl` per translation unit and issues `deviceGroup`
capabilities from it to drivers; a driver retypes a device space from an
untyped, binds its group to it, and maps and unmaps its own frames into it at
device addresses of its choosing; or Odo binds a group to a guest space, and
the guest's device sees the guest's memory as the guest does. An unmap, a delete or a revoke may take more
than one call (VZ8.7): it answers that it was preempted, and the repeated call
finishes once the SMMU has confirmed the invalidation, or answers an error
while the memory stays held (D16).

**How a deployment moves from the user program to the kernel.** One field of
the board's machine configuration says whether the kernel owns the board's
SMMU. Unset, the boot hands the SMMU's registers out as a device untyped and
the user program of D13 drives them; set, the registers are in
`kernelDevices` (F17), so no untyped covers them, and the boot shuts the
SMMU before any user program runs (VZ8.6). The owner changes only across a
reboot, so there are never two: `untypedClearOfKernelDevices` refuses every
untyped over the registers once the field is set (VZ8.5's theorem).

**Guest-owned devices** (D17). Chosen: a group bound to a guest space
uses **that guest space's own stage-2 tables**. Rejected: a separate device
space at guest physical addresses, which Odo would keep equal to the guest's
map. With shared tables RAM is mapped once, the device sees the guest's
addresses exactly as its VCPUs do, and one unmap or revoke cuts off both; a
second copy is a second pipeline that can disagree with the first, and a
frame mapped in one and not the other is exactly the stale translation this
phase exists to rule out. What follows from the choice:

- *VMIDs and invalidation.* The stream entries carry a VMID from the device
  pool (P9), not the guest's processor VMID, and every removal of a guest
  translation while a group is bound issues the SMMU's own `CMD_TLBI_S2_IPA`
  (or `CMD_TLBI_S12_VMALL`) and `CMD_SYNC` beside VZ3.8–VZ3.9's processor
  invalidation; the bytes are reusable only when both have completed (VZ8.7).
  Rejected: one VMID shared with the processor and broadcast maintenance
  (`CR2.PTM` 0), which would let a processor `TLBI … IS` reach the SMMU. It
  needs `IDR0.BTM`, which is optional; and its completion is the processor's
  `DSB` waiting on the SMMU's sync (3.21.1), so an SMMU that never answers
  would hang a core inside the kernel where D16 needs a refusal.
- *What the device reaches in the guest space.* Exactly what the space maps:
  guest RAM (which the guest's VCPUs may execute, P4; a device's write there is
  the guest's own, as a guest write is), frames shared through a
  shared-region capability (which the guest may already write), and device
  frames the guest space maps, all held by the space's holder. Doorbell
  ranges (D8) and emulated device regions are unmapped, so a device's access
  there faults and never reaches Odo. Nothing the guest could not reach
  itself is reachable, and no kernel memory ever is (VZ3.6's
  `guestSpaceExcludesKernelMemory`). Every guest descriptor is written with
  its access flag set, since the SMMU updates no flags (P8).
- *Teardown.* Deleting a guest space with groups bound unbinds each first,
  through VZ8.9, preemptibly; a delete never refuses. A space holds at most
  `maxGroupsPerSpace` groups, a model constant (P6's rule), so the loop is in
  the census under it.
- *Interrupts.* A guest-owned device's wired line is hardware-linked to its
  guest (D9, VZ6.9), as any passthrough line is. MSI stays off (P8): with a
  GICv3 ITS a guest's device would write the ITS doorbell through the guest's
  stage 2, which needs that page mapped and the device's identifiers checked
  by the ITS; the board's GIC-400 has no ITS. A debt row.
- *Nested stage 1.* A guest sees no virtual SMMU, so its own SMMU driver has
  nothing to drive; its devices use guest physical addresses directly. A
  virtual SMMU (the guest's stage 1 nested over its stage 2, the guest's
  commands trapped and checked) is a debt row.
- *A device between owners.* Unbinding returns the group's streams to
  refused (VZ8.9), so the device reaches neither owner's memory afterwards.
  What the device itself still holds (its buffers, queues, configuration) is
  not memory the kernel maps: whoever holds `deviceControl` resets the device
  (a PCIe function-level reset, through the configuration space the kernel
  does not touch) before issuing its group again, a duty the threat model
  names. The kernel's guarantee is the memory's.
- *Odo's D12* keeps bus-mastering devices from guests today; that stays
  Odo's decision, which this phase lets Odo revisit.

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VZ8.1 | **The standard first.** Every hardware fact this phase relies on, compared with IHI 0070 H.a itself, before any proof rests on it: each item of F20, the stream table entry and stage-2 descriptor fields of odo-drive's `Plain` and `Walk`, `CMD_SYNC`'s completion, the handshakes and guarded registers, the stage-2 attributes, ATS checking, and the questions F20 leaves open: whether `CMD_TLBI_NSNH_ALL` with `CMD_CFGI_ALL` removes everything firmware's `EL2` stream worlds left, what bounds a stalled or interconnect-buffered transaction when stall is never enabled (P8), and the shareability under which the kernel's reuse of a frame observes a device's last write. Done in the package of D15, `dma-isolation`: its `docs/SOURCES.md` holds the table, the citation of F20 corrected, and its section *Questions VZ8.1 settled* answers the three questions: `CMD_TLBI_EL2_ALL` is not needed for streams that translate at stage 2 alone (3.17, 5.2) and raises `CERROR_ILL` unless `IDR0.S1P` and `IDR0.Hyp` (4.4.2.7); nothing stalls, and a transaction already translated is bounded by the `CMD_SYNC` after its invalidation (3.21.1, 4.7.3); stage-2 descriptors written Outer Shareable make every device write visible in that domain after the sync (13.1.4, 13.1.5, 13.1.7) **Done in `dma-isolation` 0.1.0 to 0.2.0 (its PRs 1 to 4).** | — (§4) | the package's main carries a table from every fact the model states to its section of the issue; every disagreement found is fixed in the model and its proofs, or reported to the owner first if a proof does not survive; a second reader has checked the table | M |
| VZ8.2 | **The model extended, in the package** (D15): the commands the kernel issues, `CMD_CFGI_STE`, `CMD_TLBI_S2_IPA` and `CMD_TLBI_S12_VMALL` (`CMD_TLBI_EL2_ALL` is not needed, VZ8.1), each with what it lets the SMMU forget; guarded-register writes, the `GBPA` handshake and `CMDQ_PROD` writes that do not add orders in order as `Strange` settings, which stay strange once they held; the stream table's size from `STRTAB_BASE_CFG.LOG2SIZE` up to `IDR1.SIDSIZE`; device addresses that need not map to themselves (D17). Each new command is held to VZ8.1's table **Done in `dma-isolation` 0.1.0 to 0.2.0 (its PRs 1 to 4).** | VZ8.1 | odo-drive's proofs are re-proved over the extended model, in the odo-drive pull request that drops its own copy; a lemma says a confirmed `CMD_TLBI_S2_IPA` of one address leaves no stream reaching through it (`forgotten_unreached`); a `Strange`-free example of each command; the pin of VZ8.3 names the merged commit | M |
| VZ8.3 | **The dependency and the contract.** `lakefile.toml` requires `DmaIsolation` at the commit odo-drive pins (D15), and odo-drive and Odo pin the same; no Rust crate. The kernel's SMMU actions, register writes and reads and the ledger's table writes (F18), read as a trace of the package (`smmuTraceOf`); a named field of the platform boundary contract (F10), `smmuFollowsModel`, says the SMMU follows `DmaIsolation.Arm.SmmuV3.hardware` over that trace, beside four more fields: what a completed `CMD_SYNC` says of writes already on their way (`smmuSyncDrains`, 3.21.1 as VZ8.1 records it), Secure streams are firmware's (F20), stated groups are closed under peer-to-peer reach (P11), and a device writes only where `Reaches` lets it. `modeledCoherentAgents_no_dma_master` stays until VZ8.12 replaces it. The kernel uses the package alone, nothing of odo-drive. What the model asks of the kernel's code, recorded in the package's `docs/SOURCES.md`, binds VZ8.6–VZ8.10: all four places of the queue hold described orders before `CMDQEN` is set; `CMDQ_PROD` moves one to four places from an index the SMMU has confirmed; a change of a stream's root table or translation settings is followed by an invalidation by VMID, not `CMD_CFGI_STE` alone (3.21.1); `CMD_TLBI_S2_IPA` with Leaf 0 and no range; stage-2 descriptors Outer Shareable; `CMD_TLBI_EL2_ALL` only when `IDR0.S1P` and `IDR0.Hyp`; no guarded register written while it is guarded The kernel's own IOMMU interface (its register writes, reads and barriers for the SMMU) is listed with the other hardware interfaces of the no-Rust plan, not as a separate Rust surface. | VZ8.2 | the library builds against the pinned commit; `lake-manifest.json` names one package; `#print axioms` of every theorem shows only `propext`, `Classical.choice`, `Quot.sound`; a planted trace that breaks `Hasty` falsifies the contract; nothing of the package is compiled into the image, which holds no code of it | M |
| VZ8.4 | Model: the kernel's SMMU state, in kernel memory no device space can name (the stream table, the command queue, the last issued and the last confirmed flush generation); the device space object (D14) with its root table, its VMID from the device pool (P9) and its mapping records; `deviceGroup` and `deviceControl` per VZ2.4; lock kinds per P10; the carve size | VZ8.3 | the retype model builds a device space; the native and guest walks' theorems hold unchanged; the lock order's theorems are re-derived | M |
| VZ8.5 | Boot model: the SMMU and the map from devices to streams read from the device tree (`compatible = "arm,smmu-v3"`, `reg`, `iommu-map`, `iommus`) and checked (one SMMU per register block, every stream below `2^SIDSIZE`, groups disjoint, P11); the registers added to `kernelDevices` when the owner field is set; `IDR0`–`IDR5` read as boot facts (stage 2, 16-bit VMIDs, output size, `COHACC`, `ATS`, `BTM`, `SIDSIZE`); an SMMU without stage 2 or 4 KiB granules is refused | VZ8.4 | `smmuRegistersWithheld`: with the field set, no untyped the boot hands out covers the SMMU's registers, tables or queue; a device tree whose groups overlap is refused | M |
| VZ8.6 | Boot shutdown (P7), when the kernel owns an SMMU, also when no driver will use it: the kernel's own closing, in the order of odo-drive's `close` (F19) and held to the package's model, waiting for firmware's last change to be acknowledged before each write; every stream refused; then a confirmed flush with `SMMUEN` 0 and `CMDQEN` 1 before any memory counts as free; translation then enabled over a stream table that refuses every stream, as 3.11's order says | VZ8.5 | `bootSmmuShut`: if the boot hands out an untyped, the SMMU's last flush is confirmed, every stream is refused, and no `CR0` or `IRQ_CTRL` field was written before its previous change was acknowledged; otherwise the boot halted before the first user program | M |
| VZ8.7 | **The flush protocol.** A step that removes a translation issues its invalidation and a `CMD_SYNC` and records the flush generation on the space; the bytes behind it stay held until the confirmed generation reaches it. No kernel entry spins on the SMMU with a lock held: an entry that finds the sync unfinished stops at a preemption point (ET4's contract, `invocationPreemptible`, F18), and the repeated call goes on once `CMDQ_CONS` shows it. An SMMU that never confirms leaves the memory held and the call answering an error (D16) | VZ8.6 | `smmuFlushPending_holdsMemory`: no byte behind an unconfirmed invalidation is reusable; the loop census names each new loop under a constant; the time of one call is under WS-ET's bound | M |
| VZ8.8 | Operations, not dispatched: bind a group to a device space (each stream's entry written while invalid, flushed, then made valid, F20); unbind and move a group (a bind of a group that is bound elsewhere moves it, cut off first, VZ8.7); map and unmap a frame (the unmap invoked on the frame; VZ3.1's and VZ5.18's descriptors, 4 KiB or 2 MiB, D14's seven rules: an empty entry only, a mapping record per capability, read-only or read-write RAM, the frame's sticky mode set to write by a writable mapping); when `COHACC` is 0, each table write cleaned to the point of coherency before its invalidation (WS-SX SX77.1's primitive); P8's settings in every entry | VZ8.7 | each is total; every refusal is checked before the first write; the commands each emits are VZ8.2's | M |
| VZ8.9 | Teardown through VZ8.7 on every path: unmap, delete of the frame capability, revoke, untyped reset (before its clearing, WS-UC UC8: a device's late write must not land after the zeroes), delete of the device space (its VMID returned only after the confirmed `CMD_TLBI_S12_VMALL`), unbind, and moving a group to another space | VZ8.7 | `deviceCutOff_before_reuse`, one theorem per path: the SMMU has confirmed an invalidation covering the translation before the bytes can be reused; that the SMMU reports it is off is never a premise | M |
| VZ8.10 | **Guest-owned devices** (D17): binding a group to a guest space, its stream entries pointing at the guest space's root table and carrying a device-pool VMID; the guest space's stage-2 format checked against the SMMU's boot facts (output size, start level, granule) before the first bind, and every guest descriptor written with its access flag set (the SMMU updates no flags); each guest-translation removal (VZ3.4, VZ3.5, VZ3.7, VZ5.18) runs VZ8.7 while a group is bound; deleting a guest space with groups bound unbinds each through VZ8.9 first; `maxGroupsPerSpace` bounds the groups per space (§VZ8, *Guest-owned devices*) | VZ8.9 | `deviceCutOff_before_reuse` on each guest path; `guestDeviceReachesOnlyGuestSpace`: a group bound to a guest space reaches exactly what that space maps; the native guest-space theorems of VZ3 hold unchanged with no group bound | M |
| VZ8.11 | Invariants with preservation by VZ8.7–VZ8.10 and every existing kernel step: `deviceSpaceWellFormed`; `deviceSpaceExcludesKernelMemory` (no kernel object, table or queue reachable by any device); `deviceSpaceWithinHolderMemory` (what a device reaches was mapped with capabilities still live, or is held by VZ8.7); `smmuTablesAgree` (the kernel's view equals what the trace wrote); `unissuedStreamsRefused`; device VMIDs unique | VZ8.9 | each invariant has a preservation theorem for every step that can touch it | M |
| VZ8.12 | **The device step.** A device acts at any time: it may change any memory its space maps writable and nothing else, under VZ8.3's contract fields, never an `axiom`; VZ5.10's guest step is the pattern. `CoherentAgent` gains devices, and the tripwire (F16) is replaced by the statements it asked for: a device's writes reach memory as the contract says, and a non-coherent device (`COHACC` 0) touches only memory mapped as WS-UR allows. Retiring the tripwire is its designed end, recorded in the change | VZ8.11 | `deviceStep_confined`; every bundle conjunct is preserved by the device step | M |
| VZ8.13 | Information flow: a device space and a group carry their holder's label and are erased by projection for other observers; a device acts for the domain that holds it, a guest-owned device for its guest's domain (VZ5.11's guest step is the pattern) | VZ8.12 | one `NonInterferenceStep` constructor for bind, unbind, map, unmap, the flush's restart, each teardown path, and the device step, each proved; `deviceStep_nonInterference` | M |
| VZ8.14 | Covert channels: the shared command queue (one domain's sync delays another's), the SMMU's TLB and walk caches, and the eviction a processor's broadcast invalidation may cause (P9) registered after CC-9 with their bounds | VZ8.13 | the registry's count pin moves with rationale; each channel names the theorem that bounds it or says it is unbounded | S |
| VZ8.15 | The bundle (P2): VZ8.11's invariants become conjuncts, established by boot (no device space; every stream refused, VZ8.6) and framed by every existing step | VZ8.14 | the bundle's count pins move with rationale; `test_full.sh` passes | M |
| VZ8.16 | Decode and dispatch go live: the retype accepts `deviceSpace`; VZ2.4's labels; issuing groups from `deviceControl`; conformance rows (seLe4n's own; seL4's SMMUv2 labels stay absent); enforcement-boundary pins; refusals before the first write | VZ8.15 | the negative-state suite refuses every inadmissible bind and map; the enforcement-boundary count moves with rationale; the heap gate reads 0 on every new entry and the carve reads its object's cells | M |
| VZ8.17 | HAL: the SMMU's registers, the command queue and stream table writes through the ledger, the `CR0` and `IRQ_CTRL` handshakes (never a second change before the acknowledgement, never `0` written to answer a start that timed out), `CR0.ATSCHK` and `CR2.PTM` per P8 and P9, cache cleaning when `COHACC` is 0, completion read from `CMDQ_CONS` and `GERROR` | VZ8.16 | the cross-build gate passes; the HAL's action sequences match the model's by a derived check, failing when one is reordered | M |
| VZ8.18 | QEMU gate on `virt,iommu=smmuv3` with `-global arm-smmuv3.stage=2`, beside today's lanes: a real bus master (QEMU's NVMe disk) is told to write outside its space, to write after a revoke, and into another device's memory, and the gate **reads the memory**, never the device's answer (PCIe writes are not acknowledged); a stream nobody was issued stays refused; a disk owned by an exerciser guest writes only the guest's memory, and stops at the guest's unmap | VZ8.17 | the gate passes; the heap gate reads 0 on every new entry | M |
| VZ8.19 | Host tests against a stand-in SMMU: one that never confirms (the memory stays held, D16), one that acknowledges off and then finishes an old write, one that acknowledges a start only after the timeout, one with `COHACC` 0 and one with broadcast maintenance. Planted faults, one per gate: a missing sync, memory freed when the SMMU says it is off, `CR0` changed again too early, a flush in the wrong order, `ATSCHK` left off, a stream left open at boot | VZ8.18 | every stand-in test passes and every planted fault fails its gate | M |
| VZ8.20 | `sele4n-sys` wrappers with typed handles; the hand-over of §VZ8 (the owner field, the boot's refusal); specification, threat model, claim index, deployment guide, and Odo's pointer from its SMMU program to this interface | VZ8.19 | host and cross tests pass; the documentation rules' list is satisfied | S |

### VZ9 — Domains on their own cores

No seL4 configuration gives a timing-channel guarantee, and its time-protection
research says complete time protection is not possible on present hardware.
On the board each core has private 64 KiB L1 caches and a 512 KiB L2, and the
cores share a 2 MiB L3; there is no MPAM (F4). Cache colouring would need
4 KiB placement, which Odo's 2 MiB blocks rule out (Odo D20). This phase
turns Odo's optional dedicated cores (Odo D14) into a kernel guarantee: a
domain the boot partitions runs only on its own cores, so no other domain
shares its core-private caches, predictors or TLB. The L3, DRAM and the
interconnect stay a documented channel.

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VZ9.1 | Model: a boot-installed partition, as data beside the label tables: for each partitioned domain, its set of cores; domains outside it share the remaining cores as today. The affinity operation refuses a core outside its thread's domain's set, and boot places no thread of a domain off its cores. Cross-core kernel work follows the partition: a TLB or I-cache shootdown for an address space of a partitioned domain targets only that domain's cores, and one for any other address space targets no partitioned core (today `shootdownTargets`, `TlbShootdownProtocol.lean:445`, sends every round to every other online core) | VZ6 | `domainRunsOnlyOnItsCores`, preserved by every kernel step; `shootdownTargetsWithinPartition` | M |
| VZ9.2 | Information flow: a named contract field says a core's private state (L1, L2, branch predictors, TLB) is observable only by code running on that core; a theorem says what a partitioned domain observes of that state depends only on its own domain's steps, counting every piece of kernel work run on its cores, interrupts and inter-core requests included, so another domain's step that makes a partitioned core run kernel code breaks the theorem unless the registry names it. The covert-channel registry narrows CC-1 and CC-5 for partitioned domains and names what remains (the shared L3, DRAM, the interconnect, and lock contention across cores) | VZ9.1 | `partitionedCorePrivateState_isolated`; the registry and its count pins move with rationale | M |
| VZ9.3 | Live: the boot reads the partition from its configuration, and a QEMU gate refuses an affinity change across the partition and runs each partitioned domain on its cores only | VZ9.2 | the gate passes on `raspi5b`; the heap gate reads 0 | S |
| VZ9.4 | Documentation: specification, threat model, claim index, and Odo's D14 pointer | VZ9.3 | the documentation rules' list is satisfied | S |

### VZ10 — Performance (after Odo's benchmark profile, Odo VM19.1)

Each row names the measurement that justifies it; none starts on a guess.

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VZ10.1 | 1 GiB stage-2 blocks on VZ5.17's model: size, carve, descriptor, proofs, then dispatch, HAL and QEMU gate | VZ5.21, VZ6, Odo VM19.1 | VZ5.17–VZ5.21's acceptance at 1 GiB; stage-2 TLB misses under the memory benchmark fall to budget; the heap gate reads 0 | M |
| VZ10.2 | The world switch trimmed to what the profile shows is hot, each trim with its `worldSwitch_restores` proof | Odo VM19.1 | the switch meets its budget; the heap gate reads 0 | M |
| VZ10.3 | Exit delivery and reply on the composed in-place path end to end | Odo VM19.1 | one exit round trip meets its instruction budget | M |
| VZ10.4 | Closure: the plan's status flips to closed; every open row is closed or re-homed; the plan moves to `docs/dev_history/planning/` | VZ10.3 | the registers name no open WS-VZ row without a new owner | S |

## 7. The rows beside Odo's

Every HV row appears once. Read left to right to find where an Odo row
lands; read the right column to find what an HV row implements.

| Odo row | HV rows | Odo row | HV rows |
|---------|---------|---------|---------|
| X6 (for VM2.3) | VZ1.1 | VM7.6 | VZ4.8, VZ4.9 |
| VM4.8, seLe4n's pin | VZ1.2 | VM7.7 | VZ4.10, VZ4.11 |
| VM5.1 | VZ1.3 | VM7.8 | VZ4.12 |
| VM5.2 | VZ1.4 | VM7.9 | VZ4.13, VZ4.14 |
| VM5.3 | VZ1.5 | VM7.10 | VZ4.16, VZ4.17, VZ4.18 |
| VM5.4 | VZ1.6 | — (the phase's wrappers and documentation) | VZ4.19 |
| VM5.5 | VZ1.7 | VM8.1 | VZ5.1 |
| VM5.6 | VZ1.8 | VM8.2 | VZ5.2 |
| VM5.7 | VZ1.9 | VM8.3 | VZ5.3 |
| VM5.8 | VZ1.10 | VM8.4 | VZ5.4 |
| VM5.9 | VZ1.11 | VM8.5 | VZ5.5, VZ5.6 |
| VM5.10 | VZ2.1, VZ2.2, VZ2.3 | VM8.6 | VZ5.7, VZ5.8, VZ5.9 |
| VM6.1 | VZ3.1 | VM8.7 | VZ5.10, VZ5.11 |
| VM6.2 | VZ3.2 | VM8.8 | VZ5.13, VZ5.14 |
| VM6.3 | VZ3.3 | VM8.9 | VZ5.15 |
| VM6.4 | VZ3.4, VZ3.5 | VM8.10 | VZ5.16 |
| VM6.5 | VZ3.6, VZ3.7 | VM9.1 | VZ6.1 |
| VM6.6 | VZ3.8, VZ3.9 | VM9.2 | VZ6.3 |
| VM6.7 | VZ3.10, VZ3.11 | VM9.3 | VZ6.2 |
| VM6.8 | VZ3.13, VZ3.16 | VM9.4 | VZ6.4 |
| VM6.9 | VZ3.14 | VM9.5 | VZ6.5, VZ6.6 |
| VM6.10 | VZ3.15 | VM9.6 | VZ6.7, VZ6.8 |
| VM7.1 | VZ4.1 | VM9.7 | VZ6.9, VZ6.10 |
| VM7.2 | VZ4.2, VZ4.3 | VM9.8 | VZ6.11, VZ6.12 |
| VM7.3 | VZ4.4 | VM9.9 | VZ6.13 |
| VM7.4 | VZ4.6 | VM9.10 | VZ6.14, VZ6.15 |
| VM7.5 | VZ4.7 | VM9.11 | VZ3.12, VZ4.15, VZ5.12, VZ6.16 |
| VM19.2 | VZ10.1 | VM9.12 | VZ6.17, VZ6.18, VZ6.19 |
| VM19.3 | VZ10.2 | VM9.13 | VZ6.20 |
| VM19.4 | VZ10.3 | VM9.14 | VZ6.21 |
| — (closure) | VZ10.4 | VM6.11 | VZ5.17, VZ5.18, VZ5.19 |
| VM6.12 | VZ5.20 | VM6.13 | VZ5.21 |
| MM6.1 (Odo memory plan) | VZ5.22, VZ5.23 | MM2.5 (Odo memory plan) | VZ5.24 |
| VM7.3 (register coverage) | VZ4.5 | VM4.9, VM17 | VZ7.1–VZ7.6 |
| VM9.9 (Odo D14) | VZ9.1–VZ9.4 | — (Odo's SMMU program, D13) | VZ2.4, VZ8.1–VZ8.20 |

| Phase | Rows | Odo phase |
|-------|------|-----------|
| VZ1 The kernel resident at EL2 | 11 | VM5.1–VM5.9, VM4.8's pin, X6 |
| VZ2 The interface | 4 | VM5.10, and VZ2.4 for VZ7 and VZ8 |
| VZ3 Guest address spaces | 16 | VM6.1–VM6.10 |
| VZ4 The VCPU and the world switch | 19 | VM7 |
| VZ5 Guest exits, the doorbell, the guest step; 2 MiB frames, reclaim-if-empty | 24 | VM8, VM6.11–VM6.13, Odo MM2.5 and MM6.1 |
| VZ6 Virtual interrupts and time, closure | 21 | VM9 |
| VZ7 Device memory access confined without an SMMU | 6 | VM4.9, VM17 |
| VZ8 Device memory access confined by an SMMU | 20 | — (D13; VZ2.4 is counted in VZ2) |
| VZ9 Domains on their own cores | 4 | VM9.9 (Odo D14) |
| VZ10 Performance | 4 | VM19.2–VM19.4 |
| **Total** | **128** | Odo counts 57 kernel rows in VM5–VM9 plus 3 in VM19 |

## 8. Where this plan departs from Odo's, and why

1. **Facts.** `exceptionLevelFromSpsr` no longer exists and `ExceptionLevel`
   has no reader (F2); seLe4n's next label is 67, not 57 (F4); seLe4n pins
   rpi5_machine at `6c97138`, past Odo's baseline `7128b02` (F12).
2. **The PSCI conduit row stays open** (F7). Odo's VM5.6 closes it, but its
   remainder is the EL1 entry, which WS-BP BP8 owns; VZ1.8 makes the EL2
   conduit a boot fact.
3. **Invariants join the bundle per phase** (P2), not all at VM9.11.
4. **A guest's first instruction waits for its exits** (P3): binding goes
   live in VZ5.13, not with Odo's VM7.10.
5. **Exit tags start at 10** (P1); Odo leaves the numbers to VM5.10.
6. **A call exit carries its arguments and its reply writes `X0`–`X3`.**
   The owner's revisions of D7 (2026-12-27, from Odo's test bench, and
   2026-12-30): without them a power call's result has no register to land
   in, a call returning four values needs four more kernel calls, and each
   argument costs a second kernel call.
7. **Overflow before injection.** VZ6.2 (Odo VM9.3) precedes VZ6.3 (Odo
   VM9.2), so the injection is written once over the bounded set.
8. **No row larger than a week.** Odo's L rows are split (the owner's rule),
   which is why the kernel side has more rows than Odo's 60.
9. **2 MiB frames come before the first Linux guest** (VZ5.17–VZ5.21), in five
   rows to Odo's three (VM6.11–VM6.13), after the first guest exit (Odo M2) so
   that M2 does not wait on them and each row changes one thing; Odo's first
   Linux guest also needs VZ6, which follows them (Odo X8).
10. **Guest memory is a frame mode** (P4), reusing per-frame W^X's sticky
    mode rather than a new record.
11. **X6 is a row, X2 is debt.** VZ1.1 builds the runtime crate and may land
    early; the loader of separately built programs is registered against
    SM10, which owns the root task (F13).
12. **The machine-timer channel closes for guests only** (F6): with `E2H` and
    `TGE` set the counter offset does not apply to native threads.
13. **The owner's prompt and Odo's D7 differ on `WFI`**: the prompt adds the
    per-VCPU deadline and the bounded, priority-ordered overflow set; the
    prompt wins (Odo's own VM9.6 and VM9.3 already have both).
14. **Rows beyond Odo's plan, from the ranking of seL4's known limitations
    (2026-12-24)**: reclaim-if-empty for the grant core's merges (VZ5.22,
    VZ5.23), the object-capacity measurement (VZ5.24), register-set
    completeness (VZ4.5), device memory access confined without an SMMU (VZ7)
    and domains on their own cores (VZ9). VZ5.20 now takes seL4's clearing
    at reset instead of weighing it.
15. **The SMMU phase is not in Odo's plan** (D13). Odo holds the SMMU in a
    user program with odo-drive's driver until VZ8 lands; VZ8 moves that
    authority into the kernel, shares VZ7's interface through VZ2.4, and
    lets guests own devices through their own stage-2 tables (D17), and
    takes the SMMU's hardware model as a pinned dependency (D15), first
    from odo-drive and, by the owner's amendment of 2026-12-29, from its own
    package `dma-isolation`; not odo-drive's closing or request machine,
    which lends two ranges per device and serves one request at a time
    (F19). Old VZ8 and VZ9 became VZ9 and VZ10.
