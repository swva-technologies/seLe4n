<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="../../../assets/logo_dark.png" />
    <img src="../../../assets/logo.png" alt="seLe4n logo" width="200" />
  </picture>
</p>

<p align="center">
  <a href="https://github.com/swva-technologies/seLe4n/actions/workflows/lean_action_ci.yml"><img src="https://img.shields.io/github/check-runs/swva-technologies/seLe4n/main?label=CI" alt="CI" /></a>
  <a href="https://github.com/swva-technologies/seLe4n/actions/workflows/platform_security_baseline.yml"><img src="https://img.shields.io/github/check-runs/swva-technologies/seLe4n/main?label=Security&amp;nameFilter=Security%20Signal%20%2F%20Secret%20%2B%20Dependency%20%2B%20CodeQL" alt="Security" /></a>
  <img src="https://img.shields.io/badge/Lean-v4.37.1-blueviolet" alt="Lean 4" />
  <a href="../../../LICENSE"><img src="https://img.shields.io/badge/license-GPLv3-blue" alt="License" /></a>
</p>

<p align="center">
  一个使用 Lean 4 编写并附带机器验证证明的微内核，受
  <a href="https://sel4.systems">seL4</a> 架构启发。首个硬件目标平台：
  <strong>Raspberry Pi 5</strong>。
</p>
<p align="center">
  <div align="center">
    在以下工具的协助下精心打造：
  </div>
  <div align="center">
    claude :robot: :heart: :robot: codex
  </div>
  <div align="center">
    <strong>请据此理解本内核的性质</strong>
  </div>
</p>

<p align="center">
  <a href="../../../README.md">English</a> ·
  **简体中文** ·
  <a href="../es/README.md">Español</a> ·
  <a href="../ja/README.md">日本語</a> ·
  <a href="../ko/README.md">한국어</a> ·
  <a href="../ar/README.md">العربية</a> ·
  <a href="../fr/README.md">Français</a> ·
  <a href="../pt-BR/README.md">Português</a> ·
  <a href="../ru/README.md">Русский</a> ·
  <a href="../de/README.md">Deutsch</a> ·
  <a href="../hi/README.md">हिन्दी</a> ·
  <a href="../uk/README.md">Українська</a>
</p>

---

## 什么是 seLe4n？

seLe4n 是一个用 Lean 4 从零构建的微内核。每个内核转换都是可执行的纯函数，每个
不变量都由 Lean 内核检查：生产证明面中没有任何 `sorry` 或 `axiom`。同一份 Lean
代码被编译为本机代码，并与一个小型硬件层一起链接成在目标平台上启动的内核镜像。
这一层目前用 Rust 编写，正在迁入 Lean（见下文“进行中的工作”）。

本项目保留 seL4 基于能力（capability）的安全模型，并越来越多地保留 seL4 面向用
户的 ABI，同时用 Lean 证明更多性质，并在 seL4 留有空隙之处加以加固。完整规范见
[`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md)；以下各项是进入规范的
入口。

### seL4 的 ABI

- **seL4-MCS 的系统调用** — MCS 的 11 个系统调用（`Call` … `Yield`），在 `x7`
  中按 seL4 的编号放置；操作由系统调用、被调用能力的类型和消息标签共同选择
  （`Syscall.selectOperation`），与 seL4 相同
- **seL4 的错误与故障载荷** — `LookupFault`、按 seL4 消息寄存器顺序排列的错误
  帧载荷字、接收端的能力故障、`Restart` 状态、作为额外能力传递的能力参数，以及
  保存在能力中的守卫和唯一的 `resolveAddressBits`
- **seL4 的调用** — CNode、untyped 的 retype 与重置、帧与页表、ASID 控制与 ASID
  池（包括删除池）、缓存维护与 `GetAddress`、IRQ、调度上下文调用，以及设置优先
  级、地址空间、IPC 缓冲区、挂起、恢复、通知与超时端点的 TCB 调用，都使用 seL4
  的标签，每个调用检查 seL4 所检查的权限（seL4 不检查时则不检查）。一致性表
  [`SeLe4n/Testing/Sel4ConformanceTable.lean`](../../../SeLe4n/Testing/Sel4ConformanceTable.lean)
  为每个 seL4 系统调用和调用标签各列一行，注明其在 seLe4n 中的状态，并由
  `sel4LabelRows_agree` 对照内核检查
- seL4 ABI 的其余工作属于进行中的工作流 WS-SX：seL4 的线程状态、超时故障的投递
  （超时处理程序槽位和 `TCB_SetTimeoutEndpoint` 已经就位）、作为 seL4 代码的错误
  标签，以及其余的 TCB 与域调用。其各行见
  [`docs/planning/SEL4_ABI_FIDELITY_PLAN.md`](../../../docs/planning/SEL4_ABI_FIDELITY_PLAN.md)

### 调度与实时

- **作为能力的调度上下文** — CPU 时间是内核对象。`SchedContext` 持有 seL4-MCS
  的预算、周期和补充（refill），通过核心的 `SchedControl` 权限配置，并通过能力
  绑定到线程；其不变量（`budgetWithinBounds`、`refillsConserved`）属于顶层不变量
  束。带宽隔离由 `refill_window_bound` 给出：上下文在任意一个周期长的窗口内运行
  时间都不超过其预算，即 seL4-MCS 的滑动窗口保证。带 EDF 根的分层恒定带宽调度
  器补上反方向的保证（被接纳的服务器在每个窗口都能得到其预算），是计划中的工作
  流 WS-CB（[`docs/planning/HIERARCHICAL_CBS_PLAN.md`](../../../docs/planning/HIERARCHICAL_CBS_PLAN.md)）
- **被动服务器** — 服务器在 IPC 期间使用客户端捐赠的调度上下文运行；
  `donationChainAcyclic` 排除循环捐赠
- **常数时间调度** — 与 seL4 一样，每个域和优先级一条就绪队列，并配有位图：选取、入队
  和移除线程的步数固定，且已证明选中的是优先级最高的线程
  （`chooseThreadEffectiveOnCore_selects_highest`）
- **有界延迟** — 最坏响应时间的参数化上界
  `wcrtBound D L_max N B P = D × L_max + N × (B + P)`
  （`bounded_scheduling_latency_exists`，另有每核形式），在
  `SeLe4n/Kernel/Scheduler/Liveness/` 的模块上得到证明

### 内核对象与内存

- **从 untyped 内存切分出的对象** — retype 从 untyped 能力的区域中切分出对象，
  untyped 的重置与 seL4 相同（在没有子能力的能力下一次 retype 之前，可抢占地清空
  该区域）。线程、端点、通知、应答、调度上下文和 CNode 构建在其 untyped 自身的范
  围内（`carvesIntoRange`），因此切分它们不需要内核堆；把其余种类也移到那里并取消
  内核的堆检查（`CarveRequest.heapAdmitted`），是进行中的工作流 WS-UC 的其余部分
- **内核入口不分配任何内存** — 编译后的系统调用、故障和中断入口不做任何堆分配；
  retype 的切分最多只分配新对象自身的单元，对构建在其 untyped 范围内的种类则不分
  配。QEMU 堆门禁（`scripts/test_qemu_heap_allocations_per_syscall.sh`）在启动后
  的镜像上测量每个入口，任何其他计数都会失败
- **数据结构** — 对象存储是按对象 ID 索引的数组（`ObjectStore`），因此一次查找
  或写入只触及一个单元；每个地址空间的映射位于其转换表中，内核遍历并原地写入这
  些表；CNode 与 seL4 一样是 `2^radix` 个槽位的扁平数组；运行队列、端点与通知队
  列以及应答等待者都是经 TCB 链接的环，每个都有一个幽灵抽象队列，并已证明链接与
  之一致。端点是一个等待环加上 seL4 的状态位（发送者或接收者在等待），等待者按优
  先级排列，与 seL4-MCS 相同（`WaitRing.insertByPriority`）
- **先检查后写入** — 内核操作在第一次写入之前决定所有拒绝，因此被拒绝的调用不改
  变任何东西，编译后的内核也从不跨越写入持有旧状态；状态持有门禁
  （`tests/StateHoldGate.lean`）拒绝任何这样的持有
- **通过槽位链接的能力派生树** — 每个槽位保存其父、首子和兄弟链接（seL4 的映射
  数据库），并已证明与树一致；删除、撤销（seL4 的 `cteRevoke` 循环）和槽位转移都
  沿链接进行
- **VSpace** — ARMv8 页表，按帧强制 W^X，并以内存类型检查拒绝 RAM 的非缓存别名

### 安全与验证

- **N 域信息流** — 覆盖任意数量安全域的参数化流策略；长度由
  `enforcementBoundaryExtended_count` 固定的强制边界（每核边界由
  `enforcementBoundaryPerCore_count` 固定）；`NonInterferenceStep` 的每个构造子都
  有一条非干扰定理（经内核写入 IPC 缓冲区的流尚未覆盖：见
  [`docs/CLAIM_EVIDENCE_INDEX.md`](../../../docs/CLAIM_EVIDENCE_INDEX.md) §4）；以及一条
  有界、失败即关闭的解密审计记录，通过 `auditTrail` 能力读取
- **组合证明层** — `proofLayerInvariantBundle`
  （`SeLe4n/Kernel/Architecture/Invariant.lean`）把每个子系统的不变量束（调度器、
  能力、IPC 及其与调度器的耦合、生命周期、VSpace、跨子系统、TLB 与
  指令缓存一致性、TLB 击落、解密审计日志，以及每个链接结构与其幽灵的一致性）合
  并为一个义务，从启动起贯穿每个操作
- **多核** — 每核调度、跨核 IPC 与唤醒，以及按发起者分通道的 TLB 击落；每次内核
  入口都在一把票据锁下运行，正如 seL4 的 SMP 内核在其大锁下运行。证明对不超过
  `maxCoreCount` 的任意核数成立（`numCores_pos`、`numCores_le_max`），两个部署都
  运行在四个核上；SMP 收尾工作流（WS-SM）正在进行
- **由经过检查的构建器启动** — 启动通过 `IntermediateState` 上的 `Builder` 操作
  构建初始状态，每个操作都携带该状态的不变量见证，然后安装构建好的状态；启动检查
  会拒绝会破坏它们的平台配置

## 进行中的工作

以下每一项都会改变本 README 所述的某些内容。状态见
[`docs/agent_guide/WORKSTREAM_CONTEXT.md`](../../../docs/agent_guide/WORKSTREAM_CONTEXT.md)
和 [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md)。

- **硬件层迁入 Lean** — 内核的系统指令成为 Lean 生成的 C 代码中的内联原语
  （`SeLe4n/Kernel/Architecture/AArch64Primitives.lean`；目前是 TLB 维护和核索
  引），启动在 Lean 中计算其转换表（`BootTranslation.lean`）。目标是一个不含 Rust
  的内核镜像，位于架构、中断控制器、定时器和板卡的接口之后，使内核可以迁移到其他
  硬件；Rust 保留在用户态封装 crate 中。这些接口见
  [`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`](../../../docs/planning/HYPERVISOR_SUPPORT_PLAN.md) §4
- **所有对象位于 untyped 内存中**（WS-UC）— 其余种类移入其 untyped 的范围，对象
  ID 变为 32 位字，内核的堆检查随之取消
  （[`docs/planning/UNTYPED_BACKED_CELLS_PLAN.md`](../../../docs/planning/UNTYPED_BACKED_CELLS_PLAN.md)）
- **seL4 ABI 的其余部分**（WS-SX）— 超时故障的投递、seL4 的线程状态、作为 seL4
  代码的错误标签、寄存器与配置的 TCB 调用以及域调用，然后关闭该工作流
- **为 Odo 提供虚拟化**（WS-VZ）— 内核运行于 EL2（自 v0.38.18 起已在具备主机扩展的核心上实现）、处于第二阶
  段转换下的客户机地址空间（描述符已在
  `SeLe4n/Kernel/Architecture/Stage2Descriptor/` 中建模）、虚拟 CPU、客户机退出、
  虚拟中断与时间，以及位于内核拥有的 Arm SMMUv3 之后的设备
  （[`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`](../../../docs/planning/HYPERVISOR_SUPPORT_PLAN.md)）
- **启动时读取核数** — 证明已对任意核数成立；部署仍固定为四个
- **之后依次是** — 跨入口保持的不变量（WS-PK，
  [`INVARIANT_ACROSS_ENTRIES_PLAN.md`](../../../docs/planning/INVARIANT_ACROSS_ENTRIES_PLAN.md)）、
  分层恒定带宽服务器（WS-CB）、供不观察缓存的设备使用的非缓存 RAM（WS-UR），以及
  每个内核入口的已证明时间上界（WS-ET，
  [`ENTRY_TIME_BOUND_PLAN.md`](../../../docs/planning/ENTRY_TIME_BOUND_PLAN.md)）

## 当前状态

| 属性 | 值 |
|------|-----|
| **Lean 工具链** | `v4.37.1` |
| **Rust crate** | `sele4n-types`、`sele4n-abi`、`sele4n-sys`（用户态封装）、`sele4n-hal`（内核的硬件层与镜像）、`sele4n-lean-runtime`（Lean 编译代码所链接的独立运行时），以及主机测试 `sele4n-lean-boundary` |
| **目标硬件** | Raspberry Pi 5 (BCM2712 / ARM Cortex-A76 / ARMv8-A) |
| **启动通道** | 每条 QEMU 通道先在 [rpi5_machine](https://github.com/swva-technologies/rpi5_machine) 的 `raspi5b` 机器上启动 Raspberry Pi 5 镜像，再在 QEMU 的 `virt` 上启动 `virt` 镜像；`scripts/rpi5_bench.sh` 在真实板卡上启动 CI 构建的镜像 |
| **工作流** | 每个未关闭工作流的状态：[`docs/agent_guide/WORKSTREAM_CONTEXT.md`](../../../docs/agent_guide/WORKSTREAM_CONTEXT.md)；索引与债务登记：[`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) |
| **审计** | [`docs/audits/`](../../../docs/audits/README.md) — 当前审计的产物；更早的审计已归档 |
| **代码库地图** | `codebase_map.json`，机器可读的声明清单：从不提交；CI 在每次推送到 `main` 时将其作为 `codebase-map` 构件发布 |

当前版本和代码数据见[英文 README](../../../README.md#current-state)。

## 快速开始

```bash
./scripts/setup_lean_env.sh    # install the Lean toolchain and test dependencies
source ~/.elan/env
lake build                     # build the default targets
lake exe sele4n                # run the trace harness
./scripts/test_smoke.sh        # hygiene + build + trace + negative-state
```

`lake build` 只构建 `Main.lean` 和测试可执行文件可达的内容；提交 `.lean` 文件前，
请按名称构建其模块（`lake build <Module.Path>`）。完整流程见
[`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md)，所有贡献者遵循的规则见
[`CLAUDE.md`](../../../CLAUDE.md)。

## 文档

| 从这里开始 | 然后 |
|------------|------|
| [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) — 流程、验证、PR 清单 | [`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md) — 规范与里程碑 |
| [`docs/gitbook/README.md`](../../../docs/gitbook/README.md) — 完整手册 | [`docs/spec/SEL4_SPEC.md`](../../../docs/spec/SEL4_SPEC.md) — seL4 参考语义 |
| [`docs/CLAIM_EVIDENCE_INDEX.md`](../../../docs/CLAIM_EVIDENCE_INDEX.md) — 每项公开声明及支撑它的检查 | [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) — 每个推迟事项及其负责人 |
| [`CONTRIBUTING.md`](../../../CONTRIBUTING.md) — 贡献流程 | [`CHANGELOG.md`](../../../CHANGELOG.md) — [`docs/changelog/`](../../../docs/changelog/) 中按版本条目的索引 |

## 验证命令

```bash
./scripts/test_fast.sh      # Tier 0+1: hygiene + build
./scripts/test_smoke.sh     # + Tier 2: trace + negative-state
./scripts/test_full.sh      # + Tier 3: invariant surface anchors + Lean #check
NIGHTLY_ENABLE_EXPERIMENTAL=1 ./scripts/test_nightly.sh  # + Tier 4: nightly determinism

./scripts/test_rust.sh                 # host Rust: build, tests, fmt, clippy
./scripts/test_aarch64_cross_build.sh  # the kernel HAL's real target

./scripts/test_qemu.sh                 # boot the image on raspi5b, then on virt
./scripts/test_qemu.sh --lean-kernel   # the Lean-linked images, on four cores
./scripts/test_qemu_release_console.sh # the silent release image hands its console over

./scripts/rpi5_bench.sh boot           # a real Raspberry Pi 5, from the computer beside it
```

任何 PR 之前至少运行 `test_smoke.sh`；修改定理、不变量或 Tier 3 锚点时运行
`test_full.sh`。每一层在第一个失败的检查处停止；传入 `--continue` 可一次收集全部
失败。

修改 `rust/` 下任何内容后，请运行 **两条** Rust 通道。它们覆盖同一 crate 互不相
交的两半：在主机上，每个 `#[cfg(target_arch = "aarch64")]` 块在 rustc 或 clippy
看到之前就被移除，因此主机通道看不到构成 HAL 大部分的条件块、`asm!` 位置和 `.S`
源文件。交叉通道以两种配置为 `aarch64-unknown-none-softfloat` 构建 `sele4n-hal`，
确认汇编源文件确实被汇编，对交叉目标运行 lint，并反汇编 release 目标文件以证明其
不使用任何 FP/SIMD 寄存器。QEMU 通道首次使用时会按 `scripts/setup_rpi5_machine.sh`
中固定的提交构建 rpi5_machine；缺少前提条件的通道报告 NOT RUN，而不是通过。完整
列表见 [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md)。

测试台驱动一块真实板卡：它通过网络从旁边的计算机启动，在其调试 UART 上输出，并
由智能插座供电，因此一次运行不需要有人在板卡旁。`scripts/rpi5_bench_host_setup.sh`
一次性配置这台计算机，`scripts/rpi5_bench_eeprom.sh` 配置板卡的引导加载程序；用法
写在 `scripts/rpi5_bench.sh` 开头。发布构建（不带 HAL 特性 `kernel_console`）不输出
任何内容，并把板卡的调试端口交给用户程序；每个测试镜像都是保留该端口的调试构建。

## 架构

seLe4n 由分层契约组成，每层都有可执行的转换和经机器检查的不变量保持证明：

```
┌──────────────────────────────────────────────────────────────────────┐
│   Kernel entries  (syscall, fault, interrupt, per-core timer tick)   │
│                 Kernel API  (SeLe4n/Kernel/API.lean)                 │
├──────────────┬─────────────┬────────────┬────────────────────────────┤
│  Scheduler   │  Capability │    IPC     │         Lifecycle          │
│   RunQueue   │  CSpace/CDT │  WaitRing  │          Untyped           │
│ SchedContext │             │  Donation  │           Retype           │
├──────────────┴─────────────┴────────────┴────────────────────────────┤
│         Information Flow  (Policy, Projection, Enforcement)          │
├──────────────────────────────────────────────────────────────────────┤
│ Architecture (VSpace, tables, TLB/cache, decode, AArch64 primitives) │
├──────────────────────────────────────────────────────────────────────┤
│         Concurrency  (locks, memory model, per-core state)           │
├──────────────────────────────────────────────────────────────────────┤
│                     Model  (Object, State, CDT)                      │
├──────────────────────────────────────────────────────────────────────┤
│             Foundations  (Prelude, Machine, MachineConfig)           │
├──────────────────────────────────────────────────────────────────────┤
│ Platform (Contract, Boot, Console, Sim, RPi5, QemuVirt)  ← bindings  │
├──────────────────────────────────────────────────────────────────────┤
│  Hardware layer (rust/sele4n-hal: boot, traps, GIC, MMU, SMP, image) │
└──────────────────────────────────────────────────────────────────────┘
```

## 源码结构

```
SeLe4n/
├── Prelude.lean                 Typed identifiers, KernelM monad
├── Machine.lean                 Register file, memory, timer
├── Model/                       Object types, SystemState, object store, slot links, boot builder
├── Kernel/
│   ├── API.lean                 Unified public API + apiInvariantBundle
│   ├── *Entry.lean              Compiled syscall, fault, interrupt and per-core timer entries
│   ├── Scheduler/               Run queues, selection, domains, liveness (WCRT)
│   ├── SchedContext/            Scheduling contexts, seL4-MCS refills, SchedControl
│   ├── Capability/              CSpace operations, derivation tree, authority proofs
│   ├── IPC/                     Priority wait rings, donation, faults, cross-core IPC
│   ├── Lifecycle/               Untyped retype, carve and reset, thread suspend/resume
│   ├── Architecture/            VSpace (W^X), page tables, TLB/cache, decode, AArch64 primitives
│   ├── InformationFlow/         N-domain policy, projection, enforcement, NI proofs
│   ├── Concurrency/             Lock model, memory model, per-core runtime
│   └── CrossSubsystem.lean      Cross-subsystem invariant composition
├── Platform/
│   ├── Contract.lean            PlatformBinding typeclass and boundary contracts
│   ├── Boot.lean, Boot/         Boot sequence: root server, initial threads, IRQ nodes
│   ├── FFI.lean                 The Lean side of the HAL boundary
│   ├── Console.lean             Console binding: kept (debug build) or handed over (release)
│   ├── Exerciser.lean, Exerciser/  The allocation exerciser's deployment (QEMU heap gate)
│   ├── Sim/                     Simulation platform (permissive contracts for testing)
│   ├── RPi5/                    Raspberry Pi 5 (BCM2712, GIC-400, MMIO, boot VSpace)
│   └── QemuVirt/                QEMU `virt` binding and boot entry
├── Testing/                     Test harness, state builder, invariant checks, censuses
Main.lean                        Executable entry point
tests/                           Executable test suites + fixtures
rust/                            sele4n-types, sele4n-abi, sele4n-sys, sele4n-hal, sele4n-lean-runtime, sele4n-lean-boundary
```

每个子系统遵循 **Operations/Invariant 分离**：转换在 `Operations.lean`，证明在
`Invariant.lean`。统一的 `apiInvariantBundle` 把所有子系统不变量汇集为一个证明义
务。子系统地图见 [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) §5；按文件的完整
清单见 代码库地图。

## 与 seL4 的比较

| 特性 | seL4 | seLe4n |
|------|------|--------|
| **系统调用 ABI** | MCS 系统调用、调用标签、错误与故障载荷 | 相同的系统调用、相同的编号和按标签选择的调用，由一致性表逐行对照 seL4 17.0.0，以及 seL4 错误的载荷字；作为 seL4 代码的错误标签和其余调用是 WS-SX 的行 |
| **调度** | 带零星服务器补充的 MCS 调度上下文 | 相同的补充机制，并已证明守恒不变量和每窗口一个预算的上界（`refill_window_bound`）；计划提供带 EDF 根的分层 CBS（WS-CB） |
| **被动服务器** | SchedContext 捐赠 | 带 `donationChainAcyclic` 不变量的已验证捐赠 |
| **IPC** | 每个端点一条队列，经 TCB 链接 | 相同的形态：每个端点一个带 seL4 状态位的等待环，经 TCB 链接，并像 seL4-MCS 一样按优先级排序，可在任意位置 O(1) 移除，并已证明链接与幽灵队列一致 |
| **信息流** | 已配置系统各分区之间的非传递非干扰 | 可配置的 N 域策略、由 `enforcementBoundaryExtended_count` 固定的强制边界、每步一条非干扰定理，以及对每次授权解密的能力控制审计记录 |
| **有界延迟** | 无形式化 WCRT 上界 | `wcrtBound D L_max N B P = D × L_max + N × (B + P)`，在活性模块上证明 |
| **对象存储** | 位于物理地址、在其 untyped 内存中的对象 | 按对象 ID 索引的数组：一次查找或写入只是一个单元；CNode 与 seL4 一样是扁平槽位数组；线程、端点、通知、应答、调度上下文和 CNode 构建在其 untyped 范围内，其余种类在 WS-UC 中跟进 |
| **内存映射** | 内核不强制 W^X | 按帧强制 W^X 作为不变量；内存类型检查拒绝 RAM 的非缓存别名 |
| **证明** | Isabelle/HOL，经精化覆盖 C 代码 | Lean 4，与可执行转换放在一起；零 sorry/axiom（数量见上表） |
| **平台** | C 级 HAL | 带类型化边界契约的 `PlatformBinding` 类型类；一个 Rust 硬件层，其指令正在迁入 Lean（`AArch64Primitives`） |

## 许可证与第三方署名

seLe4n 本身采用 GNU General Public License v3.0 或更高版本（GPLv3+）授权；完整文本见 [`LICENSE`](../../../LICENSE)。第三方构建依赖（`cc`、`find-msvc-tools`、`shlex`，均为 `MIT OR Apache-2.0` 双重许可）按 MIT 选项使用；其上游版权声明和许可声明原文收录于 [`THIRD_PARTY_LICENSES.md`](../../../THIRD_PARTY_LICENSES.md)。内核二进制文件中不包含任何运行时链接的第三方代码——HAL 为 `#![no_std]`，仅使用 `core::*`。

例外的是 `rust/` 下的用户空间 crate `sele4n-types`, `sele4n-abi` 和 `sele4n-sys`：它们以及对它们的贡献均采用 MIT 许可证。

---

本文档翻译自 [English README](../../../README.md)。
