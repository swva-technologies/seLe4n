# 快速入门指南

本指南从一台空机器开始，带您构建、运行并测试 seLe4n：一个用 Lean 4 编写、带有机器检查证明的微内核。

---

🌐 [English](../../../README.md#quick-start) | **简体中文** | [Español](../es/QUICKSTART.md) | [日本語](../ja/QUICKSTART.md) | [한국어](../ko/QUICKSTART.md) | [العربية](../ar/QUICKSTART.md) | [Français](../fr/QUICKSTART.md) | [Português](../pt-BR/QUICKSTART.md) | [Русский](../ru/QUICKSTART.md) | [Deutsch](../de/QUICKSTART.md) | [हिन्दी](../hi/QUICKSTART.md) | [Українська](../uk/QUICKSTART.md)

---

## 前提条件

- **操作系统：** Linux（推荐）、macOS 或 Windows 上的 WSL2
- **Git** 和兼容 **Bash** 的 shell
- **网络连接**，用于下载 Lean 工具链
- **足够的磁盘空间**，用于工具链和 `.lake/` 下的构建输出
- **可选：rustup**，仅用于 Rust crate 和内核的目标平台（`aarch64-unknown-none-softfloat`）

> **注意：** 无需预先安装 Lean。设置脚本会安装 elan，elan 再获取 `lean-toolchain` 指定的 Lean 版本。

## 第一步：克隆代码仓库

```bash
git clone https://github.com/swva-technologies/seLe4n.git
cd seLe4n
```

## 第二步：设置环境

```bash
./scripts/setup_lean_env.sh
```

该脚本会：

- 安装 Lean 的版本管理器 elan 以及 `lean-toolchain` 中的 Lean 版本（含 Lake）
- 安装 git 的 pre-commit 钩子（`scripts/install_git_hooks.sh`）
- 安装测试工具 shellcheck 和 ripgrep
- 若 `PATH` 中有 `rustup`，安装 `rust/rust-toolchain.toml` 固定的 Rust 工具链

不安装测试工具：

```bash
./scripts/setup_lean_env.sh --skip-test-deps
```

每个运行 `lake` 的 shell 都需要先执行：

```bash
source ~/.elan/env
```

## 第三步：构建项目

```bash
source ~/.elan/env && lake build
```

`lake build` 构建默认目标，即 `Main.lean` 和各测试可执行文件所能到达的一切。Lean 在构建时检查每一个证明；证明面中没有任何 `sorry` 或 `axiom`。首次构建比之后的增量构建耗时长得多。

默认目标到达不了的模块，`lake build` 不会构建。因此在提交 `.lean` 文件之前，请按名称构建其模块：

```bash
lake build SeLe4n.Kernel.Scheduler.Operations
```

## 第四步：运行跟踪工具

```bash
lake exe sele4n
```

该工具让若干场景走过内核：调度、能力、IPC、生命周期、信息流。其输出必须与 `tests/fixtures/main_trace_smoke.expected` 逐行一致；第 2 级会检查这一点。

## 第五步：运行测试

测试按级别（tier）组织；每一级包含之前各级，并在第一个失败处停止（`--continue` 收集全部失败）。

### 第 0–1 级：卫生检查与构建

```bash
./scripts/test_fast.sh
```

卫生门禁（命名、版本、网站链接、公理等）以及所有库、测试套件和门禁的完整构建。

### 第 0–2 级：冒烟测试（任何 PR 之前的最低要求）

```bash
./scripts/test_smoke.sh
```

再加上跟踪、确定性、负面状态套件、主机上的 Rust 测试，以及票据锁和启动表的预言机。

### 第 0–3 级：完整测试

```bash
./scripts/test_full.sh
```

再加上不变量锚点。修改定理、不变量或第 3 级锚点时需要。

### 第 0–4 级：夜间测试

```bash
NIGHTLY_ENABLE_EXPERIMENTAL=1 ./scripts/test_nightly.sh
```

再加上 QEMU 下的 SMP 验收和夜间候选项。

### Rust 与内核的目标平台

```bash
./scripts/test_rust.sh
./scripts/test_aarch64_cross_build.sh
```

`test_rust.sh` 在主机上构建并测试各 crate（含 fmt 和 clippy）；`test_aarch64_cross_build.sh` 为内核的真实目标构建。`rust/` 下有任何改动后两者都要运行：主机构建会去掉所有 `#[cfg(target_arch = "aarch64")]` 代码块。

## 项目结构

| 路径 | 内容 |
|---|---|
| `SeLe4n/Prelude.lean` | 类型化标识符、内核单子 |
| `SeLe4n/Machine.lean` | 机器状态原语 |
| `SeLe4n/Model/` | 对象类型、系统状态、对象存储、启动构建器 |
| `SeLe4n/Kernel/Scheduler/` | 调度器转换、按优先级的运行队列、活性 |
| `SeLe4n/Kernel/SchedContext/` | 调度上下文：预算、补充、释放队列 |
| `SeLe4n/Kernel/Capability/` | CSpace：查找、mint、复制、移动、删除、撤销 |
| `SeLe4n/Kernel/IPC/` | 端点与通知 IPC、等待环、能力传递 |
| `SeLe4n/Kernel/Lifecycle/` | 线程挂起与恢复、retype、清理 |
| `SeLe4n/Kernel/Architecture/` | ARM64 页表、异常、中断、TLB 与缓存、寄存器与系统调用解码 |
| `SeLe4n/Kernel/InformationFlow/` | 安全标签、投影、非干扰 |
| `SeLe4n/Kernel/Concurrency/` | 锁、内存模型、SMP 假设 |
| `SeLe4n/Kernel/API.lean` | 内核公共接口与系统调用分派 |
| `SeLe4n/Platform/` | 平台契约、启动、Raspberry Pi 5 与 QEMU `virt` 绑定、Lean↔Rust 桥接 |
| `SeLe4n/Testing/` | 测试工具与状态构建器 |
| `tests/` | 可执行测试套件与夹具 |
| `rust/` | 内核硬件层、Lean 运行时、用户态 crate |

文件系统才是权威清单；完整地图见 [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) §5。

### Operations/Invariant 分离

每个内核子系统都把可执行转换（`Operations.lean`）与其机器检查的保持性证明（`Invariant.lean`）分开。两个文件都可以只是一个导入节点，汇集同名目录下的子模块。

## 编辑器设置

### VS Code

1. 安装 [Lean 4 扩展](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4)
2. 在 VS Code 中打开项目目录
3. 扩展从 `lean-toolchain` 读取工具链，并在 InfoView 中显示证明状态

### Neovim

Neovim 用户可使用功能相近的 [lean.nvim](https://github.com/Julian/lean.nvim)。

## pre-commit 钩子

设置脚本会安装该钩子。手动安装与检查：

```bash
./scripts/install_git_hooks.sh
./scripts/install_git_hooks.sh --check
```

该钩子会：

1. 用 `lake build <模块.路径>` 构建每个已暂存的 `.lean` 模块
2. 拒绝已暂存内容中的 `sorry`
3. 基于 **git 索引** 运行命名门禁（先暂存，再运行第 0 级）
4. 在暂存了带版本号的文件时检查版本同步

切勿用 `--no-verify` 绕过它。

## 下一步

1. **概览** — [README](README.md)：架构、现状以及与 seL4 的比较
2. **工作流程** — [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md)：命令、规则和 PR 检查清单
3. **手册** — [`docs/gitbook/README.md`](../../../docs/gitbook/README.md)：架构、证明以及通往硬件之路
4. **参与贡献** — [贡献指南](CONTRIBUTING.md)

## 常见问题

### 找不到 `elan` 或 `lake`

```bash
source ~/.elan/env
```

把这一行加入 `~/.bashrc` 或 `~/.zshrc`，让每个新 shell 都能使用。

### Lean 版本不对

```bash
elan show
```

当前工具链必须是 `lean-toolchain` 指定的那个。否则：

```bash
elan override set "$(cat lean-toolchain)"
```

### 切换分支后构建失败

```bash
lake clean
lake build
```

这会丢弃 `.lake/build` 下的构建输出并重新构建。

### 缺少 Rust 目标

```bash
cd rust
rustup target add aarch64-unknown-none-softfloat
```

`rust/rust-toolchain.toml` 只在 `rust/` 内生效；请在该目录中运行 cargo，切勿在根目录用 `--manifest-path`。

---

> 本文翻译自[英文 README](../../../README.md#quick-start) 的快速入门以及 [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) 的部分内容。如有出入，以英文版为准。
