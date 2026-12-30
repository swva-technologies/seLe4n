# 为 seLe4n 做贡献

感谢您为 seLe4n 做贡献——这是一个面向生产、用 Lean 4 编写并带有机器检查证明的微内核。

---

🌐 [English](../../../CONTRIBUTING.md) | **简体中文** | [Español](../es/CONTRIBUTING.md) | [日本語](../ja/CONTRIBUTING.md) | [한국어](../ko/CONTRIBUTING.md) | [العربية](../ar/CONTRIBUTING.md) | [Français](../fr/CONTRIBUTING.md) | [Português](../pt-BR/CONTRIBUTING.md) | [Русский](../ru/CONTRIBUTING.md) | [Deutsch](../de/CONTRIBUTING.md) | [हिन्दी](../hi/CONTRIBUTING.md) | [Українська](../uk/CONTRIBUTING.md)

---

本文档是 [CONTRIBUTING.md](../../../CONTRIBUTING.md) 的翻译；如有出入，以英文版为准。

## 许可证

seLe4n 采用 [GNU 通用公共许可证 v3.0 或更高版本](../../../LICENSE) 授权。向本项目提交拉取请求或代码，即表示您同意您的贡献以相同的 GPL-3.0-or-later 许可证授权。您同时声明您有权以该许可证提交该贡献。

例外是 `rust/` 下的用户空间 crate `sele4n-types`、`sele4n-abi` 和 `sele4n-sys`：它们采用 MIT 许可证，您对它们的贡献将按各 crate 的 `LICENSE` 文件中的 MIT 许可证授权。

仅在构建时使用的 Rust 依赖采用 MIT/Apache-2.0 许可证，其署名见 [`THIRD_PARTY_LICENSES.md`](../../../THIRD_PARTY_LICENSES.md)。运行时的内核二进制文件不包含任何第三方 crate。

## 5 分钟贡献者路径

1. **工作流程与规范:** [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md)
2. **测试分层:** [`docs/TESTING_FRAMEWORK_PLAN.md`](../../../docs/TESTING_FRAMEWORK_PLAN.md)
3. **CI 策略:** [`docs/CI_POLICY.md`](../../../docs/CI_POLICY.md)
4. **项目范围与工作流:** [`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md)
5. **最新审计:** [`docs/audits/AUDIT_v0.30.11_COMPREHENSIVE.md`](../../../docs/audits/AUDIT_v0.30.11_COMPREHENSIVE.md)
6. **已登记债务:** [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md)

完整手册: [`docs/gitbook/README.md`](../../../docs/gitbook/README.md)

## 分支策略

- **切勿直接推送到 `main`。** 请创建功能分支并推送，由维护者通过 PR 合并。
- 每个分支只做一个连贯的部分。若某部分比预期更大，请在请求审查前将其拆分。
- 工作流标识写在提交信息和 PR 描述中，不写进标识符名称（参见 [`CLAUDE.md`](../../../CLAUDE.md) 中的“Internal-first naming”）。

## 预提交钩子（必需）

首次提交前，请安装预提交钩子：

```bash
./scripts/install_git_hooks.sh
```

该钩子用 `lake build <Module>` 构建每个改动的 `.lean` 模块，并拒绝任何引入 `sorry` 的提交。**不要用 `--no-verify` 绕过它**——如果它阻止了提交，请修复根本原因。

`scripts/setup_lean_env.sh` 会自动运行安装程序；CI 在自己的检出副本上运行 `./scripts/install_git_hooks.sh --check`，确认安装程序已完整执行，因此自动安装路径一旦退化，每个 PR 都会失败。

## 打开 PR 前的必需验证

```bash
./scripts/test_smoke.sh     # minimum gate (Tier 0-2)
./scripts/test_full.sh      # required for theorem/invariant changes (Tier 0-3)
```

涉及 Rust 的改动，还需运行完整的 Rust 验证（即 CI 和 `test_smoke.sh` 实际运行的内容——在基本的工作区测试之外，还包括 `--features std` 测试、ABI 一致性测试套件、`cargo fmt --check` 以及对所有目标运行的 clippy）：

```bash
./scripts/test_rust.sh
```

涉及 ABI 或解码层的改动，还需运行：

```bash
./scripts/test_abi_roundtrip.sh
./scripts/test_rust_conformance.sh
```

## 文件大小约定（2000 行上限）

生产 `.lean` 模块应当保持在 **2000 行**以内。这是一条准则，而非检查——有若干证明密集的模块超过了它（维护中的列表见 `docs/agent_guide/LARGE_FILES.md` 的“Known large files”）——当确需拆分时，做法是建立重新导出的中心文件加子模块（例如 `SeLe4n/Kernel/IPC/Invariant/Structural.lean`、`SeLe4n/Kernel/Capability/Invariant/Preservation.lean` 和 `SeLe4n/Kernel/Lifecycle/Operations.lean`）。中心文件只做导入和重新导出，因此拆分后现有的 `import` 语句无需改动即可继续使用。

如果您的改动使某个文件超过上限，请在同一个 PR 中规划拆分——[`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) 中的 WS-AN AN3-C / AN4-F / AN4-G 拆分展示了具体做法。

`CHANGELOG.md` 以及其他文档和历史内容不受此上限约束。

## PR 要求

- 写明推进的工作流；在提交正文中注明引发此次改动的审计或子任务，**不要**写进标识符名称。
- 范围限定为一个连贯的部分。
- 状态转换必须是确定性的（明确的成功或失败）。
- 不变式和定理的更新与实现的改动同步进行。
- 在同一个 PR 中同步文档——README、SPEC、GitBook、更新日志条目文件，以及在 Lean 源码改动时同步指标（`./scripts/sync_documentation_metrics.sh`）。
- 未更新 `scripts/website_link_manifest.txt` 前，不得重命名或删除网站所链接的路径（Tier 0 会检查）。
- 不得在 `SeLe4n/` 或 `Main.lean` 中引入 `sorry` / `axiom` / `native_decide`。
- 完整的检查清单见 [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md)。

## CI 安全说明（DOC-M08）

`.github/workflows/` 中的 CI 工作流只使用 `pull_request` 触发器（不使用 `pull_request_target`）。这是有意为之：`pull_request` 在 PR 的 HEAD 提交上运行工作流，且无法访问仓库机密，因此恶意 PR 无法窃取令牌。需要写权限的工作流（例如给发布打标签）位于各自受保护的工作流文件中，只在向受保护分支 `push` 时运行，并经人工审查。

新增工作流时，默认使用 `pull_request`。改用 `pull_request_target` 需要经过安全审查，并在 PR 描述中记录。
