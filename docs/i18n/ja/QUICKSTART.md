# クイックスタートガイド

このガイドは、何もないマシンから、seLe4n をビルドし、実行し、テストするまでを案内します。seLe4n は Lean 4 で書かれ、機械検査済みの証明を持つマイクロカーネルです。

---

🌐 [English](../../../README.md#quick-start) | [简体中文](../zh-CN/QUICKSTART.md) | [Español](../es/QUICKSTART.md) | **日本語** | [한국어](../ko/QUICKSTART.md) | [العربية](../ar/QUICKSTART.md) | [Français](../fr/QUICKSTART.md) | [Português](../pt-BR/QUICKSTART.md) | [Русский](../ru/QUICKSTART.md) | [Deutsch](../de/QUICKSTART.md) | [हिन्दी](../hi/QUICKSTART.md) | [Українська](../uk/QUICKSTART.md)

---

## 前提条件

- **OS:** Linux（推奨）、macOS、または Windows 上の WSL2
- **Git** と **Bash** 互換のシェル
- Lean ツールチェーンをダウンロードするための**インターネット接続**
- ツールチェーンと `.lake/` 以下のビルド出力のための**空きディスク容量**
- **任意: rustup**。Rust クレートとカーネルのターゲット（`aarch64-unknown-none-softfloat`）にのみ必要

> **注意:** Lean を事前にインストールする必要はありません。セットアップスクリプトが elan をインストールし、elan が `lean-toolchain` の指定する Lean のバージョンを取得します。

## ステップ 1: リポジトリをクローンする

```bash
git clone https://github.com/swva-technologies/seLe4n.git
cd seLe4n
```

## ステップ 2: 環境をセットアップする

```bash
./scripts/setup_lean_env.sh
```

このスクリプトは:

- Lean のバージョン管理ツール elan と、`lean-toolchain` の Lean（Lake を含む）をインストールします
- git の pre-commit フック（`scripts/install_git_hooks.sh`）をインストールします
- テスト用ツール shellcheck と ripgrep をインストールします
- `PATH` に `rustup` があれば、`rust/rust-toolchain.toml` が固定する Rust ツールチェーンをインストールします

テスト用ツールなしの場合:

```bash
./scripts/setup_lean_env.sh --skip-test-deps
```

`lake` を実行するシェルでは、まず次を実行します:

```bash
source ~/.elan/env
```

## ステップ 3: プロジェクトをビルドする

```bash
source ~/.elan/env && lake build
```

`lake build` はデフォルトのターゲット、つまり `Main.lean` とテスト実行ファイルから到達するすべてをビルドします。Lean はビルド中にすべての証明を検査し、証明面には `sorry` も `axiom` もありません。初回のビルドは、その後の差分ビルドよりかなり時間がかかります。

デフォルトのターゲットから到達しないモジュールを `lake build` はビルドしません。そのため、`.lean` ファイルをコミットする前に、そのモジュールを名前でビルドしてください:

```bash
lake build SeLe4n.Kernel.Scheduler.Operations
```

## ステップ 4: トレースハーネスを実行する

```bash
lake exe sele4n
```

ハーネスはスケジューリング、ケイパビリティ、IPC、ライフサイクル、情報フローのシナリオをカーネルに通します。出力は `tests/fixtures/main_trace_smoke.expected` と 1 行ずつ一致しなければならず、Tier 2 がそれを検査します。

## ステップ 5: テストを実行する

テストは段階（Tier）に分かれています。各段階はそれより前の段階を含み、最初の失敗で止まります（`--continue` ですべての失敗を集めます）。

### Tier 0–1: 衛生検査とビルド

```bash
./scripts/test_fast.sh
```

衛生ゲート（命名、バージョン、Web サイトのリンク、公理など）と、すべてのライブラリ、スイート、ゲートの完全なビルド。

### Tier 0–2: スモークテスト（PR 前の最低限）

```bash
./scripts/test_smoke.sh
```

トレース、決定性、ネガティブ状態スイート、ホスト上の Rust テスト、チケットロックとブートテーブルのオラクルが加わります。

### Tier 0–3: フルテスト

```bash
./scripts/test_full.sh
```

不変条件のアンカーが加わります。定理、不変条件、Tier 3 のアンカーを変更するときに必要です。

### Tier 0–4: ナイトリーテスト

```bash
NIGHTLY_ENABLE_EXPERIMENTAL=1 ./scripts/test_nightly.sh
```

QEMU 上の SMP 受け入れ検査とナイトリー候補が加わります。

### Rust とカーネルのターゲット

```bash
./scripts/test_rust.sh
./scripts/test_aarch64_cross_build.sh
```

`test_rust.sh` はホストでクレートをビルドしてテストし（fmt と clippy を含む）、`test_aarch64_cross_build.sh` はカーネルの実ターゲット向けにビルドします。`rust/` 以下を変更したら両方を実行してください。ホストのビルドは `#[cfg(target_arch = "aarch64")]` のブロックをすべて落とします。

## プロジェクト構成

| パス | 内容 |
|---|---|
| `SeLe4n/Prelude.lean` | 型付き識別子、カーネルのモナド |
| `SeLe4n/Machine.lean` | マシン状態のプリミティブ |
| `SeLe4n/Model/` | オブジェクト型、システム状態、オブジェクトストア、ブートビルダー |
| `SeLe4n/Kernel/Scheduler/` | スケジューラの遷移、優先度ごとの実行キュー、活性 |
| `SeLe4n/Kernel/SchedContext/` | スケジューリングコンテキスト: 予算、リフィル、リリースキュー |
| `SeLe4n/Kernel/Capability/` | CSpace: 参照、mint、コピー、移動、削除、取り消し |
| `SeLe4n/Kernel/IPC/` | エンドポイントと通知の IPC、待ちリング、ケイパビリティ転送 |
| `SeLe4n/Kernel/Lifecycle/` | スレッドの中断と再開、retype、後始末 |
| `SeLe4n/Kernel/Architecture/` | ARM64 のページテーブル、例外、割り込み、TLB とキャッシュ、レジスタとシステムコールのデコード |
| `SeLe4n/Kernel/InformationFlow/` | セキュリティラベル、射影、非干渉 |
| `SeLe4n/Kernel/Concurrency/` | ロック、メモリモデル、SMP の前提 |
| `SeLe4n/Kernel/API.lean` | カーネルの公開インタフェースとシステムコールのディスパッチ |
| `SeLe4n/Platform/` | プラットフォーム契約、起動、Raspberry Pi 5 と QEMU `virt` のバインディング、Lean↔Rust ブリッジ |
| `SeLe4n/Testing/` | テストハーネスと状態ビルダー |
| `tests/` | 実行可能なテストスイートとフィクスチャ |
| `rust/` | カーネルのハードウェア層、Lean ランタイム、ユーザー空間クレート |

ファイルシステムが正式な一覧です。完全な地図は [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) §5 にあります。

### Operations/Invariant 分離

カーネルの各サブシステムは、実行可能な遷移（`Operations.lean`）と、その機械検査済みの保存証明（`Invariant.lean`）を分けています。どちらのファイルも、同名ディレクトリのサブモジュールを取り込むだけのノードであってかまいません。

## エディタの設定

### VS Code

1. [Lean 4 拡張機能](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4)をインストールします
2. VS Code でプロジェクトのディレクトリを開きます
3. 拡張機能は `lean-toolchain` からツールチェーンを読み、InfoView に証明状態を表示します

### Neovim

Neovim には、同様の機能を持つ [lean.nvim](https://github.com/Julian/lean.nvim) があります。

## pre-commit フック

セットアップスクリプトがフックをインストールします。手動でのインストールと確認:

```bash
./scripts/install_git_hooks.sh
./scripts/install_git_hooks.sh --check
```

フックは:

1. ステージされた各 `.lean` モジュールを `lake build <Module.Path>` でビルドします
2. ステージされた内容の `sorry` を拒否します
3. **git のインデックス**に対して命名ゲートを実行します（先にステージしてから Tier 0 を実行してください）
4. バージョンを持つファイルがステージされたとき、バージョンの一致を確認します

`--no-verify` で迂回してはいけません。

## 次のステップ

1. **概要** — [README](README.md): アーキテクチャ、現状、seL4 との比較
2. **作業の流れ** — [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md): コマンド、ルール、PR チェックリスト
3. **ハンドブック** — [`docs/gitbook/README.md`](../../../docs/gitbook/README.md): アーキテクチャ、証明、ハードウェアへの道筋
4. **貢献** — [貢献ガイド](CONTRIBUTING.md)

## よくある問題

### `elan` や `lake` が見つからない

```bash
source ~/.elan/env
```

この行を `~/.bashrc` か `~/.zshrc` に加えると、新しいシェルで毎回有効になります。

### Lean のバージョンが違う

```bash
elan show
```

有効なツールチェーンは `lean-toolchain` が指定するものでなければなりません。違う場合:

```bash
elan override set "$(cat lean-toolchain)"
```

### ブランチを切り替えた後にビルドが失敗する

```bash
lake clean
lake build
```

`.lake/build` 以下のビルド出力を捨てて、ビルドし直します。

### Rust のターゲットがない

```bash
cd rust
rustup target add aarch64-unknown-none-softfloat
```

`rust/rust-toolchain.toml` は `rust/` の中でだけ有効です。cargo はそこで実行し、ルートから `--manifest-path` で実行してはいけません。

---

> この文書は、[英語版 README](../../../README.md#quick-start) のクイックスタートと [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) の一部を翻訳したものです。食い違いがある場合は英語版が優先します。
