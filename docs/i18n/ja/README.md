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
  Lean 4 で記述され、機械検証済み証明を備えたマイクロカーネル。
  <a href="https://sel4.systems">seL4</a> アーキテクチャに着想を得た設計。初のハードウェアターゲット：
  <strong>Raspberry Pi 5</strong>。
</p>
<p align="center">
  <div align="center">
    以下の協力のもと丁寧に開発されています：
  </div>
  <div align="center">
    claude :robot: :heart: :robot: codex
  </div>
  <div align="center">
    <strong>このカーネルの性質をご理解の上ご利用ください</strong>
  </div>
</p>

<p align="center">
  <a href="../../../README.md">English</a> ·
  <a href="../zh-CN/README.md">简体中文</a> ·
  <a href="../es/README.md">Español</a> ·
  **日本語** ·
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

## seLe4n とは

seLe4n は Lean 4 でゼロから構築されたマイクロカーネルです。カーネルのすべての
遷移は実行可能な純粋関数であり、すべての不変条件は Lean のカーネルが検査しま
す。本番の証明面には `sorry` も `axiom` もありません。同じ Lean コードがネイティ
ブコードにコンパイルされ、小さなハードウェア層とともに、ターゲット上で起動する
カーネルイメージにリンクされます。この層は現在 Rust で書かれており、Lean へ移行
中です（下の「進行中の作業」を参照）。

本プロジェクトは seL4 のケイパビリティベースのセキュリティモデルと、ますます
seL4 のユーザーから見える ABI そのものを保ちながら、Lean を使ってより多くを証明
し、seL4 が隙間を残す箇所を強化します。完全な仕様は
[`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md) です。以下の項目はその
仕様への入口です。

### seL4 の ABI

- **seL4-MCS のシステムコール** — MCS の 11 個のシステムコール（`Call` …
  `Yield`）を、seL4 と同じ番号で `x7` に置きます。操作は、システムコール、呼び出
  したケイパビリティの型、メッセージラベルから選ばれます
  （`Syscall.selectOperation`）。seL4 と同じです
- **seL4 のエラーとフォールトのペイロード** — `LookupFault`、seL4 のメッセージ
  レジスタ順に並ぶエラーフレームのペイロードワード、受信側のケイパビリティフォー
  ルト、`Restart` 状態、追加ケイパビリティとして渡されるケイパビリティ引数、そし
  てケイパビリティ内に保持されるガードと単一の `resolveAddressBits`
- **seL4 の呼び出し** — CNode、untyped の retype とリセット、フレームとページテ
  ーブル、ASID の制御と ASID プール（プールの削除を含む）、キャッシュ保守と
  `GetAddress`、IRQ、スケジューリングコンテキストの呼び出し、そして優先度、アドレ
  ス空間、IPC バッファ、サスペンド、レジューム、通知、タイムアウトエンドポイントの
  TCB 呼び出しを、seL4 のラベルで提供します。各呼び出しは seL4 が検査する権限を検
  査します（seL4 が検査しない場合は検査しません）。適合表
  [`SeLe4n/Testing/Sel4ConformanceTable.lean`](../../../SeLe4n/Testing/Sel4ConformanceTable.lean)
  は seL4 のシステムコールと呼び出しラベルごとに 1 行を持ち、seLe4n での状態を記し
  ます。`sel4LabelRows_agree` がそれをカーネルと照合します
- seL4 ABI の残りの作業は進行中のワークストリーム WS-SX です。seL4 のスレッド状
  態、タイムアウトフォールトの配送（タイムアウトハンドラのスロットと
  `TCB_SetTimeoutEndpoint` はすでにあります）、seL4 のコードとしてのエラーラベル、
  残りの TCB とドメインの呼び出しです。その行は
  [`docs/planning/SEL4_ABI_FIDELITY_PLAN.md`](../../../docs/planning/SEL4_ABI_FIDELITY_PLAN.md)
  にあります

### スケジューリングとリアルタイム

- **ケイパビリティとしてのスケジューリングコンテキスト** — CPU 時間はカーネル
  オブジェクトです。`SchedContext` は seL4-MCS の予算、周期、リフィルを持ち、コア
  の `SchedControl` 権限を通じて設定され、ケイパビリティでスレッドに結び付けら
  れます。その不変条件（`budgetWithinBounds`、`refillsConserved`）は最上位の束に
  含まれます。帯域の隔離は `refill_window_bound` です。コンテキストは一周期のど
  の窓でも予算を超えて実行されません。これは seL4-MCS のスライディングウィンド
  ウ保証です。逆方向（受け入れられたサーバーは毎窓その予算を受け取る）を加える、
  EDF ルートを持つ階層型定帯域スケジューラは、計画中のワークストリーム WS-CB で
  す（[`docs/planning/HIERARCHICAL_CBS_PLAN.md`](../../../docs/planning/HIERARCHICAL_CBS_PLAN.md)）
- **パッシブサーバー** — サーバーは IPC 中にクライアントが提供するスケジューリン
  グコンテキストで動作します。`donationChainAcyclic` が循環的な提供を排除します
- **定数時間のスケジューリング** — seL4 と同じく、ドメインと優先度ごとに一つの実行可能
  キューとビットマップ。スレッドの選択、追加、削除は一定の手数で終わり、選ばれるのが最高
  優先度のスレッドであることが証明されています
  （`chooseThreadEffectiveOnCore_selects_highest`）
- **有界な遅延** — 最悪応答時間のパラメトリックな上界
  `wcrtBound D L_max N B P = D × L_max + N × (B + P)`
  （`bounded_scheduling_latency_exists`、コアごとの形もあり）。
  `SeLe4n/Kernel/Scheduler/Liveness/` のモジュール上で証明されています

### カーネルオブジェクトとメモリ

- **untyped メモリから切り出されるオブジェクト** — retype は untyped ケイパビリ
  ティの領域からオブジェクトを切り出し、untyped のリセットは seL4 と同じです（子を
  持たないケイパビリティの次の retype の前に、領域をプリエンプト可能に消去しま
  す）。スレッド、エンドポイント、通知、応答、スケジューリングコンテキスト、CNode
  はその untyped 自身の範囲内に構築されるため（`carvesIntoRange`）、切り出しにカ
  ーネルヒープは不要です。残りの種類もそこへ移し、カーネルのヒープ検査
  （`CarveRequest.heapAdmitted`）を廃止することが、進行中のワークストリーム WS-UC
  の残りです
- **カーネルエントリは何も割り当てない** — コンパイルされたシステムコール、フォ
  ールト、割り込みのエントリはヒープ割り当てを行いません。retype の切り出しが割り
  当てるのは多くても新しいオブジェクト自身のセルだけで、untyped の範囲内に構築さ
  れる種類では何も割り当てません。QEMU のヒープゲート
  （`scripts/test_qemu_heap_allocations_per_syscall.sh`）は起動したイメージ上で全
  エントリを計測し、それ以外の値で失敗します
- **データ構造** — オブジェクトストアはオブジェクト ID で添字付けされた配列
  （`ObjectStore`）で、参照も書き込みも 1 セルに触れるだけです。各アドレス空間の
  マッピングはその変換テーブルにあり、カーネルがそれを辿りその場で書き込みます。
  CNode は seL4 と同じく `2^radix` 個のスロットの平坦な配列です。実行キュー、エン
  ドポイントと通知のキュー、応答待ちは TCB を通じて連結されたリングで、それぞれに、
  リンクとの一致が証明されたゴーストの抽象キューがあります。エンドポイントは 1 つ
  の待ちリングと seL4 の状態ビット（送信側と受信側のどちらが待っているか）で、待ち
  手は seL4-MCS と同じく優先度順に並びます（`WaitRing.insertByPriority`）
- **書き込みの前に検査** — カーネルの操作は最初の書き込みの前にすべての拒否を決
  めるため、拒否された呼び出しは何も変えません。コンパイルされたカーネルは書き込み
  をまたいで古い状態を保持することがなく、状態保持ゲート
  （`tests/StateHoldGate.lean`）がそのような保持をすべて拒否します
- **スロットで連結されたケイパビリティ導出木** — 各スロットは親、最初の子、兄弟
  へのリンク（seL4 のマッピングデータベース）を持ち、木との一致が証明されていま
  す。削除、取り消し（seL4 の `cteRevoke` ループ）、スロットの転送はリンクをたど
  ります
- **VSpace** — フレームごとに W^X を強制する ARMv8 ページテーブルと、RAM の非キ
  ャッシュエイリアスを拒否するメモリタイプ検査

### セキュリティと検証

- **N ドメインの情報フロー** — 任意の数のセキュリティドメインにわたるパラメータ
  化されたフローポリシー。長さを `enforcementBoundaryExtended_count` が固定する強
  制境界（コアごとの境界は `enforcementBoundaryPerCore_count`）。
  `NonInterferenceStep` の各コンストラクタに対する非干渉定理（カーネルによる IPC
  バッファへの書き込みを通るフローはまだ対象外です。
  [`docs/CLAIM_EVIDENCE_INDEX.md`](../../../docs/CLAIM_EVIDENCE_INDEX.md) §4 を参照）。
  そして `auditTrail` ケイパビリティで読む、有界でフェイルクローズドな機密解除の監
  査記録
- **合成された証明層** — `proofLayerInvariantBundle`
  （`SeLe4n/Kernel/Architecture/Invariant.lean`）は、各サブシステムの不変条件の束
  （スケジューラ、ケイパビリティ、IPC とそのスケジューラとの結合、ライフサイク
  ル、VSpace、サブシステム横断、TLB と命令キャッシュの一貫
  性、TLB シュートダウン、機密解除の監査ログ、そして連結構造それぞれとそのゴース
  トの一致）を一つの義務にまとめ、起動からすべての操作を通じて保ちます
- **マルチコア** — コアごとのスケジューリング、コア間の IPC と起床、そして起動元
  ごとのレーンで行う TLB シュートダウン。seL4 の SMP カーネルが大きなロックの下で
  動くように、すべてのカーネルエントリは 1 つのチケットロックの下で動きます。証明
  は `maxCoreCount` までの任意のコア数で成り立ち（`numCores_pos`、
  `numCores_le_max`）、両方のデプロイメントは 4 コアで動きます。SMP の仕上げのワ
  ークストリーム（WS-SM）が進行中です
- **検査済みのビルダーからの起動** — 起動は `IntermediateState` 上の `Builder`
  操作で初期状態を組み立てます。各操作は状態の不変条件の証拠を伴い、その後で組み立
  てた状態を導入します。起動時の検査は、それを破るプラットフォーム設定を拒否します

## 進行中の作業

以下の各項目は、この README が述べている内容の一部を変えます。状態は
[`docs/agent_guide/WORKSTREAM_CONTEXT.md`](../../../docs/agent_guide/WORKSTREAM_CONTEXT.md)
と [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) にあります。

- **ハードウェア層の Lean への移行** — カーネルのシステム命令は、Lean が生成する C
  コードのインラインプリミティブになります
  （`SeLe4n/Kernel/Architecture/AArch64Primitives.lean`。これまでに TLB 保守とコ
  ア番号）。起動は変換テーブルを Lean で計算します（`BootTranslation.lean`）。目標
  は、アーキテクチャ、割り込みコントローラ、タイマ、ボードのインタフェースの背後に
  ある Rust を含まないカーネルイメージで、カーネルを他のハードウェアへ移せるように
  します。Rust はユーザー空間のラッパークレートに残ります。インタフェースは
  [`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`](../../../docs/planning/HYPERVISOR_SUPPORT_PLAN.md) §4
  にあります
- **すべてのオブジェクトを untyped メモリに**（WS-UC）— 残りの種類は untyped の範
  囲に移り、オブジェクト ID は 32 ビットのワードになり、カーネルのヒープ検査はなく
  なります
  （[`docs/planning/UNTYPED_BACKED_CELLS_PLAN.md`](../../../docs/planning/UNTYPED_BACKED_CELLS_PLAN.md)）
- **seL4 ABI の残り**（WS-SX）— タイムアウトフォールトの配送、seL4 のスレッド状態、
  seL4 のコードとしてのエラーラベル、レジスタと設定の TCB 呼び出し、ドメインの呼び
  出し。その後ワークストリームを閉じます
- **Odo のための仮想化**（WS-VZ）— EL2 で動くカーネル（ホスト拡張を持つコアでは v0.38.18 から実現済み）、ステージ 2 変換の下のゲストアドレス空間（記述子は
  `SeLe4n/Kernel/Architecture/Stage2Descriptor/` でモデル化済み）、仮想 CPU、ゲス
  トの退出、仮想割り込みと時間、そしてカーネルが所有する Arm SMMUv3 の背後のデバ
  イス
  （[`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`](../../../docs/planning/HYPERVISOR_SUPPORT_PLAN.md)）
- **コア数を起動時に読む** — 証明はすでに任意の数で成り立ちます。デプロイメントは
  まだ 4 に固定しています
- **その後、この順で** — エントリをまたいで保たれる不変条件（WS-PK、
  [`INVARIANT_ACROSS_ENTRIES_PLAN.md`](../../../docs/planning/INVARIANT_ACROSS_ENTRIES_PLAN.md)）、
  階層型の定帯域サーバー（WS-CB）、キャッシュを観測しないデバイスのための非キャッ
  シュ RAM（WS-UR）、そしてすべてのカーネルエントリの証明済みの時間上界（WS-ET、
  [`ENTRY_TIME_BOUND_PLAN.md`](../../../docs/planning/ENTRY_TIME_BOUND_PLAN.md)）

## 現在の状態

| 項目 | 値 |
|------|-----|
| **Lean ツールチェーン** | `v4.37.1` |
| **Rust クレート** | `sele4n-types`、`sele4n-abi`、`sele4n-sys`（ユーザー空間ラッパー）、`sele4n-hal`（カーネルのハードウェア層とイメージ）、`sele4n-lean-runtime`（Lean でコンパイルしたコードがリンクする独立ランタイム）、そしてホストテスト `sele4n-lean-boundary` |
| **ターゲットハードウェア** | Raspberry Pi 5 (BCM2712 / ARM Cortex-A76 / ARMv8-A) |
| **起動レーン** | すべての QEMU レーンは、まず [rpi5_machine](https://github.com/swva-technologies/rpi5_machine) の `raspi5b` マシンで Raspberry Pi 5 イメージを起動し、次に QEMU の `virt` で `virt` イメージを起動します。`scripts/rpi5_bench.sh` は CI が作ったイメージを実機のボードで起動します |
| **ワークストリーム** | 開いている各ワークストリームの状態：[`docs/agent_guide/WORKSTREAM_CONTEXT.md`](../../../docs/agent_guide/WORKSTREAM_CONTEXT.md)。索引と負債台帳：[`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) |
| **監査** | [`docs/audits/`](../../../docs/audits/README.md) — 現在の監査の成果物。以前の監査はアーカイブ済み |
| **コードベースマップ** | `codebase_map.json`、機械可読な宣言インベントリ。コミットはされません。CI が `main` へのプッシュごとに `codebase-map` アーティファクトとして公開します |

現在のバージョンとコードの数値は[英語版 README](../../../README.md#current-state)にあります。

## クイックスタート

```bash
./scripts/setup_lean_env.sh    # install the Lean toolchain and test dependencies
source ~/.elan/env
lake build                     # build the default targets
lake exe sele4n                # run the trace harness
./scripts/test_smoke.sh        # hygiene + build + trace + negative-state
```

`lake build` がビルドするのは `Main.lean` とテスト実行ファイルから到達できるもの
だけです。`.lean` ファイルをコミットする前に、そのモジュールを名前でビルドしてく
ださい（`lake build <Module.Path>`）。作業手順の全体は
[`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md)、すべての貢献者が従う規則は
[`CLAUDE.md`](../../../CLAUDE.md) にあります。

## ドキュメント

| まずここから | 次に |
|--------------|------|
| [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) — 作業手順、検証、PR チェックリスト | [`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md) — 仕様とマイルストーン |
| [`docs/gitbook/README.md`](../../../docs/gitbook/README.md) — ハンドブック全体 | [`docs/spec/SEL4_SPEC.md`](../../../docs/spec/SEL4_SPEC.md) — seL4 の参照意味論 |
| [`docs/CLAIM_EVIDENCE_INDEX.md`](../../../docs/CLAIM_EVIDENCE_INDEX.md) — 公開された各主張と、それを支える検査 | [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) — 先送りされた各項目とその担当者 |
| [`CONTRIBUTING.md`](../../../CONTRIBUTING.md) — 貢献の手順 | [`CHANGELOG.md`](../../../CHANGELOG.md) — [`docs/changelog/`](../../../docs/changelog/) にあるバージョンごとの項目の索引 |

## 検証コマンド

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

PR の前には少なくとも `test_smoke.sh` を、定理・不変条件・Tier 3 アンカーを変更
したときは `test_full.sh` を実行してください。各ティアは最初に失敗した検査で止ま
ります。`--continue` を渡すと、すべての失敗を一度に集められます。

`rust/` 以下を変更したら、Rust の **両方の** レーンを実行してください。両者は同
じクレートの互いに素な半分を扱います。ホストでは
`#[cfg(target_arch = "aarch64")]` ブロックがすべて rustc や clippy に見える前に
取り除かれるため、ホストのレーンは HAL の大部分を占める条件付きブロック、`asm!`
箇所、`.S` ソースを見られません。クロスレーンは `sele4n-hal` を
`aarch64-unknown-none-softfloat` 向けに両プロファイルでビルドし、アセンブリソー
スが実際にアセンブルされたことを確かめ、クロスターゲットを lint し、release オ
ブジェクトを逆アセンブルして FP/SIMD レジスタを使っていないことを証明します。
QEMU レーンは初回に `scripts/setup_rpi5_machine.sh` で固定されたコミットの
rpi5_machine をビルドします。前提条件が欠けたレーンは成功ではなく NOT RUN と報告
されます。完全な一覧は [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) にあります。

テストベンチは実機のボードを操作します。ボードは隣のコンピュータからネットワーク
で起動し、デバッグ UART に出力し、スマートプラグから給電されるため、実行に人がボ
ードのそばにいる必要はありません。`scripts/rpi5_bench_host_setup.sh` がそのコンピ
ュータを一度だけ設定し、`scripts/rpi5_bench_eeprom.sh` がボードのブートローダを設
定します。使い方は `scripts/rpi5_bench.sh` の冒頭にあります。リリースビルド（HAL の
機能 `kernel_console` なし）は何も出力せず、ボードのデバッグポートをユーザープログ
ラムに渡します。テストイメージはすべて、そのポートを保持するデバッグビルドです。

## アーキテクチャ

seLe4n は層状の契約として構成され、それぞれが実行可能な遷移と、機械検査された
不変条件保存の証明を持ちます。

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

## ソースの構成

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

各サブシステムは **Operations/Invariant 分離** に従います。遷移は
`Operations.lean`、証明は `Invariant.lean` にあります。統一された
`apiInvariantBundle` が、すべてのサブシステムの不変条件を一つの証明義務にまとめ
ます。サブシステムの地図は [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) §5、
ファイル単位の完全なインベントリは
コードベースマップ を参照してください。

## seL4 との比較

| 機能 | seL4 | seLe4n |
|------|------|--------|
| **システムコール ABI** | MCS のシステムコール、呼び出しラベル、エラーとフォールトのペイロード | 同じシステムコール、同じ番号、ラベルで選ぶ呼び出し。適合表が 1 行ずつ seL4 17.0.0 と照合し、seL4 のエラーのペイロードワードも同じです。seL4 のコードとしてのエラーラベルと残りの呼び出しは WS-SX の行です |
| **スケジューリング** | 散発サーバーのリフィルを持つ MCS スケジューリングコンテキスト | 同じリフィル機構。保存の不変条件と、一窓あたり一予算の上界（`refill_window_bound`）が証明済み。EDF ルートを持つ階層型 CBS を計画中（WS-CB） |
| **パッシブサーバー** | SchedContext の提供 | 不変条件 `donationChainAcyclic` を持つ検証済みの提供 |
| **IPC** | エンドポイントごとに 1 本のキュー、TCB を通じて連結 | 同じ形です。エンドポイントごとに seL4 の状態ビットを持つ 1 つの待ちリングがあり、TCB を通じて連結され、seL4-MCS と同じく優先度順で、任意の位置から O(1) で除去でき、ゴーストキューとのリンクの一致が証明済みです |
| **情報フロー** | 設定されたシステムのパーティション間の非推移的な非干渉 | 設定可能な N ドメインポリシー、`enforcementBoundaryExtended_count` で固定される強制境界、ステップごとの非干渉定理、承認された各機密解除に対するケイパビリティ制御の監査記録 |
| **有界な遅延** | 形式的な WCRT 上界はない | `wcrtBound D L_max N B P = D × L_max + N × (B + P)`。活性モジュール上で証明 |
| **オブジェクトストア** | 物理アドレス上、その untyped のメモリ内のオブジェクト | オブジェクト ID で添字付けされた配列。参照も書き込みも 1 セル。CNode は seL4 と同じく平坦なスロット配列。スレッド、エンドポイント、通知、応答、スケジューリングコンテキスト、CNode は untyped の範囲内に構築され、残りの種類は WS-UC で続きます |
| **メモリマッピング** | カーネルは W^X を強制しない | フレームごとの W^X を不変条件として強制。メモリタイプ検査が RAM の非キャッシュエイリアスを拒否 |
| **証明** | Isabelle/HOL、C に対する詳細化 | Lean 4、実行可能な遷移と同じ場所。sorry/axiom ゼロ（件数は上の表） |
| **プラットフォーム** | C レベルの HAL | 型付き境界契約を持つ `PlatformBinding` 型クラス。命令が Lean へ移行中の Rust のハードウェア層（`AArch64Primitives`） |

## ライセンスとサードパーティの帰属表示

seLe4n 本体は GNU General Public License v3.0 以降（GPLv3+）の下でライセンスされています。全文は [`LICENSE`](../../../LICENSE) を参照してください。サードパーティのビルド依存関係（`cc`、`find-msvc-tools`、`shlex`。いずれも `MIT OR Apache-2.0` のデュアルライセンス）は MIT の選択肢の下で使用しており、それらの上流の著作権表示および許諾表示は [`THIRD_PARTY_LICENSES.md`](../../../THIRD_PARTY_LICENSES.md) に原文のまま転載しています。カーネルバイナリには実行時にリンクされるサードパーティのコードは一切含まれていません ―― HAL は `#![no_std]` であり、`core::*` のみを使用します。

例外は `rust/` 以下のユーザー空間クレート `sele4n-types`, `sele4n-abi`、`sele4n-sys` で、これらとこれらへの貢献は MIT ライセンスの下にあります。

---

このドキュメントは [English README](../../../README.md) の翻訳です。
