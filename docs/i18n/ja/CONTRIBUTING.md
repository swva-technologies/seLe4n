# seLe4n への貢献

seLe4n への貢献に感謝します。seLe4n は Lean 4 で書かれ、機械検証された証明を備えた、実運用を目指すマイクロカーネルです。

---

🌐 [English](../../../CONTRIBUTING.md) | [简体中文](../zh-CN/CONTRIBUTING.md) | [Español](../es/CONTRIBUTING.md) | **日本語** | [한국어](../ko/CONTRIBUTING.md) | [العربية](../ar/CONTRIBUTING.md) | [Français](../fr/CONTRIBUTING.md) | [Português](../pt-BR/CONTRIBUTING.md) | [Русский](../ru/CONTRIBUTING.md) | [Deutsch](../de/CONTRIBUTING.md) | [हिन्दी](../hi/CONTRIBUTING.md) | [Українська](../uk/CONTRIBUTING.md)

---

この文書は [CONTRIBUTING.md](../../../CONTRIBUTING.md) の翻訳です。食い違いがある場合は英語版が優先します。

## ライセンス

seLe4n は [GNU General Public License v3.0 以降](../../../LICENSE) でライセンスされています。このプロジェクトにプルリクエストやコードを提出することで、あなたの貢献が同じ GPL-3.0-or-later ライセンスでライセンスされることに同意したものとみなされます。また、このライセンスの下で貢献を提出する権利を有することを表明したものとみなされます。

例外は `rust/` 配下のユーザー空間クレート `sele4n-types`、`sele4n-abi`、`sele4n-sys` です。これらは MIT ライセンスで、これらへの貢献は各クレートの `LICENSE` ファイルにある MIT ライセンスでライセンスされます。

ビルド時のみに使う Rust の依存は MIT/Apache-2.0 で、その帰属表示は [`THIRD_PARTY_LICENSES.md`](../../../THIRD_PARTY_LICENSES.md) にあります。実行時のカーネルバイナリにはサードパーティのクレートは一切含まれません。

## 5 分でわかる貢献の手順

1. **ワークフローと規約:** [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md)
2. **テスト階層:** [`docs/TESTING_FRAMEWORK_PLAN.md`](../../../docs/TESTING_FRAMEWORK_PLAN.md)
3. **CI ポリシー:** [`docs/CI_POLICY.md`](../../../docs/CI_POLICY.md)
4. **プロジェクトの範囲とワークストリーム:** [`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md)
5. **最新の監査:** [`docs/audits/AUDIT_v0.30.11_COMPREHENSIVE.md`](../../../docs/audits/AUDIT_v0.30.11_COMPREHENSIVE.md)
6. **登録済みの負債:** [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md)

完全なハンドブック: [`docs/gitbook/README.md`](../../../docs/gitbook/README.md)

## ブランチ方針

- **`main` に直接プッシュしないでください。** 機能ブランチを作ってプッシュし、メンテナーが PR でマージします。
- 1 つのブランチには 1 つのまとまった作業だけを入れます。想定より大きくなったら、レビューを依頼する前に分割してください。
- ワークストリーム ID はコミットメッセージと PR の説明に書き、識別子名には入れません（[`CLAUDE.md`](../../../CLAUDE.md) の「Internal-first naming」を参照）。

## pre-commit フック（必須）

最初のコミットの前に、pre-commit フックをインストールしてください：

```bash
./scripts/install_git_hooks.sh
```

このフックは変更された各 `.lean` モジュールを `lake build <Module>` でビルドし、`sorry` を持ち込むコミットを拒否します。**`--no-verify` で回避しないでください**。コミットが止められたら、原因を修正してください。

`scripts/setup_lean_env.sh` はインストーラを自動で実行します。CI は自身のチェックアウトで `./scripts/install_git_hooks.sh --check` を実行してインストーラが最後まで動いたことを確かめるので、自動インストールの経路が壊れるとすべての PR が失敗します。

## PR を開く前に必要な検証

```bash
./scripts/test_smoke.sh     # minimum gate (Tier 0-2)
./scripts/test_full.sh      # required for theorem/invariant changes (Tier 0-3)
```

Rust 側の変更では、さらに Rust の完全な検証を実行してください（CI と `test_smoke.sh` が実際に実行するものです。ワークスペースの単純なテストに加えて、`--features std` のテスト、ABI 適合テストスイート、`cargo fmt --check`、全ターゲットへの clippy を実行します）：

```bash
./scripts/test_rust.sh
```

ABI やデコード層の変更では、次も実行してください：

```bash
./scripts/test_abi_roundtrip.sh
./scripts/test_rust_conformance.sh
```

## ファイルサイズの規約（2000 行の上限）

本番の `.lean` モジュールは **2000 行**未満に保つべきです。これは指針であり検査ではありません。証明の多いモジュールのいくつかはこれを超えています（管理されている一覧は `docs/agent_guide/LARGE_FILES.md` の「Known large files」にあります）。分割が適切な場合は、再エクスポート用のハブと子モジュールに分けます（例：`SeLe4n/Kernel/IPC/Invariant/Structural.lean`、`SeLe4n/Kernel/Capability/Invariant/Preservation.lean`、`SeLe4n/Kernel/Lifecycle/Operations.lean`）。ハブファイルはインポートと再エクスポートだけを行うので、分割後も既存の `import` 文はそのまま動きます。

変更によってファイルが上限を超える場合は、同じ PR で分割を計画してください。[`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) にある WS-AN AN3-C / AN4-F / AN4-G の分割が手順を示しています。

`CHANGELOG.md` やその他の文書・履歴の内容は上限の対象外です。

## PR の要件

- 進めるワークストリームを明記し、きっかけとなった監査やサブタスクはコミット本文に書きます。識別子名には**入れません**。
- 範囲は 1 つのまとまった作業に限ります。
- 遷移は決定的でなければなりません（成功か失敗かを明示）。
- 不変条件と定理の更新は、実装の変更と一緒に行います。
- 同じ PR で文書を同期します。README、SPEC、GitBook、変更履歴のエントリファイル、そして Lean のソースが変わった場合は指標（`./scripts/sync_documentation_metrics.sh`）です。
- ウェブサイトからリンクされているパスは、`scripts/website_link_manifest.txt` を更新せずに名前を変えたり削除したりしないでください（Tier 0 が検査します）。
- `SeLe4n/` や `Main.lean` に `sorry` / `axiom` / `native_decide` を持ち込まないでください。
- 完全なチェックリストは [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) にあります。

## CI のセキュリティに関する注意（DOC-M08）

`.github/workflows/` の CI ワークフローは `pull_request` トリガーだけを使います（`pull_request_target` は使いません）。これは意図的です。`pull_request` はリポジトリのシークレットにアクセスできない状態で PR の HEAD コミットに対してワークフローを実行するので、悪意ある PR がトークンを盗み出すことはできません。書き込み権限が必要なワークフロー（リリースのタグ付けなど）は専用の保護されたファイルにあり、保護ブランチへの `push` でのみ実行され、人手でレビューされます。

新しいワークフローを追加するときは、既定で `pull_request` を使ってください。`pull_request_target` に切り替えるには、PR の説明に記録されたセキュリティレビューが必要です。
