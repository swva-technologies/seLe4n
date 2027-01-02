# Zum Projekt seLe4n beitragen

Vielen Dank für Ihren Beitrag zu seLe4n — einem produktionsorientierten Mikrokernel, geschrieben in Lean 4 mit maschinengeprüften Beweisen.

---

🌐 [English](../../../CONTRIBUTING.md) | [简体中文](../zh-CN/CONTRIBUTING.md) | [Español](../es/CONTRIBUTING.md) | [日本語](../ja/CONTRIBUTING.md) | [한국어](../ko/CONTRIBUTING.md) | [العربية](../ar/CONTRIBUTING.md) | [Français](../fr/CONTRIBUTING.md) | [Português](../pt-BR/CONTRIBUTING.md) | [Русский](../ru/CONTRIBUTING.md) | **Deutsch** | [हिन्दी](../hi/CONTRIBUTING.md) | [Українська](../uk/CONTRIBUTING.md)

---

Dieses Dokument ist eine Übersetzung von [CONTRIBUTING.md](../../../CONTRIBUTING.md); bei Abweichungen gilt die englische Fassung.

## Lizenz

seLe4n steht unter der [GNU General Public License v3.0 oder später](../../../LICENSE). Mit dem Einreichen eines Pull Requests oder von Code erklären Sie sich einverstanden, dass Ihre Beiträge unter derselben Lizenz GPL-3.0-or-later stehen. Sie bestätigen außerdem, dass Sie berechtigt sind, den Beitrag unter dieser Lizenz einzureichen.

Ausgenommen sind die Userspace-Crates `sele4n-types`, `sele4n-abi` und `sele4n-sys` unter `rust/`: Sie stehen unter der MIT-Lizenz, und Ihre Beiträge zu ihnen stehen unter der MIT-Lizenz in der `LICENSE`-Datei des jeweiligen Crates.

Rust-Abhängigkeiten, die nur zur Build-Zeit verwendet werden, stehen unter MIT/Apache-2.0; ihre Urheberangaben stehen in [`THIRD_PARTY_LICENSES.md`](../../../THIRD_PARTY_LICENSES.md). Das Kernel-Binary zur Laufzeit enthält keine Crates Dritter.

## Einstieg für Beitragende in 5 Minuten

1. **Arbeitsablauf + Standards:** [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md)
2. **Teststufen:** [`docs/TESTING_FRAMEWORK_PLAN.md`](../../../docs/TESTING_FRAMEWORK_PLAN.md)
3. **CI-Richtlinie:** [`docs/CI_POLICY.md`](../../../docs/CI_POLICY.md)
4. **Projektumfang + Workstreams:** [`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md)
5. **Neuester Audit:** [`docs/audits/AUDIT_v0.30.11_COMPREHENSIVE.md`](../../../docs/audits/AUDIT_v0.30.11_COMPREHENSIVE.md)
6. **Registrierte Schulden:** [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md)

Vollständiges Handbuch: [`docs/gitbook/README.md`](../../../docs/gitbook/README.md)

## Branch-Richtlinie

- **Nie direkt auf `main` pushen.** Erstellen Sie einen Feature-Branch, pushen Sie ihn und lassen Sie den Maintainer per PR mergen.
- Ein zusammenhängender Abschnitt pro Branch. Wird ein Abschnitt größer als erwartet, teilen Sie ihn auf, bevor Sie um Review bitten.
- Workstream-Kennungen gehören in Commit-Nachrichten und die PR-Beschreibung, nicht in Bezeichnernamen (siehe „Internal-first naming“ in [`CLAUDE.md`](../../../CLAUDE.md)).

## Pre-Commit-Hook (verpflichtend)

Installieren Sie vor Ihrem ersten Commit den Pre-Commit-Hook:

```bash
./scripts/install_git_hooks.sh
```

Der Hook baut jedes geänderte `.lean`-Modul mit `lake build <Module>` und weist jeden Commit zurück, der ein `sorry` einführt. **Umgehen Sie ihn nicht mit `--no-verify`** — blockiert er einen Commit, beheben Sie die Ursache.

`scripts/setup_lean_env.sh` führt den Installer automatisch aus; CI ruft `./scripts/install_git_hooks.sh --check` auf dem eigenen Checkout auf, um zu prüfen, dass der Installer vollständig lief, sodass ein Fehler im automatischen Installationspfad jeden PR scheitern lässt.

## Erforderliche Prüfungen vor dem Öffnen eines PR

```bash
./scripts/test_smoke.sh     # minimum gate (Tier 0-2)
./scripts/test_full.sh      # required for theorem/invariant changes (Tier 0-3)
```

Bei Änderungen auf der Rust-Seite führen Sie zusätzlich die vollständige Rust-Prüfung aus (was CI und `test_smoke.sh` tatsächlich ausführen — sie ergänzt den reinen Workspace-Test um Tests mit `--features std`, die ABI-Konformitätssuite, `cargo fmt --check` und Clippy über alle Targets):

```bash
./scripts/test_rust.sh
```

Bei Änderungen an der ABI oder der Dekodierschicht führen Sie außerdem aus:

```bash
./scripts/test_abi_roundtrip.sh
./scripts/test_rust_conformance.sh
```

## Konvention zur Dateigröße (Obergrenze 2000 Zeilen)

Produktive `.lean`-Module SOLLTEN unter **2000 Zeilen** bleiben. Das ist eine Richtlinie, keine Prüfung — eine Reihe beweislastiger Module überschreitet sie (die gepflegte Liste steht in `docs/agent_guide/LARGE_FILES.md` unter „Known large files“) — und wo eine Aufteilung angebracht ist, ist die Lösung ein Re-Export-Hub mit Kindmodulen (Beispiele: `SeLe4n/Kernel/IPC/Invariant/Structural.lean`, `SeLe4n/Kernel/Capability/Invariant/Preservation.lean` und `SeLe4n/Kernel/Lifecycle/Operations.lean`). Hub-Dateien sind schlanke Aggregate, die nur importieren und re-exportieren, sodass bestehende `import`-Anweisungen nach einer Aufteilung unverändert funktionieren.

Schiebt Ihre Änderung eine Datei über die Obergrenze, planen Sie die Aufteilung im selben PR — das mechanische Muster zeigen die Aufteilungen WS-AN AN3-C / AN4-F / AN4-G in [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md).

`CHANGELOG.md` und andere Dokumentation sowie historische Inhalte sind von der Obergrenze ausgenommen.

## Anforderungen an einen PR

- Nennen Sie die vorangebrachten Workstream-Kennungen; vermerken Sie den auslösenden Audit oder die Teilaufgabe im Commit-Text, **nicht** in Bezeichnernamen.
- Beschränken Sie den Umfang auf einen zusammenhängenden Abschnitt.
- Übergänge müssen deterministisch sein (expliziter Erfolg oder Fehler).
- Änderungen an Invarianten und Theoremen gehen mit den Änderungen an der Implementierung einher.
- Synchronisieren Sie die Dokumentation im selben PR — README, SPEC, GitBook, die Changelog-Eintragsdatei und die Kennzahlen (`./scripts/sync_documentation_metrics.sh`), wenn sich Lean-Quellen geändert haben.
- Keine von der Website verlinkten Pfade umbenennen oder entfernen, ohne `scripts/website_link_manifest.txt` anzupassen (Tier 0 prüft das).
- Kein `sorry` / `axiom` / `native_decide` in `SeLe4n/` oder `Main.lean` einführen.
- Die vollständige Checkliste steht in [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md).

## Sicherheitshinweis zur CI (DOC-M08)

Die CI-Workflows in `.github/workflows/` verwenden ausschließlich den Trigger `pull_request` (nicht `pull_request_target`). Das ist Absicht: `pull_request` führt den Workflow gegen den HEAD-Commit des PR aus, ohne Zugriff auf Repository-Secrets, sodass ein bösartiger PR keine Tokens abgreifen kann. Workflows, die Schreibzugriff brauchen (etwa das Taggen von Releases), stehen in eigenen, abgesicherten Workflow-Dateien, die nur bei `push` auf einen geschützten Branch laufen und manuell geprüft werden.

Wenn Sie einen neuen Workflow hinzufügen, verwenden Sie standardmäßig `pull_request`. Ein Wechsel zu `pull_request_target` erfordert eine Sicherheitsprüfung, die in der PR-Beschreibung dokumentiert ist.
