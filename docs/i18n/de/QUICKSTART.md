# Schnellstart-Anleitung

Diese Anleitung führt vom leeren Rechner bis zu einem gebauten, ausgeführten und getesteten seLe4n, einem Mikrokernel in Lean 4 mit maschinengeprüften Beweisen.

---

🌐 [English](../../../README.md#quick-start) | [简体中文](../zh-CN/QUICKSTART.md) | [Español](../es/QUICKSTART.md) | [日本語](../ja/QUICKSTART.md) | [한국어](../ko/QUICKSTART.md) | [العربية](../ar/QUICKSTART.md) | [Français](../fr/QUICKSTART.md) | [Português](../pt-BR/QUICKSTART.md) | [Русский](../ru/QUICKSTART.md) | **Deutsch** | [हिन्दी](../hi/QUICKSTART.md) | [Українська](../uk/QUICKSTART.md)

---

## Voraussetzungen

- **Betriebssystem:** Linux (empfohlen), macOS oder WSL2 unter Windows
- **Git** und eine **Bash**-kompatible Shell
- **Internetverbindung** für den Download der Lean-Toolchain
- **Freier Speicherplatz** für die Toolchain und die Build-Ausgabe unter `.lake/`
- **Optional: rustup**, nur für die Rust-Crates und das Ziel des Kernels (`aarch64-unknown-none-softfloat`)

> **Hinweis:** Lean muss nicht vorher installiert sein. Das Setup-Skript installiert elan, und elan holt die Lean-Version, die `lean-toolchain` nennt.

## Schritt 1: Repository klonen

```bash
git clone https://github.com/swva-technologies/seLe4n.git
cd seLe4n
```

## Schritt 2: Umgebung einrichten

```bash
./scripts/setup_lean_env.sh
```

Das Skript:

- installiert elan, den Versionsmanager von Lean, und die Lean-Version aus `lean-toolchain` (mit Lake)
- installiert den Pre-Commit-Hook von git (`scripts/install_git_hooks.sh`)
- installiert die Testwerkzeuge shellcheck und ripgrep
- installiert die in `rust/rust-toolchain.toml` festgelegte Rust-Toolchain, wenn `rustup` im `PATH` liegt

Ohne die Testwerkzeuge:

```bash
./scripts/setup_lean_env.sh --skip-test-deps
```

Jede Shell, die `lake` aufruft, braucht zuerst:

```bash
source ~/.elan/env
```

## Schritt 3: Projekt bauen

```bash
source ~/.elan/env && lake build
```

`lake build` baut die Standardziele, also alles, was `Main.lean` und die Test-Executables erreichen. Lean prüft dabei jeden Beweis; die Beweisoberfläche enthält kein `sorry` und kein `axiom`. Der erste Build dauert deutlich länger als die folgenden, inkrementellen.

Ein Modul, das die Standardziele nicht erreichen, baut `lake build` nicht mit. Baue deshalb vor jedem Commit einer `.lean`-Datei ihr Modul mit Namen:

```bash
lake build SeLe4n.Kernel.Scheduler.Operations
```

## Schritt 4: Trace-Harness ausführen

```bash
lake exe sele4n
```

Der Harness führt Szenarien durch den Kernel: Scheduling, Capabilities, IPC, Lebenszyklus, Informationsfluss. Seine Ausgabe muss Zeile für Zeile `tests/fixtures/main_trace_smoke.expected` gleichen; Tier 2 prüft das.

## Schritt 5: Tests ausführen

Die Tests sind in Stufen (Tiers) geordnet; jede Stufe enthält die vorherigen und hält bei ihrem ersten Fehler an (`--continue` sammelt alle Fehler).

### Tier 0–1: Hygiene und Build

```bash
./scripts/test_fast.sh
```

Die Hygiene-Gates (Benennung, Versionen, Website-Links, Axiome und weitere) und der vollständige Build aller Bibliotheken, Suites und Gates.

### Tier 0–2: Smoke-Test (Minimum vor jedem PR)

```bash
./scripts/test_smoke.sh
```

Dazu der Trace, der Determinismus, die Negative-State-Suite, die Rust-Tests auf dem Host und die Orakel für Ticket-Lock und Boot-Tabellen.

### Tier 0–3: vollständiger Test

```bash
./scripts/test_full.sh
```

Dazu die Invarianten-Anker. Nötig, wenn sich Theoreme, Invarianten oder Tier-3-Anker ändern.

### Tier 0–4: nächtlicher Test

```bash
NIGHTLY_ENABLE_EXPERIMENTAL=1 ./scripts/test_nightly.sh
```

Dazu die SMP-Abnahme unter QEMU und die nächtlichen Kandidaten.

### Rust und das Ziel des Kernels

```bash
./scripts/test_rust.sh
./scripts/test_aarch64_cross_build.sh
```

`test_rust.sh` baut und testet die Crates auf dem Host (mit fmt und clippy); `test_aarch64_cross_build.sh` baut für das echte Ziel des Kernels. Führe beide nach jeder Änderung unter `rust/` aus: ein Host-Build lässt jeden `#[cfg(target_arch = "aarch64")]`-Block weg.

## Projektstruktur

| Pfad | Inhalt |
|---|---|
| `SeLe4n/Prelude.lean` | Typisierte Bezeichner, die Kernel-Monade |
| `SeLe4n/Machine.lean` | Grundbausteine des Maschinenzustands |
| `SeLe4n/Model/` | Objekttypen, Systemzustand, Objektspeicher, Boot-Builder |
| `SeLe4n/Kernel/Scheduler/` | Scheduler-Übergänge, Run-Queues pro Priorität, Lebendigkeit |
| `SeLe4n/Kernel/SchedContext/` | Scheduling-Kontexte: Budgets, Refills, Release-Queues |
| `SeLe4n/Kernel/Capability/` | CSpace: Lookup, Mint, Copy, Move, Delete, Revoke |
| `SeLe4n/Kernel/IPC/` | Endpoint- und Notification-IPC, Warte-Ringe, Capability-Transfer |
| `SeLe4n/Kernel/Lifecycle/` | Suspend/Resume von Threads, Retype, Aufräumen |
| `SeLe4n/Kernel/Architecture/` | ARM64-Seitentabellen, Ausnahmen, Interrupts, TLB und Cache, Register- und Systemaufruf-Dekodierung |
| `SeLe4n/Kernel/InformationFlow/` | Sicherheitslabels, Projektion, Nichtinterferenz |
| `SeLe4n/Kernel/Concurrency/` | Locks, Speichermodell, SMP-Annahmen |
| `SeLe4n/Kernel/API.lean` | Öffentliche Kernel-Schnittstelle und Systemaufruf-Dispatch |
| `SeLe4n/Platform/` | Plattformvertrag, Boot, Bindungen für Raspberry Pi 5 und QEMU `virt`, Lean↔Rust-Brücke |
| `SeLe4n/Testing/` | Test-Harness und Zustands-Builder |
| `tests/` | Ausführbare Test-Suites und Fixtures |
| `rust/` | Hardwareschicht des Kernels, Lean-Laufzeit, Userspace-Crates |

Das Dateisystem ist die maßgebliche Liste; die vollständige Karte steht in [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) §5.

### Operations/Invariant-Trennung

Jedes Kernel-Subsystem trennt ausführbare Übergänge (`Operations.lean`) von ihren maschinengeprüften Erhaltungsbeweisen (`Invariant.lean`). Jede der beiden Dateien kann ein reiner Import-Knoten über Teilmodulen in einem gleichnamigen Verzeichnis sein.

## Editor einrichten

### VS Code

1. Installiere die [Lean-4-Erweiterung](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4)
2. Öffne das Projektverzeichnis in VS Code
3. Die Erweiterung liest die Toolchain aus `lean-toolchain` und zeigt Beweiszustände im InfoView

### Neovim

Für Neovim gibt es [lean.nvim](https://github.com/Julian/lean.nvim) mit ähnlichen Funktionen.

## Der Pre-Commit-Hook

Das Setup-Skript installiert den Hook. Von Hand, und zur Prüfung:

```bash
./scripts/install_git_hooks.sh
./scripts/install_git_hooks.sh --check
```

Der Hook:

1. baut jedes gestagte `.lean`-Modul mit `lake build <Modul.Pfad>`
2. lehnt `sorry` im gestagten Inhalt ab
3. führt das Benennungs-Gate über den **git-Index** aus (also erst stagen, dann Tier 0 ausführen)
4. prüft den Versionsabgleich, wenn eine versionstragende Datei gestagt ist

Umgehe ihn nie mit `--no-verify`.

## Nächste Schritte

1. **Überblick** — das [README](README.md): Architektur, Stand und Vergleich mit seL4
2. **Arbeitsablauf** — [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md): Befehle, Regeln und die PR-Checkliste
3. **Handbuch** — [`docs/gitbook/README.md`](../../../docs/gitbook/README.md): Architektur, Beweise und der Weg zur Hardware
4. **Beitragen** — die [Beitragsrichtlinien](CONTRIBUTING.md)

## Häufige Probleme

### `elan` oder `lake` wird nicht gefunden

```bash
source ~/.elan/env
```

Füge diese Zeile in `~/.bashrc` oder `~/.zshrc` ein, damit jede neue Shell sie hat.

### Falsche Lean-Version

```bash
elan show
```

Die aktive Toolchain muss die sein, die `lean-toolchain` nennt. Falls nicht:

```bash
elan override set "$(cat lean-toolchain)"
```

### Der Build scheitert nach einem Branch-Wechsel

```bash
lake clean
lake build
```

Das verwirft die Build-Ausgabe unter `.lake/build` und baut neu.

### Das Rust-Ziel fehlt

```bash
cd rust
rustup target add aarch64-unknown-none-softfloat
```

`rust/rust-toolchain.toml` gilt nur innerhalb von `rust/`; rufe cargo von dort auf, nie mit `--manifest-path` aus dem Wurzelverzeichnis.

---

> Dieses Dokument übersetzt den Schnellstart des [englischen README](../../../README.md#quick-start) und Teile von [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md). Bei Abweichungen gilt die englische Fassung.
