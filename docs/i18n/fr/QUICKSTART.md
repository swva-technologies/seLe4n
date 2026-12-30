# Guide de démarrage rapide

Ce guide mène d’une machine vierge à un seLe4n compilé, exécuté et testé : un micronoyau écrit en Lean 4 avec des preuves vérifiées par machine.

---

🌐 [English](../../../README.md#quick-start) | [简体中文](../zh-CN/QUICKSTART.md) | [Español](../es/QUICKSTART.md) | [日本語](../ja/QUICKSTART.md) | [한국어](../ko/QUICKSTART.md) | [العربية](../ar/QUICKSTART.md) | **Français** | [Português](../pt-BR/QUICKSTART.md) | [Русский](../ru/QUICKSTART.md) | [Deutsch](../de/QUICKSTART.md) | [हिन्दी](../hi/QUICKSTART.md) | [Українська](../uk/QUICKSTART.md)

---

## Prérequis

- **Système d’exploitation :** Linux (recommandé), macOS ou WSL2 sous Windows
- **Git** et un shell compatible **Bash**
- **Connexion Internet** pour télécharger la chaîne d’outils Lean
- **Espace disque libre** pour la chaîne d’outils et la sortie de compilation sous `.lake/`
- **Facultatif : rustup**, seulement pour les crates Rust et la cible du noyau (`aarch64-unknown-none-softfloat`)

> **Remarque :** inutile d’installer Lean au préalable. Le script d’installation installe elan, et elan récupère la version de Lean que nomme `lean-toolchain`.

## Étape 1 : cloner le dépôt

```bash
git clone https://github.com/swva-technologies/seLe4n.git
cd seLe4n
```

## Étape 2 : préparer l’environnement

```bash
./scripts/setup_lean_env.sh
```

Le script :

- installe elan, le gestionnaire de versions de Lean, et la version de Lean de `lean-toolchain` (avec Lake)
- installe le hook de pré-commit de git (`scripts/install_git_hooks.sh`)
- installe les outils de test shellcheck et ripgrep
- installe la chaîne d’outils Rust fixée par `rust/rust-toolchain.toml` si `rustup` est dans le `PATH`

Sans les outils de test :

```bash
./scripts/setup_lean_env.sh --skip-test-deps
```

Tout shell qui lance `lake` a d’abord besoin de :

```bash
source ~/.elan/env
```

## Étape 3 : compiler le projet

```bash
source ~/.elan/env && lake build
```

`lake build` compile les cibles par défaut : tout ce qu’atteignent `Main.lean` et les exécutables de test. Lean vérifie chaque preuve en compilant ; la surface de preuve ne contient aucun `sorry` ni aucun `axiom`. La première compilation est nettement plus longue que les suivantes, incrémentales.

`lake build` ne compile pas un module que les cibles par défaut n’atteignent pas. Avant de committer un fichier `.lean`, compilez donc son module par son nom :

```bash
lake build SeLe4n.Kernel.Scheduler.Operations
```

## Étape 4 : lancer le harnais de traces

```bash
lake exe sele4n
```

Le harnais fait passer des scénarios dans le noyau : ordonnancement, capacités, IPC, cycle de vie, flux d’information. Sa sortie doit correspondre ligne à ligne à `tests/fixtures/main_trace_smoke.expected` ; le niveau 2 le vérifie.

## Étape 5 : lancer les tests

Les tests sont rangés par niveaux (tiers) ; chaque niveau inclut les précédents et s’arrête à son premier échec (`--continue` rassemble tous les échecs).

### Niveaux 0–1 : hygiène et compilation

```bash
./scripts/test_fast.sh
```

Les portes d’hygiène (nommage, versions, liens du site, axiomes et autres) et la compilation complète de toutes les bibliothèques, suites et portes.

### Niveaux 0–2 : test de fumée (minimum avant toute PR)

```bash
./scripts/test_smoke.sh
```

Ajoute la trace, le déterminisme, la suite des états négatifs, les tests Rust sur l’hôte et les oracles du ticket lock et des tables de démarrage.

### Niveaux 0–3 : test complet

```bash
./scripts/test_full.sh
```

Ajoute les ancres d’invariants. Nécessaire quand des théorèmes, des invariants ou des ancres du niveau 3 changent.

### Niveaux 0–4 : test nocturne

```bash
NIGHTLY_ENABLE_EXPERIMENTAL=1 ./scripts/test_nightly.sh
```

Ajoute la recette SMP sous QEMU et les candidats nocturnes.

### Rust et la cible du noyau

```bash
./scripts/test_rust.sh
./scripts/test_aarch64_cross_build.sh
```

`test_rust.sh` compile et teste les crates sur l’hôte (avec fmt et clippy) ; `test_aarch64_cross_build.sh` compile pour la vraie cible du noyau. Lancez les deux après toute modification sous `rust/` : une compilation sur l’hôte omet tout bloc `#[cfg(target_arch = "aarch64")]`.

## Structure du projet

| Chemin | Contenu |
|---|---|
| `SeLe4n/Prelude.lean` | Identifiants typés, la monade du noyau |
| `SeLe4n/Machine.lean` | Primitives de l’état de la machine |
| `SeLe4n/Model/` | Types d’objets, état du système, magasin d’objets, constructeur de démarrage |
| `SeLe4n/Kernel/Scheduler/` | Transitions de l’ordonnanceur, files d’exécution par priorité, vivacité |
| `SeLe4n/Kernel/SchedContext/` | Contextes d’ordonnancement : budgets, recharges, files de libération |
| `SeLe4n/Kernel/Capability/` | CSpace : recherche, mint, copie, déplacement, suppression, révocation |
| `SeLe4n/Kernel/IPC/` | IPC des endpoints et des notifications, anneaux d’attente, transfert de capacités |
| `SeLe4n/Kernel/Lifecycle/` | Suspension et reprise des threads, retype, nettoyage |
| `SeLe4n/Kernel/Architecture/` | Tables de pages ARM64, exceptions, interruptions, TLB et cache, décodage des registres et des appels système |
| `SeLe4n/Kernel/InformationFlow/` | Étiquettes de sécurité, projection, non-interférence |
| `SeLe4n/Kernel/Concurrency/` | Verrous, modèle mémoire, hypothèses SMP |
| `SeLe4n/Kernel/API.lean` | Interface publique du noyau et répartition des appels système |
| `SeLe4n/Platform/` | Contrat de plateforme, démarrage, liaisons Raspberry Pi 5 et QEMU `virt`, pont Lean↔Rust |
| `SeLe4n/Testing/` | Harnais de test et constructeurs d’état |
| `tests/` | Suites de tests exécutables et fixtures |
| `rust/` | Couche matérielle du noyau, runtime Lean, crates de l’espace utilisateur |

Le système de fichiers fait foi ; la carte complète est dans [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) §5.

### Séparation Operations/Invariant

Chaque sous-système du noyau sépare les transitions exécutables (`Operations.lean`) de leurs preuves de préservation vérifiées par machine (`Invariant.lean`). L’un ou l’autre fichier peut n’être qu’un nœud d’imports sur des sous-modules d’un répertoire du même nom.

## Configurer l’éditeur

### VS Code

1. Installez l’[extension Lean 4](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4)
2. Ouvrez le répertoire du projet dans VS Code
3. L’extension lit la chaîne d’outils dans `lean-toolchain` et affiche les états de preuve dans l’InfoView

### Neovim

Pour Neovim, [lean.nvim](https://github.com/Julian/lean.nvim) offre des fonctions semblables.

## Le hook de pré-commit

Le script d’installation installe le hook. À la main, et pour vérifier :

```bash
./scripts/install_git_hooks.sh
./scripts/install_git_hooks.sh --check
```

Le hook :

1. compile chaque module `.lean` indexé avec `lake build <Module.Chemin>`
2. refuse `sorry` dans le contenu indexé
3. lance la porte de nommage sur l’**index git** (indexez d’abord, puis lancez le niveau 0)
4. vérifie la synchronisation des versions quand un fichier portant la version est indexé

Ne le contournez jamais avec `--no-verify`.

## Étapes suivantes

1. **Vue d’ensemble** — le [README](README.md) : architecture, état et comparaison avec seL4
2. **Méthode de travail** — [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) : commandes, règles et liste de contrôle des PR
3. **Manuel** — [`docs/gitbook/README.md`](../../../docs/gitbook/README.md) : architecture, preuves et chemin vers le matériel
4. **Contribuer** — le [guide de contribution](CONTRIBUTING.md)

## Problèmes fréquents

### `elan` ou `lake` introuvable

```bash
source ~/.elan/env
```

Ajoutez cette ligne à `~/.bashrc` ou `~/.zshrc` pour que chaque nouveau shell l’ait.

### Mauvaise version de Lean

```bash
elan show
```

La chaîne d’outils active doit être celle que nomme `lean-toolchain`. Sinon :

```bash
elan override set "$(cat lean-toolchain)"
```

### La compilation échoue après un changement de branche

```bash
lake clean
lake build
```

Cela jette la sortie de compilation sous `.lake/build` et recompile.

### La cible Rust manque

```bash
cd rust
rustup target add aarch64-unknown-none-softfloat
```

`rust/rust-toolchain.toml` ne s’applique qu’à l’intérieur de `rust/` ; lancez cargo depuis ce répertoire, jamais avec `--manifest-path` depuis la racine.

---

> Ce document traduit le démarrage rapide du [README anglais](../../../README.md#quick-start) et des parties de [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md). En cas de divergence, la version anglaise fait foi.
