# Contribuer à seLe4n

Merci de contribuer à seLe4n — un micronoyau orienté production, écrit en Lean 4 avec des preuves vérifiées par machine.

---

🌐 [English](../../../CONTRIBUTING.md) | [简体中文](../zh-CN/CONTRIBUTING.md) | [Español](../es/CONTRIBUTING.md) | [日本語](../ja/CONTRIBUTING.md) | [한국어](../ko/CONTRIBUTING.md) | [العربية](../ar/CONTRIBUTING.md) | **Français** | [Português](../pt-BR/CONTRIBUTING.md) | [Русский](../ru/CONTRIBUTING.md) | [Deutsch](../de/CONTRIBUTING.md) | [हिन्दी](../hi/CONTRIBUTING.md) | [Українська](../uk/CONTRIBUTING.md)

---

Ce document est une traduction de [CONTRIBUTING.md](../../../CONTRIBUTING.md) ; en cas de divergence, la version anglaise fait foi.

## Licence

seLe4n est distribué sous la [GNU General Public License v3.0 ou ultérieure](../../../LICENSE). En soumettant une pull request ou du code à ce projet, vous acceptez que vos contributions soient placées sous la même licence GPL-3.0-or-later. Vous certifiez également avoir le droit de soumettre la contribution sous cette licence.

Les crates d'espace utilisateur `sele4n-types`, `sele4n-abi` et `sele4n-sys` sous `rust/` font exception : elles sont sous licence MIT, et vos contributions à ces crates le seront sous la licence MIT du fichier `LICENSE` de chaque crate.

Les dépendances Rust utilisées uniquement à la compilation sont sous MIT/Apache-2.0 ; leurs mentions d'attribution figurent dans [`THIRD_PARTY_LICENSES.md`](../../../THIRD_PARTY_LICENSES.md). Le binaire du noyau à l'exécution ne contient aucune crate tierce.

## Parcours du contributeur en 5 minutes

1. **Flux de travail + normes:** [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md)
2. **Niveaux de tests:** [`docs/TESTING_FRAMEWORK_PLAN.md`](../../../docs/TESTING_FRAMEWORK_PLAN.md)
3. **Politique de CI:** [`docs/CI_POLICY.md`](../../../docs/CI_POLICY.md)
4. **Périmètre du projet + workstreams:** [`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md)
5. **Dernier audit:** [`docs/audits/AUDIT_v0.30.11_COMPREHENSIVE.md`](../../../docs/audits/AUDIT_v0.30.11_COMPREHENSIVE.md)
6. **Dette enregistrée:** [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md)

Manuel complet: [`docs/gitbook/README.md`](../../../docs/gitbook/README.md)

## Politique des branches

- **Ne poussez jamais directement sur `main`.** Créez une branche de fonctionnalité, poussez-la et laissez le mainteneur fusionner par PR.
- Une tranche cohérente par branche. Si une tranche devient plus grande que prévu, découpez-la avant de demander une revue.
- Les identifiants de workstream vont dans les messages de commit et la description de la PR, pas dans les noms d'identifiants (voir « Internal-first naming » dans [`CLAUDE.md`](../../../CLAUDE.md)).

## Hook pre-commit (obligatoire)

Avant votre premier commit, installez le hook pre-commit :

```bash
./scripts/install_git_hooks.sh
```

Le hook compile chaque module `.lean` modifié avec `lake build <Module>` et rejette tout commit qui introduit un `sorry`. **Ne le contournez pas avec `--no-verify`** — s'il bloque un commit, corrigez la cause.

`scripts/setup_lean_env.sh` lance l'installateur automatiquement ; la CI exécute `./scripts/install_git_hooks.sh --check` sur sa propre copie pour vérifier que l'installateur est allé jusqu'au bout, si bien qu'une régression du chemin d'installation automatique fait échouer chaque PR.

## Validation requise avant d'ouvrir une PR

```bash
./scripts/test_smoke.sh     # minimum gate (Tier 0-2)
./scripts/test_full.sh      # required for theorem/invariant changes (Tier 0-3)
```

Pour les changements côté Rust, lancez en plus la validation Rust complète (ce que la CI et `test_smoke.sh` exécutent réellement — elle ajoute au simple test de l'espace de travail les tests `--features std`, la suite de conformité ABI, `cargo fmt --check` et clippy sur toutes les cibles) :

```bash
./scripts/test_rust.sh
```

Pour les changements de l'ABI ou de la couche de décodage, lancez aussi :

```bash
./scripts/test_abi_roundtrip.sh
./scripts/test_rust_conformance.sh
```

## Convention de taille des fichiers (plafond de 2000 lignes)

Les modules `.lean` de production DEVRAIENT rester sous **2000 lignes**. C'est une recommandation, pas une vérification — plusieurs modules chargés en preuves la dépassent (la liste tenue à jour est dans `docs/agent_guide/LARGE_FILES.md`, sous « Known large files ») — et, quand un découpage s'impose, le remède est un hub de réexportation et des modules enfants (exemples : `SeLe4n/Kernel/IPC/Invariant/Structural.lean`, `SeLe4n/Kernel/Capability/Invariant/Preservation.lean` et `SeLe4n/Kernel/Lifecycle/Operations.lean`). Les fichiers hub ne font qu'importer et réexporter, de sorte que les instructions `import` existantes continuent de fonctionner sans changement après un découpage.

Si votre changement fait passer un fichier au-delà du plafond, prévoyez le découpage dans la même PR — les découpages WS-AN AN3-C / AN4-F / AN4-G dans [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) montrent le procédé.

`CHANGELOG.md` et les autres contenus de documentation ou d'historique sont exemptés du plafond.

## Exigences pour une PR

- Indiquez les workstreams que la PR fait avancer ; mentionnez l'audit ou la sous-tâche d'origine dans le corps du commit, **pas** dans les noms d'identifiants.
- Limitez le périmètre à une tranche cohérente.
- Les transitions doivent être déterministes (succès ou échec explicite).
- Les mises à jour d'invariants et de théorèmes accompagnent les changements d'implémentation.
- Synchronisez la documentation dans la même PR — README, SPEC, GitBook, le fichier d'entrée du changelog et les métriques (`./scripts/sync_documentation_metrics.sh`) si des sources Lean ont changé.
- Ne renommez ni ne supprimez aucun chemin lié par le site web sans mettre à jour `scripts/website_link_manifest.txt` (le niveau 0 le vérifie).
- N'introduisez aucun `sorry` / `axiom` / `native_decide` dans `SeLe4n/` ou `Main.lean`.
- La liste de contrôle complète est dans [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md).

## Note de sécurité sur la CI (DOC-M08)

Les workflows de CI de `.github/workflows/` utilisent exclusivement le déclencheur `pull_request` (et non `pull_request_target`). C'est délibéré : `pull_request` exécute le workflow sur le commit HEAD de la PR sans accès aux secrets du dépôt, si bien qu'une PR malveillante ne peut pas exfiltrer de jetons. Les workflows qui ont besoin d'un accès en écriture (par exemple l'étiquetage des versions) sont dans leurs propres fichiers protégés, qui ne s'exécutent que sur un `push` vers une branche protégée et sont relus à la main.

Si vous ajoutez un workflow, utilisez `pull_request` par défaut. Passer à `pull_request_target` exige une revue de sécurité documentée dans la description de la PR.
