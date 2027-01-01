# Contribuir a seLe4n

Gracias por contribuir a seLe4n, un micronúcleo orientado a producción escrito en Lean 4 con pruebas verificadas por máquina.

---

🌐 [English](../../../CONTRIBUTING.md) | [简体中文](../zh-CN/CONTRIBUTING.md) | **Español** | [日本語](../ja/CONTRIBUTING.md) | [한국어](../ko/CONTRIBUTING.md) | [العربية](../ar/CONTRIBUTING.md) | [Français](../fr/CONTRIBUTING.md) | [Português](../pt-BR/CONTRIBUTING.md) | [Русский](../ru/CONTRIBUTING.md) | [Deutsch](../de/CONTRIBUTING.md) | [हिन्दी](../hi/CONTRIBUTING.md) | [Українська](../uk/CONTRIBUTING.md)

---

Este documento es una traducción de [CONTRIBUTING.md](../../../CONTRIBUTING.md); si difieren, prevalece la versión en inglés.

## Licencia

seLe4n se distribuye bajo la [GNU General Public License v3.0 o posterior](../../../LICENSE). Al enviar un pull request o código a este proyecto, acepta que sus contribuciones queden bajo la misma licencia GPL-3.0-or-later. También certifica que tiene derecho a enviar la contribución bajo esta licencia.

Las crates de espacio de usuario `sele4n-types`, `sele4n-abi` y `sele4n-sys` bajo `rust/` son la excepción: tienen licencia MIT, y sus contribuciones a ellas quedarán bajo la licencia MIT del archivo `LICENSE` de cada crate.

Las dependencias de Rust que solo se usan al compilar son MIT/Apache-2.0; su atribución está en [`THIRD_PARTY_LICENSES.md`](../../../THIRD_PARTY_LICENSES.md). El binario del núcleo en ejecución no contiene ninguna crate de terceros.

## Ruta del contribuidor en 5 minutos

1. **Flujo de trabajo + estándares:** [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md)
2. **Niveles de pruebas:** [`docs/TESTING_FRAMEWORK_PLAN.md`](../../../docs/TESTING_FRAMEWORK_PLAN.md)
3. **Política de CI:** [`docs/CI_POLICY.md`](../../../docs/CI_POLICY.md)
4. **Alcance del proyecto + workstreams:** [`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md)
5. **Auditoría más reciente:** [`docs/audits/AUDIT_v0.30.11_COMPREHENSIVE.md`](../../../docs/audits/AUDIT_v0.30.11_COMPREHENSIVE.md)
6. **Deuda registrada:** [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md)

Manual completo: [`docs/gitbook/README.md`](../../../docs/gitbook/README.md)

## Política de ramas

- **Nunca haga push directamente a `main`.** Abra una rama de funcionalidad, súbala y deje que el mantenedor la fusione mediante un PR.
- Una porción coherente por rama. Si una porción crece más de lo esperado, divídala antes de pedir revisión.
- Los identificadores de workstream van en los mensajes de commit y en la descripción del PR, no en los nombres de identificadores (vea «Internal-first naming» en [`CLAUDE.md`](../../../CLAUDE.md)).

## Hook de pre-commit (obligatorio)

Antes de su primer commit, instale el hook de pre-commit:

```bash
./scripts/install_git_hooks.sh
```

El hook compila cada módulo `.lean` modificado con `lake build <Module>` y rechaza cualquier commit que introduzca un `sorry`. **No lo evite con `--no-verify`**: si bloquea un commit, corrija la causa.

`scripts/setup_lean_env.sh` ejecuta el instalador automáticamente; la CI ejecuta `./scripts/install_git_hooks.sh --check` sobre su propia copia para comprobar que el instalador terminó, de modo que un fallo en la instalación automática hace fallar todos los PR.

## Validación requerida antes de abrir un PR

```bash
./scripts/test_smoke.sh     # minimum gate (Tier 0-2)
./scripts/test_full.sh      # required for theorem/invariant changes (Tier 0-3)
```

Para cambios en Rust, ejecute además la validación completa de Rust (lo que de verdad ejecutan la CI y `test_smoke.sh`: añade a la prueba básica del workspace las pruebas con `--features std`, la suite de conformidad de la ABI, `cargo fmt --check` y clippy sobre todos los targets):

```bash
./scripts/test_rust.sh
```

Para cambios en la ABI o en la capa de decodificación, ejecute también:

```bash
./scripts/test_abi_roundtrip.sh
./scripts/test_rust_conformance.sh
```

## Convención de tamaño de archivo (límite de 2000 líneas)

Los módulos `.lean` de producción DEBERÍAN quedar por debajo de **2000 líneas**. Es una pauta, no una comprobación: varios módulos con muchas pruebas la superan (la lista mantenida está en `docs/agent_guide/LARGE_FILES.md`, en «Known large files»), y cuando conviene dividir, la solución es un hub de reexportación con módulos hijos (ejemplos: `SeLe4n/Kernel/IPC/Invariant/Structural.lean`, `SeLe4n/Kernel/Capability/Invariant/Preservation.lean` y `SeLe4n/Kernel/Lifecycle/Operations.lean`). Los archivos hub solo importan y reexportan, de modo que las instrucciones `import` existentes siguen funcionando sin cambios tras la división.

Si su cambio lleva un archivo por encima del límite, planifique la división en el mismo PR; las divisiones WS-AN AN3-C / AN4-F / AN4-G en [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) muestran el procedimiento.

`CHANGELOG.md` y el resto de la documentación y del contenido histórico quedan exentos del límite.

## Requisitos de un PR

- Indique los workstreams que avanza; mencione la auditoría o subtarea de origen en el cuerpo del commit, **no** en los nombres de identificadores.
- Limite el alcance a una porción coherente.
- Las transiciones deben ser deterministas (éxito o fallo explícito).
- Los cambios de invariantes y teoremas acompañan a los de la implementación.
- Sincronice la documentación en el mismo PR: README, SPEC, GitBook, el archivo de entrada del changelog y las métricas (`./scripts/sync_documentation_metrics.sh`) si cambiaron fuentes de Lean.
- No renombre ni elimine rutas enlazadas desde el sitio web sin actualizar `scripts/website_link_manifest.txt` (el nivel 0 lo comprueba).
- No introduzca ningún `sorry` / `axiom` / `native_decide` en `SeLe4n/` ni en `Main.lean`.
- La lista de comprobación completa está en [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md).

## Nota de seguridad de la CI (DOC-M08)

Los workflows de CI en `.github/workflows/` usan exclusivamente el disparador `pull_request` (no `pull_request_target`). Es deliberado: `pull_request` ejecuta el workflow sobre el commit HEAD del PR sin acceso a los secretos del repositorio, así que un PR malicioso no puede extraer tokens. Los workflows que necesitan acceso de escritura (por ejemplo, etiquetar versiones) están en sus propios archivos protegidos, que solo se ejecutan con un `push` a una rama protegida y se revisan a mano.

Si añade un workflow, use `pull_request` por defecto. Cambiar a `pull_request_target` requiere una revisión de seguridad documentada en la descripción del PR.
