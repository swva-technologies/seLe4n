# Guía de inicio rápido

Esta guía lleva de una máquina vacía a un seLe4n compilado, ejecutado y probado: un micronúcleo escrito en Lean 4 con pruebas verificadas por máquina.

---

🌐 [English](../../../README.md#quick-start) | [简体中文](../zh-CN/QUICKSTART.md) | **Español** | [日本語](../ja/QUICKSTART.md) | [한국어](../ko/QUICKSTART.md) | [العربية](../ar/QUICKSTART.md) | [Français](../fr/QUICKSTART.md) | [Português](../pt-BR/QUICKSTART.md) | [Русский](../ru/QUICKSTART.md) | [Deutsch](../de/QUICKSTART.md) | [हिन्दी](../hi/QUICKSTART.md) | [Українська](../uk/QUICKSTART.md)

---

## Prerrequisitos

- **Sistema operativo:** Linux (recomendado), macOS o WSL2 en Windows
- **Git** y un shell compatible con **Bash**
- **Conexión a Internet** para descargar la cadena de herramientas de Lean
- **Espacio libre en disco** para la cadena de herramientas y la salida de compilación en `.lake/`
- **Opcional: rustup**, solo para los crates de Rust y el objetivo del núcleo (`aarch64-unknown-none-softfloat`)

> **Nota:** no hace falta instalar Lean antes. El script de configuración instala elan, y elan descarga la versión de Lean que indica `lean-toolchain`.

## Paso 1: Clonar el repositorio

```bash
git clone https://github.com/swva-technologies/seLe4n.git
cd seLe4n
```

## Paso 2: Configurar el entorno

```bash
./scripts/setup_lean_env.sh
```

El script:

- instala elan, el gestor de versiones de Lean, y la versión de Lean de `lean-toolchain` (con Lake)
- instala el hook de pre-commit de git (`scripts/install_git_hooks.sh`)
- instala las herramientas de prueba shellcheck y ripgrep
- instala la cadena de herramientas de Rust fijada en `rust/rust-toolchain.toml` si `rustup` está en el `PATH`

Sin las herramientas de prueba:

```bash
./scripts/setup_lean_env.sh --skip-test-deps
```

Todo shell que ejecute `lake` necesita primero:

```bash
source ~/.elan/env
```

## Paso 3: Compilar el proyecto

```bash
source ~/.elan/env && lake build
```

`lake build` compila los objetivos por defecto: todo lo que alcanzan `Main.lean` y los ejecutables de prueba. Lean comprueba cada prueba al compilar; la superficie de pruebas no contiene ningún `sorry` ni ningún `axiom`. La primera compilación tarda bastante más que las siguientes, incrementales.

`lake build` no compila un módulo que los objetivos por defecto no alcanzan. Por eso, antes de hacer commit de un archivo `.lean`, compila su módulo por nombre:

```bash
lake build SeLe4n.Kernel.Scheduler.Operations
```

## Paso 4: Ejecutar el arnés de trazas

```bash
lake exe sele4n
```

El arnés lleva escenarios a través del núcleo: planificación, capacidades, IPC, ciclo de vida, flujo de información. Su salida debe coincidir línea por línea con `tests/fixtures/main_trace_smoke.expected`; el nivel 2 lo comprueba.

## Paso 5: Ejecutar las pruebas

Las pruebas se ordenan en niveles (tiers); cada nivel incluye los anteriores y se detiene en su primer fallo (`--continue` recoge todos los fallos).

### Niveles 0–1: higiene y compilación

```bash
./scripts/test_fast.sh
```

Las puertas de higiene (nombres, versiones, enlaces del sitio web, axiomas y otras) y la compilación completa de todas las bibliotecas, suites y puertas.

### Niveles 0–2: prueba de humo (mínimo antes de cualquier PR)

```bash
./scripts/test_smoke.sh
```

Añade la traza, el determinismo, la suite de estados negativos, las pruebas de Rust en el anfitrión y los oráculos del ticket lock y de las tablas de arranque.

### Niveles 0–3: prueba completa

```bash
./scripts/test_full.sh
```

Añade los anclajes de invariantes. Necesaria al cambiar teoremas, invariantes o anclajes del nivel 3.

### Niveles 0–4: prueba nocturna

```bash
NIGHTLY_ENABLE_EXPERIMENTAL=1 ./scripts/test_nightly.sh
```

Añade la aceptación SMP bajo QEMU y los candidatos nocturnos.

### Rust y el objetivo del núcleo

```bash
./scripts/test_rust.sh
./scripts/test_aarch64_cross_build.sh
```

`test_rust.sh` compila y prueba los crates en el anfitrión (con fmt y clippy); `test_aarch64_cross_build.sh` compila para el objetivo real del núcleo. Ejecuta ambos tras cualquier cambio en `rust/`: una compilación en el anfitrión omite todo bloque `#[cfg(target_arch = "aarch64")]`.

## Estructura del proyecto

| Ruta | Contenido |
|---|---|
| `SeLe4n/Prelude.lean` | Identificadores tipados, la mónada del núcleo |
| `SeLe4n/Machine.lean` | Primitivas del estado de la máquina |
| `SeLe4n/Model/` | Tipos de objeto, estado del sistema, almacén de objetos, constructor de arranque |
| `SeLe4n/Kernel/Scheduler/` | Transiciones del planificador, colas de ejecución por prioridad, vivacidad |
| `SeLe4n/Kernel/SchedContext/` | Contextos de planificación: presupuestos, recargas, colas de liberación |
| `SeLe4n/Kernel/Capability/` | CSpace: búsqueda, mint, copia, movimiento, borrado, revocación |
| `SeLe4n/Kernel/IPC/` | IPC de endpoints y notificaciones, anillos de espera, transferencia de capacidades |
| `SeLe4n/Kernel/Lifecycle/` | Suspensión y reanudación de hilos, retype, limpieza |
| `SeLe4n/Kernel/Architecture/` | Tablas de páginas ARM64, excepciones, interrupciones, TLB y caché, decodificación de registros y llamadas al sistema |
| `SeLe4n/Kernel/InformationFlow/` | Etiquetas de seguridad, proyección, no interferencia |
| `SeLe4n/Kernel/Concurrency/` | Cerrojos, modelo de memoria, supuestos SMP |
| `SeLe4n/Kernel/API.lean` | Interfaz pública del núcleo y despacho de llamadas al sistema |
| `SeLe4n/Platform/` | Contrato de plataforma, arranque, enlaces para Raspberry Pi 5 y QEMU `virt`, puente Lean↔Rust |
| `SeLe4n/Testing/` | Arnés de pruebas y constructores de estado |
| `tests/` | Suites de prueba ejecutables y fixtures |
| `rust/` | Capa de hardware del núcleo, runtime de Lean, crates de espacio de usuario |

El sistema de archivos es la lista de referencia; el mapa completo está en [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) §5.

### Separación Operations/Invariant

Cada subsistema del núcleo separa las transiciones ejecutables (`Operations.lean`) de sus pruebas de preservación verificadas por máquina (`Invariant.lean`). Cualquiera de los dos archivos puede ser un nodo que solo importa submódulos de un directorio del mismo nombre.

## Configurar el editor

### VS Code

1. Instala la [extensión de Lean 4](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4)
2. Abre el directorio del proyecto en VS Code
3. La extensión lee la cadena de herramientas de `lean-toolchain` y muestra los estados de prueba en el InfoView

### Neovim

Para Neovim existe [lean.nvim](https://github.com/Julian/lean.nvim), con funciones similares.

## El hook de pre-commit

El script de configuración instala el hook. A mano, y para comprobarlo:

```bash
./scripts/install_git_hooks.sh
./scripts/install_git_hooks.sh --check
```

El hook:

1. compila cada módulo `.lean` preparado con `lake build <Módulo.Ruta>`
2. rechaza `sorry` en el contenido preparado
3. ejecuta la puerta de nombres sobre el **índice de git** (prepara primero y luego ejecuta el nivel 0)
4. comprueba la sincronización de versiones cuando se prepara un archivo que lleva la versión

Nunca lo omitas con `--no-verify`.

## Próximos pasos

1. **Visión general** — el [README](README.md): arquitectura, estado y comparación con seL4
2. **Flujo de trabajo** — [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md): comandos, reglas y la lista de comprobación de PR
3. **Manual** — [`docs/gitbook/README.md`](../../../docs/gitbook/README.md): arquitectura, pruebas y el camino al hardware
4. **Contribuir** — la [guía de contribución](CONTRIBUTING.md)

## Problemas frecuentes

### No se encuentra `elan` o `lake`

```bash
source ~/.elan/env
```

Añade esta línea a `~/.bashrc` o `~/.zshrc` para que cada shell nuevo la tenga.

### Versión de Lean equivocada

```bash
elan show
```

La cadena de herramientas activa debe ser la que indica `lean-toolchain`. Si no lo es:

```bash
elan override set "$(cat lean-toolchain)"
```

### La compilación falla tras cambiar de rama

```bash
lake clean
lake build
```

Esto descarta la salida de compilación en `.lake/build` y compila de nuevo.

### Falta el objetivo de Rust

```bash
cd rust
rustup target add aarch64-unknown-none-softfloat
```

`rust/rust-toolchain.toml` solo se aplica dentro de `rust/`; ejecuta cargo desde allí, nunca con `--manifest-path` desde la raíz.

---

> Este documento traduce el inicio rápido del [README en inglés](../../../README.md#quick-start) y partes de [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md). En caso de discrepancia, prevalece la versión en inglés.
