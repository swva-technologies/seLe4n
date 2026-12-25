/*
 * seLe4n  - A Lean Microkernel
 * Copyright (C) 2026  Adam Hall
 * This program comes with ABSOLUTELY NO WARRANTY.
 * This is free software, and you are welcome to redistribute it
 * under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
 *
 * The bare-metal Lean runtime's stand-in for mimalloc's header.
 *
 * The toolchain's `config.h` selects `LEAN_MIMALLOC`, and `lean.h` then
 * includes `<lean/mimalloc.h>` and calls three things from it.  The image
 * links no mimalloc: every C file of the kernel archive is compiled with this
 * directory ahead of the toolchain's include path, so this file is the header
 * read, and the HAL's heap (`rust/sele4n-hal/src/lean_heap.rs`) defines the
 * functions it declares.
 *
 * - `MI_SMALL_SIZE_MAX` is `LEAN_MAX_SMALL_OBJECT_SIZE` (4096), not
 *   mimalloc's own limit: `lean_alloc_small_object` then hands every small
 *   object to `lean_alloc_small_object_core`, which the heap defines.
 * - `mi_malloc` is reached only above `MI_SMALL_SIZE_MAX`, which no small
 *   object is.  It is declared so that `lean.h` compiles, with an `error`
 *   attribute, so a call the optimiser does not remove stops the compile.
 * - `mi_free` is what `lean_free_small_object` calls; the heap defines it.
 *
 * `scripts/build_lean_aarch64_archive.py` checks that `MI_SMALL_SIZE_MAX`
 * equals `lean.h`'s `LEAN_MAX_SMALL_OBJECT_SIZE`, and that the archive calls
 * `lean_alloc_small_object_core` and `mi_free` and no other `mi_*` symbol,
 * which is what shows this was the header actually read.
 */
#pragma once
#include <stddef.h>

#define MI_SMALL_SIZE_MAX 4096

void * mi_malloc(size_t size)
    __attribute__((error("lean.h reached mi_malloc: a small object above MI_SMALL_SIZE_MAX")));
void mi_free(void * p);
