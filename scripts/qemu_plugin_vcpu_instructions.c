/*
 * seLe4n  - A Lean Microkernel
 * Copyright (C) 2026  Adam Hall
 * This program comes with ABSOLUTELY NO WARRANTY.
 * This is free software, and you are welcome to redistribute it
 * under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
 *
 * WS-PF PF1: each PE's own instructions retired, for the allocation driver's
 * cost readings.
 *
 * Under `-icount` the cycle counter counts every PE's instructions, because the
 * virtual clock is shared, so a reading on one PE takes in what the others ran
 * meanwhile.  This plugin keeps one count per vCPU and hands it to the guest:
 * the driver reads `PMCCNTR_EL0` into x9 and then executes `hint #91`, a NOP to
 * the architecture; before that NOP runs, the plugin writes x9 with the vCPU's
 * own count of instructions retired up to and including the `mrs`.  Without
 * the plugin x9 keeps the cycle counter's value.
 *
 * The count is added per translation block (`n` instructions as the block
 * starts, by a callback: QEMU's inline counters changed what the guest ran) and the marker subtracts the instructions of its block that follow
 * it, so the figure is exact for a block that runs to its end; the driver's
 * window runs with interrupts masked.
 */
#include <glib.h>
#include <qemu-plugin.h>
#include <stdint.h>
#include <string.h>

QEMU_PLUGIN_EXPORT int qemu_plugin_version = QEMU_PLUGIN_VERSION;

#define MARKER 0xd5032b7fu /* hint #91 */
#define MAX_VCPUS 64

static uint64_t count[MAX_VCPUS];
static struct qemu_plugin_register *x9[MAX_VCPUS];

static void vcpu_init(unsigned int vcpu, void *unused)
{
    (void)unused;
    g_autoptr(GArray) regs = qemu_plugin_get_registers();
    for (guint i = 0; regs && i < regs->len; i++) {
        qemu_plugin_reg_descriptor *d = &g_array_index(regs, qemu_plugin_reg_descriptor, i);
        if (vcpu < MAX_VCPUS && strcmp(d->name, "x9") == 0) {
            x9[vcpu] = d->handle;
        }
    }
}

static void marker(unsigned int vcpu, void *after)
{
    uint64_t value = (vcpu < MAX_VCPUS ? count[vcpu] : 0) - (uint64_t)(uintptr_t)after;
    GByteArray *buf = g_byte_array_new();
    g_byte_array_append(buf, (const guint8 *)&value, sizeof value);
    if (vcpu < MAX_VCPUS && x9[vcpu] != NULL) {
        qemu_plugin_write_register(x9[vcpu], buf);
    }
    g_byte_array_free(buf, TRUE);
}

static void block(unsigned int vcpu, void *n)
{
    if (vcpu < MAX_VCPUS) {
        count[vcpu] += (uint64_t)(uintptr_t)n;
    }
}

static void translate(struct qemu_plugin_tb *tb, void *unused)
{
    (void)unused;
    size_t n = qemu_plugin_tb_n_insns(tb);
    qemu_plugin_register_vcpu_tb_exec_cb(tb, block, QEMU_PLUGIN_CB_NO_REGS, (void *)(uintptr_t)n);
    for (size_t i = 0; i < n; i++) {
        struct qemu_plugin_insn *insn = qemu_plugin_tb_get_insn(tb, i);
        uint32_t word = 0;
        if (qemu_plugin_insn_size(insn) == 4 &&
            qemu_plugin_insn_data(insn, &word, sizeof word) == sizeof word && word == MARKER) {
            /* The marker itself has not run when its callback does. */
            qemu_plugin_register_vcpu_insn_exec_cb(insn, marker, QEMU_PLUGIN_CB_RW_REGS,
                                                   (void *)(uintptr_t)(n - i));
        }
    }
}

QEMU_PLUGIN_EXPORT int qemu_plugin_install(qemu_plugin_id_t id, const qemu_info_t *info,
                                           int argc, char **argv)
{
    (void)info;
    (void)argc;
    (void)argv;
    qemu_plugin_register_vcpu_init_cb(id, vcpu_init, NULL);
    qemu_plugin_register_vcpu_tb_trans_cb(id, translate, NULL);
    return 0;
}
