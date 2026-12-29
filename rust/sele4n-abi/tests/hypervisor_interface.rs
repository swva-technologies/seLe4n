// SPDX-License-Identifier: MIT
//! WS-VZ VZ2: the Rust mirror of the hypervisor interface renders the same
//! table as the Lean specification.
//!
//! `tests/HypervisorInterfaceSuite.lean` writes the specification's table
//! and checks it against `tests/fixtures/hypervisor_interface.expected`; this
//! test renders `sele4n_types::hypervisor` and `sele4n_abi::exit` the same
//! way and asserts the same bytes.  A label, tag, word layout or argument
//! list changed on one side alone fails one of the two.

use sele4n_abi::exit::{ExitReply, GuestExit};
use sele4n_types::hypervisor::{
    ArgWord, GuestSpaceFlags, HypervisorCapTarget, HypervisorObjectType, HypervisorOp,
    InterfaceCapType, MapRights, VcpuRegister, MAX_DOORBELLS, MAX_INTERRUPT_ROUTES,
    MAX_OVERFLOW_INTERRUPTS,
};
use sele4n_types::AccessRight;

const FIXTURE: &str = include_str!("../../../tests/fixtures/hypervisor_interface.expected");

fn joined(xs: Vec<String>) -> String {
    if xs.is_empty() {
        "-".to_string()
    } else {
        xs.join(",")
    }
}

fn yes_no(b: bool) -> &'static str {
    if b {
        "yes"
    } else {
        "no"
    }
}

fn object_name(t: HypervisorObjectType) -> &'static str {
    match t {
        HypervisorObjectType::GuestSpace => "guestSpace",
        HypervisorObjectType::Vcpu => "vcpu",
        HypervisorObjectType::DeviceSpace => "deviceSpace",
    }
}

fn cap_name(c: &InterfaceCapType) -> String {
    match c {
        InterfaceCapType::PageTable => "pageTable",
        InterfaceCapType::Frame => "frame",
        InterfaceCapType::Notification => "notification",
        InterfaceCapType::Tcb => "tcb",
        InterfaceCapType::CNode => "cnode",
        InterfaceCapType::IrqHandler => "irqHandler",
        InterfaceCapType::Object(t) => object_name(*t),
        InterfaceCapType::InterruptLine => "interruptLine",
        InterfaceCapType::DeviceControl => "deviceControl",
        InterfaceCapType::DeviceGroup => "deviceGroup",
    }
    .to_string()
}

fn arg_name(a: &ArgWord) -> String {
    lower_first(format!("{a:?}"))
}

fn right_name(r: Option<AccessRight>) -> &'static str {
    match r {
        None => "none",
        Some(AccessRight::Read) => "read",
        Some(AccessRight::Write) => "write",
        Some(AccessRight::Grant) => "grant",
        Some(_) => "other",
    }
}

fn lower_first(s: String) -> String {
    let mut c = s.chars();
    let first = c.next().unwrap().to_ascii_lowercase();
    core::iter::once(first).chain(c).collect()
}

fn words(ws: &[u64]) -> String {
    joined(ws.iter().map(|w| format!("{w:#x}")).collect())
}

fn lines() -> Vec<String> {
    let mut out = vec![
        "# The hypervisor interface: written by tests/HypervisorInterfaceSuite.lean,".to_string(),
        "# read by rust/sele4n-abi/tests/hypervisor_interface.rs".to_string(),
    ];
    for op in HypervisorOp::ALL {
        out.push(format!(
            "op {} label={} on={} right={} args={} trailing={} extras={} returns={}",
            lower_first(format!("{op:?}")),
            op.label(),
            joined(op.invoked_on().iter().map(cap_name).collect()),
            right_name(op.required_right()),
            joined(op.args().iter().map(arg_name).collect()),
            yes_no(op.trailing_values()),
            joined(op.extra_caps().iter().map(cap_name).collect()),
            if op.returns_message() {
                "message"
            } else {
                "unit"
            },
        ));
    }
    for t in HypervisorObjectType::ALL {
        out.push(format!("objectType {} tag={}", object_name(t), t.tag()));
    }
    for (n, t) in [
        (
            "interruptLine",
            HypervisorCapTarget::InterruptLine {
                space: 0xdead_beef,
                intid: 40,
            },
        ),
        (
            "deviceControl",
            HypervisorCapTarget::DeviceControl { unit: 3 },
        ),
        (
            "deviceGroup",
            HypervisorCapTarget::DeviceGroup {
                unit: 2,
                group: 0x1234_5678,
            },
        ),
    ] {
        out.push(format!(
            "capTarget {n} tag={} word={:#x}",
            t.tag_word(),
            t.word()
        ));
    }
    out.push(format!(
        "capacity doorbells={MAX_DOORBELLS} routes={MAX_INTERRUPT_ROUTES} overflow={MAX_OVERFLOW_INTERRUPTS}"
    ));
    for r in VcpuRegister::ALL {
        out.push(format!(
            "register {} index={} writable={}",
            lower_first(format!("{r:?}")),
            r.index(),
            yes_no(r.writable())
        ));
    }
    out.push(format!(
        "flags debugged={:#x} plain={:#x}",
        GuestSpaceFlags { debugged: true }.word(),
        GuestSpaceFlags { debugged: false }.word()
    ));
    let rights = |read, write, execute| {
        MapRights {
            read,
            write,
            execute,
        }
        .word()
    };
    out.push(format!(
        "rights read={:#x} readWrite={:#x} all={:#x}",
        rights(true, false, false),
        rights(true, true, false),
        rights(true, true, true)
    ));
    let hvc = 0x16u64 << 26;
    let smc = 0x17u64 << 26;
    let dabt = (0x24u64 << 26) | 0x100_0000;
    for (n, e) in [
        (
            "memory",
            GuestExit::Memory {
                syndrome: dabt,
                guest_address: 0x4000_1000,
                value: 7,
            },
        ),
        (
            "instruction",
            GuestExit::Instruction {
                syndrome: 0x18 << 26,
                value: u64::MAX,
            },
        ),
        (
            "hvc",
            GuestExit::Call {
                syndrome: hvc,
                args: [0x8400_0000, 1, 2, 3],
            },
        ),
        (
            "smc",
            GuestExit::Call {
                syndrome: smc,
                args: [u64::MAX, 0, 0, 0],
            },
        ),
        ("maintenance", GuestExit::Maintenance { intid: 40 }),
        (
            "privateInterrupt",
            GuestExit::PrivateInterrupt { intid: 27 },
        ),
    ] {
        let m = e.encode();
        assert_eq!(GuestExit::decode(m.tag, m.words()), Some(e));
        out.push(format!("exit {n} tag={} words={}", m.tag, words(m.words())));
    }
    for r in [
        ExitReply {
            advance: false,
            write: None,
        },
        ExitReply {
            advance: true,
            write: None,
        },
        ExitReply {
            advance: false,
            write: Some(0),
        },
        ExitReply {
            advance: true,
            write: Some(u64::MAX),
        },
    ] {
        assert_eq!(ExitReply::decode(&r.encode()), Some(r));
        out.push(format!(
            "reply advance={} write={} words={}",
            yes_no(r.advance),
            match r.write {
                Some(v) => format!("{v:#x}"),
                None => "none".to_string(),
            },
            words(&r.encode())
        ));
    }
    out
}

#[test]
fn the_rust_interface_renders_the_lean_table() {
    let rendered = lines().join("\n") + "\n";
    assert_eq!(
        rendered, FIXTURE,
        "the Rust hypervisor interface differs from tests/fixtures/hypervisor_interface.expected"
    );
}
