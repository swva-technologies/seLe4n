// SPDX-License-Identifier: MIT
//! WS-VZ VZ2: the Rust mirror of the hypervisor interface renders the same
//! table as the Lean specification.
//!
//! `tests/HypervisorInterfaceSuite.lean` writes the specification's table
//! and checks it against `tests/fixtures/hypervisor_interface.expected`; this
//! test renders `sele4n_types::hypervisor` and `sele4n_abi::exit` the same
//! way and asserts the same bytes.  A label, tag, word layout or argument
//! list changed on one side alone fails one of the two.

use sele4n_abi::exit::{CallKind, ExitReply, GuestExit};
use sele4n_types::hypervisor::{
    ArgWord, DoorbellMatch, GuestSpaceFlags, HypervisorCapTarget, HypervisorObjectType,
    HypervisorOp, InjectFlags, InterfaceCapType, InterruptState, MapRights, VcpuRegister,
    MAX_DOORBELLS, MAX_INTERRUPT_ROUTES, MAX_OVERFLOW_INTERRUPTS,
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
        InterfaceCapType::Untyped => "untyped",
        InterfaceCapType::IrqHandler => "irqHandler",
        InterfaceCapType::Object(t) => object_name(*t),
        InterfaceCapType::InterruptLine => "interruptLine",
        InterfaceCapType::DeviceControl => "deviceControl",
        InterfaceCapType::DeviceGroup => "deviceGroup",
        InterfaceCapType::SharedRegion => "sharedRegion",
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

fn opt_word(o: Option<u64>) -> String {
    match o {
        Some(v) => format!("{v:#x}"),
        None => "-".to_string(),
    }
}

fn lines() -> Vec<String> {
    let mut out = vec![
        "# The hypervisor interface: written by tests/HypervisorInterfaceSuite.lean,".to_string(),
        "# read by rust/sele4n-abi/tests/hypervisor_interface.rs".to_string(),
    ];
    for op in HypervisorOp::ALL {
        out.push(format!(
            "op {} label={} on={} right={} args={} trailing={} extras={} extraRights={} returns={}",
            lower_first(format!("{op:?}")),
            op.label(),
            joined(op.invoked_on().iter().map(cap_name).collect()),
            right_name(op.required_right()),
            joined(op.args().iter().map(arg_name).collect()),
            yes_no(op.trailing_values()),
            joined(op.extra_caps().iter().map(cap_name).collect()),
            joined(
                op.extra_cap_rights()
                    .iter()
                    .map(|r| right_name(*r).to_string())
                    .collect()
            ),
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
        (
            "sharedRegion",
            HypervisorCapTarget::SharedRegion { frame: 0x89ab_cdef },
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
            "callExitInstruction",
            GuestExit::Instruction {
                syndrome: hvc + 1,
                value: 0,
            },
        ),
        (
            "hvc",
            GuestExit::Call {
                kind: CallKind::Hypervisor,
                args: [0x8400_0000, 1, 2, 3],
            },
        ),
        (
            "smc",
            GuestExit::Call {
                kind: CallKind::Secure,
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
    for x in [
        [None, None, None, None],
        [None, None, None, None],
        [Some(0), None, None, None],
        [Some(u64::MAX), None, None, None],
        [None, Some(1), None, Some(3)],
        [Some(4), Some(5), Some(6), Some(7)],
    ]
    .iter()
    .zip([false, true, false, true, true, false])
    {
        let r = ExitReply {
            advance: x.1,
            x: *x.0,
        };
        let w = r.encode();
        assert_eq!(ExitReply::decode(w.words()), Some(r));
        out.push(format!(
            "reply advance={} x0={} x1={} x2={} x3={} words={}",
            yes_no(r.advance),
            opt_word(r.x[0]),
            opt_word(r.x[1]),
            opt_word(r.x[2]),
            opt_word(r.x[3]),
            words(w.words())
        ));
    }
    for (width_log2, match_value) in [(0, false), (2, true), (3, true)] {
        let m = DoorbellMatch {
            width_log2,
            match_value,
        };
        assert_eq!(DoorbellMatch::from_word(m.word()), Some(m));
        out.push(format!(
            "doorbellMatch width={} value={} word={:#x}",
            m.width(),
            yes_no(m.match_value),
            m.word()
        ));
    }
    for (notify_on_end, source) in [(false, 0), (true, 0), (true, 5), (false, 7)] {
        let f = InjectFlags {
            notify_on_end,
            source,
        };
        assert_eq!(InjectFlags::from_word(f.word()), Some(f));
        out.push(format!(
            "injectFlags notify={} source={} word={:#x}",
            yes_no(f.notify_on_end),
            f.source,
            f.word()
        ));
    }
    for st in InterruptState::ALL {
        out.push(format!(
            "interruptState {} word={:#x}",
            lower_first(format!("{st:?}")),
            st.word()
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
