// SPDX-License-Identifier: GPL-3.0-or-later
//! Rust half of the ticket-lock oracle: drives the deployed
//! [`TicketLock`] (the kernel-entry lock) over a trace read on stdin and
//! prints one identity line per state, read back out of the lock's two
//! counters.  `tests/TicketLockOracle.lean` folds the Lean
//! `TicketLockState` over the same trace and prints the same lines;
//! `scripts/test_ticket_lock_oracle.sh` compares the two whole outputs.
//!
//! The trace format belongs to neither implementation, so the same traces
//! test whatever later replaces `ticket_lock.rs`.  One op per line, blank
//! lines ignored:
//!
//! * `start <u64>` (optional, first line only): both counters begin at this
//!   value, as if that many acquire/release pairs had run modulo 2^64.
//! * `acquire <core>`: the core takes a ticket.  A core that already holds
//!   one is skipped: the real lock would wedge, and the Lean spec makes
//!   the call a no-op.
//! * `release <core>`: the holder releases.  A core that does not hold the
//!   lock (read from the lock's `serving` word) is skipped, as the spec
//!   skips it.
//! * `force-release <core>`: issued to the lock whatever it holds.  It
//!   breaks the caller contract on purpose, so a harness can plant a trace
//!   whose two outputs must differ.
//!
//! Each line is `N=<next>;S=<serving>;H=<core|->;Q=<core:ticket,...>`, the
//! queue in ticket order.  Every value is read from the lock except which
//! core took which ticket, which only the caller knows (each core's ticket
//! lives in its own register on hardware).

use std::io::Read;

use sele4n_hal::ticket_lock::TicketLock;

/// Cores a trace may name: the kernel's core count today.
const NUM_CORES: usize = 4;

enum Op {
    Acquire(usize),
    Release(usize),
    ForceRelease,
}

fn parse(input: &str) -> Result<(u64, Vec<Op>), String> {
    let mut start = 0u64;
    let mut ops = Vec::new();
    for (i, raw) in input.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() {
            continue;
        }
        let (word, arg) = line
            .split_once(' ')
            .ok_or(format!("line {}: no operand", i + 1))?;
        if word == "start" {
            if !ops.is_empty() {
                return Err(format!("line {}: start after an op", i + 1));
            }
            start = arg
                .parse()
                .map_err(|_| format!("line {}: bad start", i + 1))?;
            continue;
        }
        // `force-release` names a core too, so traces stay one shape.
        let core: usize = arg
            .parse()
            .map_err(|_| format!("line {}: bad core", i + 1))?;
        if core >= NUM_CORES {
            return Err(format!("line {}: core {core} out of range", i + 1));
        }
        ops.push(match word {
            "acquire" => Op::Acquire(core),
            "release" => Op::Release(core),
            "force-release" => Op::ForceRelease,
            _ => return Err(format!("line {}: unknown op `{word}`", i + 1)),
        });
    }
    Ok((start, ops))
}

/// The identity line of the lock's present state.  `tickets[c]` is the
/// ticket core `c` took and has not released.
fn render(lock: &TicketLock, tickets: &[Option<u64>; NUM_CORES]) -> Result<String, String> {
    let next = lock.peek_next_ticket();
    let serving = lock.peek_serving();
    let outstanding = next.wrapping_sub(serving);
    let mut queue: Vec<(u64, usize)> = Vec::new();
    let mut holder = None;
    for (core, ticket) in tickets.iter().enumerate() {
        let Some(t) = *ticket else { continue };
        let offset = t.wrapping_sub(serving);
        if offset >= outstanding {
            return Err(format!(
                "core {core}'s ticket {t} lies outside [{serving}, {next})"
            ));
        }
        if offset == 0 {
            holder = Some(core);
        } else {
            queue.push((offset, core));
        }
    }
    if outstanding != tickets.iter().flatten().count() as u64 {
        return Err(format!(
            "{outstanding} tickets outstanding, {} taken",
            tickets.iter().flatten().count()
        ));
    }
    queue.sort_unstable();
    let h = holder.map_or("-".to_string(), |c| c.to_string());
    let q: Vec<String> = queue
        .iter()
        .map(|&(off, c)| format!("{c}:{}", serving.wrapping_add(off)))
        .collect();
    Ok(format!("N={next};S={serving};H={h};Q={}", q.join(",")))
}

fn run(start: u64, ops: &[Op]) -> Result<Vec<String>, String> {
    let lock = TicketLock::starting_at(start);
    let mut tickets: [Option<u64>; NUM_CORES] = [None; NUM_CORES];
    let mut out = vec![render(&lock, &tickets)?];
    for op in ops {
        match *op {
            Op::Acquire(c) => {
                if tickets[c].is_none() {
                    // A free lock is taken through the real `acquire`, which
                    // returns at once; a held one queues through
                    // `take_ticket`, the same capture without the spin a
                    // single-threaded driver cannot wait out.
                    let free = lock.peek_next_ticket() == lock.peek_serving();
                    tickets[c] = Some(if free {
                        lock.acquire()
                    } else {
                        lock.take_ticket()
                    });
                }
            }
            Op::Release(c) => {
                if tickets[c] == Some(lock.peek_serving()) {
                    lock.release();
                    tickets[c] = None;
                }
            }
            Op::ForceRelease => lock.release(),
        }
        out.push(render(&lock, &tickets)?);
    }
    Ok(out)
}

fn main() {
    let mut input = String::new();
    std::io::stdin()
        .read_to_string(&mut input)
        .expect("failed to read stdin");
    let (start, ops) = parse(&input).unwrap_or_else(|e| {
        eprintln!("ticket_lock_oracle: parse error: {e}");
        std::process::exit(2);
    });
    match run(start, &ops) {
        Ok(lines) => println!("{}", lines.join("\n")),
        Err(e) => {
            eprintln!("ticket_lock_oracle: the lock's words disagree with the taken tickets: {e}");
            std::process::exit(1);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lines(trace: &str) -> Result<Vec<String>, String> {
        let (start, ops) = parse(trace)?;
        run(start, &ops)
    }

    #[test]
    fn a_contended_trace_admits_waiters_in_ticket_order() {
        let out = lines("acquire 2\nacquire 0\nacquire 1\nrelease 2\nrelease 0").unwrap();
        assert_eq!(out[3], "N=3;S=0;H=2;Q=0:1,1:2");
        assert_eq!(out[5], "N=3;S=2;H=1;Q=");
    }

    #[test]
    fn the_queue_keeps_ticket_order_across_the_wraparound() {
        let out = lines("start 18446744073709551615\nacquire 1\nacquire 0\nacquire 3").unwrap();
        assert_eq!(out[3], "N=2;S=18446744073709551615;H=1;Q=0:0,3:1");
    }

    #[test]
    fn misuse_the_specification_ignores_is_skipped() {
        let out = lines("acquire 0\nacquire 0\nacquire 1\nrelease 1").unwrap();
        assert_eq!(out[2], out[1]);
        assert_eq!(out[4], out[3]);
    }

    #[test]
    fn a_planted_release_by_a_waiter_is_caught_in_the_lock_words() {
        assert!(lines("acquire 0\nacquire 1\nforce-release 1").is_err());
    }

    #[test]
    fn a_core_the_kernel_does_not_have_is_refused() {
        assert!(parse("acquire 4").is_err());
        assert!(parse("acquire 0\nstart 3").is_err());
    }
}
