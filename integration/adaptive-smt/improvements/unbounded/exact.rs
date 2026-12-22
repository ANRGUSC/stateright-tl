//! One native call per stdin line, from an arbitrary u64 state. Reports a panic
//! as PANIC, so the same input shows checked and wrapping builds side by side.
use std::io::{stdin, stdout, BufRead, BufWriter, Write};
use std::panic::{catch_unwind, set_hook};
type Instant = ();
struct Progress {
    matched: u64,
    next_idx: u64,
    paused: bool,
}
struct Reno {
    cwnd: usize,
    mss: usize,
    ssthresh: usize,
    rwnd: usize,
    in_fast_recovery: bool,
    in_rto_recovery: bool,
}
include!(env!("EXTRACTED_METHODS"));

fn call(raft: bool, v: &[u64]) -> Vec<u64> {
    if raft {
        let mut p = Progress {
            matched: v[0],
            next_idx: v[1],
            paused: v[2] == 1,
        };
        let advanced = p.maybe_update(v[3]);
        vec![p.matched, p.next_idx, p.paused.into(), advanced.into()]
    } else {
        let mut p = Reno {
            cwnd: v[0] as usize,
            mss: v[1] as usize,
            ssthresh: v[2] as usize,
            rwnd: v[3] as usize,
            in_fast_recovery: v[4] == 1,
            in_rto_recovery: v[5] == 1,
        };
        if v[6] == 1 {
            p.on_rto((), v[7] as usize);
        } else {
            p.on_loss((), v[7] as usize);
        }
        vec![
            p.cwnd as u64,
            p.mss as u64,
            p.ssthresh as u64,
            p.rwnd as u64,
            p.in_fast_recovery.into(),
            p.in_rto_recovery.into(),
        ]
    }
}
fn main() {
    assert_eq!(usize::BITS, 64);
    let raft = match std::env::args().nth(1).as_deref() {
        Some("raft") => true,
        Some("reno") => false,
        _ => panic!("raft or reno"),
    };
    set_hook(Box::new(|_| {}));
    let mut out = BufWriter::new(stdout());
    for line in stdin().lock().lines() {
        let line = line.unwrap();
        let v: Vec<u64> = line.split(' ').map(|x| x.parse().unwrap()).collect();
        match catch_unwind(|| call(raft, &v)) {
            Ok(r) => {
                let r: Vec<_> = r.iter().map(u64::to_string).collect();
                writeln!(out, "{}", r.join(" ")).unwrap()
            }
            Err(_) => writeln!(out, "PANIC").unwrap(),
        }
    }
}
