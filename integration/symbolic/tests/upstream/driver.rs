// Inject the original method bodies only after checking the pinned file hashes.
// Use smaller structs with just the fields touched by the method bodies.
use srtl_symbolic::workloads::build;

type Instant = ();
const DEFAULT_MSS: usize = 1024;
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
#[derive(Debug)]
struct Full;
#[derive(Debug)]
struct Empty;
struct RingBuffer<T> {
    storage: [T; 4],
    read_at: usize,
    length: usize,
}
include!(env!("SRTL_PINNED_METHODS"));

fn check(inputs: &[u64]) {
    let raft = build("raft", 4096, false).unwrap();
    let reno = build("reno", 4096, false).unwrap();
    let ring = build("ring", 4096, false).unwrap();
    let mut a = raft.initial.clone();
    let mut b = reno.initial.clone();
    let mut c = ring.initial.clone();
    let mut p = Progress {
        matched: 3,
        next_idx: 5,
        paused: true,
    };
    let mut tcp = Reno::new();
    let mut fifo = RingBuffer {
        storage: [0u64; 4],
        read_at: 0,
        length: 4,
    };
    for &i in inputs {
        let advanced = p.maybe_update(i);
        assert_eq!(advanced, a[0] != p.matched);
        a = raft.step(&a, i);
        assert_eq!(a, [p.matched, p.next_idx, u64::from(p.paused), 0]);
        let flight = (i / 2) as usize * 1024;
        if i % 2 == 0 {
            tcp.on_loss((), flight);
        } else {
            tcp.on_rto((), flight);
        }
        b = reno.step(&b, i);
        assert_eq!(
            b,
            [
                tcp.cwnd as u64,
                tcp.ssthresh as u64,
                u64::from(tcp.in_fast_recovery),
                u64::from(tcp.in_rto_recovery),
                0
            ]
        );
        assert_eq!(*fifo.dequeue_one().unwrap(), c[5]);
        *fifo.enqueue_one().unwrap() = i;
        c = ring.step(&c, i);
        assert_eq!(c[0] as usize, fifo.read_at);
        assert_eq!(&c[1..5], &fifo.storage);
        assert!(!raft.is_bad(&a) && !reno.is_bad(&b) && !ring.is_bad(&c));
    }
}

#[test]
fn compare_pinned_methods() {
    // Complete 8^4 trace family, including duplicate events.
    for code in 0..4096u64 {
        check(&[code & 7, (code >> 3) & 7, (code >> 6) & 7, code >> 9]);
    }
    // Every possible input in first position, window cap edges and two wraps.
    for i in 0..4096 {
        check(&[i, 255, 256, 258, 4094, 4095, 0, 1]);
    }
}
