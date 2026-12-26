use srtl_symbolic::workloads::{NAMES, build};

#[test]
fn workload_domains_and_sentinels() {
    assert!(build("unknown", 8, false).is_err());
    for name in NAMES {
        for size in [0, 4097, u64::MAX] {
            assert!(build(name, size, false).is_err());
        }
        for size in [1, 4096] {
            for mutant in [false, true] {
                let p = build(name, size, mutant).unwrap();
                p.validate(32).unwrap();
                assert!(!p.is_bad(&p.initial));
            }
        }
    }
    let reno = build("reno", 4096, false).unwrap();
    let loss = reno.step(&reno.initial, 4094);
    assert_eq!(loss, [68608, 2047 * 512, 1, 0, 0]);
    assert!(loss[1] < reno.initial[1]);
    assert_eq!(reno.step(&loss, 0), loss);
    let rto = reno.step(&loss, 1);
    assert_eq!(rto, [1024, 2048, 0, 1, 0]);
    assert_eq!(reno.step(&rto, 4095), rto);
}

#[test]
fn mutations_fail_only_after_the_trigger() {
    for (name, actions) in [
        ("raft", &[1, 3, 4][..]),
        ("reno", &[2, 7, 3]),
        ("ring", &[1, 2, 3, 4]),
    ] {
        for mutant in [false, true] {
            let p = build(name, 8, mutant).unwrap();
            let mut state = p.initial.clone();
            for &a in actions {
                assert!(!p.is_bad(&state));
                state = p.step(&state, a);
            }
            assert_eq!(p.is_bad(&state), mutant, "{name}");
        }
    }
}

#[test]
fn exhaustive_small_traces() {
    // 8^4 event sequences, including the first ring wrap and duplicate RTOs.
    let raft = build("raft", 8, false).unwrap();
    let reno = build("reno", 8, false).unwrap();
    let ring = build("ring", 8, false).unwrap();
    for code in 0..4096 {
        let mut a = raft.initial.clone();
        let mut b = reno.initial.clone();
        let mut c = ring.initial.clone();
        let mut high = 3;
        let mut history = [0; 4];
        for d in 0..4 {
            let input = (code >> (3 * d)) & 7u64;
            a = raft.step(&a, input);
            b = reno.step(&b, input);
            c = ring.step(&c, input);
            high = high.max(input);
            assert_eq!(a, [high, 5.max(high + 1), u64::from(high == 3), 0]);
            // Here flight <= 3072, so all cuts hit the two-MSS floor.
            assert_eq!(b[1], 2048);
            assert_eq!(b[0], if input % 2 == 1 { 1024 } else { 5120 });
            history.rotate_left(1);
            history[3] = input;
            assert_eq!(&c[5..], &history);
            assert_eq!(c[1 + c[0] as usize], history[0]);
            assert!(!raft.is_bad(&a) && !reno.is_bad(&b) && !ring.is_bad(&c));
        }
    }
}
