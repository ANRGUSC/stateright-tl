include!("native.rs");
// The extractor only accepts scalar comparisons, not Range::contains.
#[allow(clippy::manual_range_contains)]
mod clean {
    include!("../step.rs");
}
#[allow(clippy::manual_range_contains)]
mod fault {
    include!(concat!(env!("OUT_DIR"), "/fault.rs"));
}

fn check(m: &Native, s: &State, x: u64, fault: bool) -> Option<State> {
    let current = project(s, &actions(m, s));
    let next = if fault {
        fault::step(current, x)
    } else {
        clean::step(current, x)
    };
    let after = apply(m, s, x, fault);
    let observed = after
        .as_ref()
        .map_or(current, |t| project(t, &actions(m, t)));
    assert_eq!(next, observed, "{current:?} input={x} fault={fault}");
    after
}
fn main() {
    let mut args = std::env::args().skip(1);
    let fault = match args.next().as_deref() {
        Some("normal") => false,
        Some("fault") => true,
        _ => panic!("normal|fault INPUT..."),
    };
    let m = model();
    let mut s = m.init_states().pop().unwrap();
    for input in args {
        let x = input.parse().unwrap();
        assert!(x < 16);
        if let Some(t) = check(&m, &s, x, fault) {
            s = t;
        }
    }
    println!(
        "projection={:?} violation={}",
        project(&s, &actions(&m, &s)),
        !raft::safe(&s)
    );
    assert_eq!(
        fault,
        !raft::safe(&s),
        "expected a violating witness in fault mode, a clean prefix otherwise"
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    fn walk(m: &Native, s: &State, fault: bool, stats: &mut [usize; 3]) {
        stats[0] += 1;
        if !raft::safe(s) {
            stats[1] += 1;
        }
        if s.actor_states[2].commit_length == 1 {
            stats[2] += 1;
        }
        for x in 0..16 {
            if let Some(t) = check(m, s, x, fault) {
                walk(m, &t, fault, stats);
            }
        }
    }
    #[test]
    fn all_scheduled_interleavings() {
        let m = model();
        let s = m.init_states().pop().unwrap();
        assert_eq!(project(&s, &actions(&m, &s)), [0; 4]);
        for fault in [false, true] {
            let mut stats = [0; 3];
            walk(&m, &s, fault, &mut stats);
            println!(
                "fault={fault} prefixes={} violations={} follower_commits={}",
                stats[0], stats[1], stats[2]
            );
            assert_eq!(stats[1] != 0, fault);
            assert!(stats[2] > 0);
        }
    }
}
