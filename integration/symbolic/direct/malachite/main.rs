use malachite_tl::model::{props, Action, Config, Msg, State, Tendermint};
use stateright::Model;

include!(env!("MAL_STEP"));

// A terminal snapshot drops the votes. Under this delivery barrier every
// decided node has already cast both votes for the only proposal.
fn cast(n: &malachite_tl::model::Node, kind: usize) -> Option<(u8, u8)> {
    n.snap.last[kind].or_else(|| n.decided().map(|v| (0, v)))
}

// Drive scheduling directly from the Driver snapshots, never from step's results.
fn schedule(s: &State, input: u64) -> Option<Action> {
    assert!(input < 3);
    if s.nodes[0].want {
        return Some(Action::Value {
            node: 0,
            value: (1 + input % 2) as u8,
        });
    }
    let to = input as u8;
    let n = &s.nodes[input as usize];
    if n.decided().is_some() {
        return None;
    }
    let (_, value) = cast(&s.nodes[0], 0).unwrap();
    let msg = if s.nodes.iter().any(|p| cast(p, 0).is_none()) {
        if cast(n, 0).is_some() {
            return None;
        }
        Msg::Proposal {
            round: 0,
            value,
            pol: -1,
        }
    } else {
        let precommit = s.nodes.iter().all(|p| cast(p, 1).is_some());
        let from = (0..3).find(|&v| !n.snap.has_vote_from(0, precommit, v))?;
        Msg::Vote {
            from,
            precommit,
            round: 0,
            value,
        }
    };
    Some(Action::Deliver { to, msg })
}

fn project(m: &Tendermint, s: &State) -> [u64; 12] {
    assert!(
        props::no_fault(s) && props::no_honest_equivocation(m, s) && props::valid_decisions(m, s)
    );
    let mut out = [0; 12];
    out[3] = cast(&s.nodes[0], 0).map_or(0, |(_, v)| u64::from(v));
    out[4] = s.nodes.iter().all(|n| cast(n, 1).is_some()).into();
    let mut bad = !props::agreement(s);
    for (i, n) in s.nodes.iter().enumerate() {
        assert_eq!(n.snap.round, 0);
        out[i] = if n.decided().is_some() {
            5
        } else {
            u64::from(cast(n, 0).is_some())
                + n.snap.votes().filter(|v| v.2 != n.addr).count() as u64
        };
        out[5 + i] = n.snap.locked.map_or(0, |(v, _)| v.into());
        out[8 + i] = n.decided().unwrap_or(0).into();
        if let Some((r, v)) = cast(n, 1) {
            bad |= v != 0 && n.snap.locked != Some((v, r));
        }
    }
    out[11] = bad.into();
    out
}

fn replay(m: &Tendermint, trace: &[u64], verbose: bool) -> [u64; 12] {
    let mut s = m.init_states().pop().unwrap();
    let mut x = [0; 12];
    assert_eq!(x, project(m, &s));
    for &i in trace {
        let a = schedule(&s, i);
        if let Some(action) = a {
            let mut enabled = vec![];
            m.actions(&s, &mut enabled);
            assert!(
                enabled.contains(&action),
                "{action:?} absent from {enabled:?}"
            );
            s = m.next_state(&s, action).unwrap();
        }
        x = step(x, i);
        if verbose {
            println!("{i} {a:?} {x:?}");
        }
        assert_eq!(x, project(m, &s), "input {i}, {a:?}, {s:?}");
    }
    x
}

fn walk(m: &Tendermint, s: &State, x: [u64; 12], depth: usize, fault: u64) -> usize {
    let mut leaves = 0;
    let mut enabled = vec![];
    m.actions(s, &mut enabled);
    for i in 0..3 {
        let y = step(x, i);
        if let Some(a) = schedule(s, i) {
            assert!(depth < 15 && enabled.contains(&a));
            let t = m.next_state(s, a).unwrap();
            assert_eq!(y, project(m, &t));
            leaves += walk(m, &t, y, depth + 1, fault);
        } else {
            assert_eq!(x, y);
        }
    }
    if leaves == 0 {
        assert_eq!(depth, 15);
        assert_eq!(x[8..11], [x[3]; 3]);
        assert_eq!(x[11], fault);
        return 1;
    }
    leaves
}

fn main() {
    let m = Tendermint::new(Config {
        app_choice: true,
        adversary_budget: Some(0),
        ..Default::default()
    });
    let args: Vec<u64> = std::env::args()
        .skip(1)
        .map(|x| x.parse().unwrap())
        .collect();
    let fault = args[0];
    if args.len() > 1 {
        let end = replay(&m, &args[1..], true);
        assert_eq!(end[11], fault);
        return;
    }
    for v in 0..3 {
        let mut t = [0, 1, 2].repeat(5);
        t[0] = v;
        let end = replay(&m, &t, false);
        assert_eq!(end[11], fault);
        assert_eq!(end[8..11], [v % 2 + 1; 3]);
    }
    if std::env::var_os("MAL_EXHAUSTIVE").is_some() {
        let count = walk(&m, &m.init_states().pop().unwrap(), [0; 12], 0, fault);
        assert_eq!(count, 48600);
        println!("mutant={fault}: {count} complete schedules matched");
    }
    let mut seed = 7u64;
    for _ in 0..64 {
        let t: Vec<_> = (0..48)
            .map(|_| {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                (seed >> 32) % 3
            })
            .collect();
        replay(&m, &t, false);
    }
    println!("mutant={fault} 67 traces / 3117 steps matched");
}
