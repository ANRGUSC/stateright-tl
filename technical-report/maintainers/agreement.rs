//! Two systems, one observation vocabulary. Compile the same Model against
//! the cumulative upstream proposal and the fork (see agreement_check.py).
use stateright::Model;
#[cfg(not(exact))]
use stateright::{Checker, Property};

#[derive(Clone, Copy)]
struct Agreement {
    relapse: bool,
    #[cfg(not(exact))]
    query: Query,
}

// 0 = divided, 1 = agree, 2 = final. State 1 may persist without finalizing.
impl Model for Agreement {
    type State = u8;
    type Action = u8;
    fn init_states(&self) -> Vec<u8> {
        vec![0]
    }
    fn actions(&self, s: &u8, out: &mut Vec<u8>) {
        match s {
            0 => out.push(1),
            1 => {
                out.extend([1, 2]);
                if self.relapse {
                    out.push(0);
                }
            }
            2 => out.push(2),
            _ => unreachable!(),
        }
    }
    fn next_state(&self, _: &u8, to: u8) -> Option<u8> {
        Some(to)
    }
    #[cfg(not(exact))]
    fn properties(&self) -> Vec<Property<Self>> {
        let q = |m: &Self, s: &u8| m.query.q & (1u8 << s) != 0;
        let p = |m: &Self, s: &u8| m.query.p & (1u8 << s) != 0;
        vec![match self.query.kind {
            "always" => Property::always("test", q),
            "sometimes" => Property::sometimes("test", q),
            "eventually" => Property::eventually("test", q),
            "always_reachable" => Property::always_reachable("test", q),
            "leads_to" => Property::leads_to("test", p, q),
            _ => unreachable!(),
        }]
    }
}

#[cfg(not(exact))]
#[derive(Clone, Copy)]
struct Query {
    kind: &'static str,
    p: u8,
    q: u8,
}

#[cfg(not(exact))]
fn main() {
    println!("property,trigger_mask,goal_mask,bfs_fixed,bfs_relapse,dfs_fixed,dfs_relapse");
    for kind in [
        "always",
        "sometimes",
        "eventually",
        "always_reachable",
        "leads_to",
    ] {
        let triggers = if kind == "leads_to" { 8 } else { 1 };
        for p in 0..triggers {
            for q in 0..8 {
                let check = |relapse, bfs| {
                    let b = Agreement {
                        relapse,
                        query: Query { kind, p, q },
                    }
                    .checker()
                    .threads(1);
                    let found = if bfs {
                        b.spawn_bfs().join().discovery("test").is_some()
                    } else {
                        b.spawn_dfs().join().discovery("test").is_some()
                    };
                    found == (kind == "sometimes")
                };
                // From 0, a goal containing 0 or 1 is inevitable. From 1 or
                // 2 the self-loop makes membership at the source necessary.
                let expected = match kind {
                    "always" => q == 7,
                    "sometimes" => q != 0,
                    "eventually" => q & 3 != 0,
                    "always_reachable" => q & 4 != 0,
                    "leads_to" => (p & 1 == 0 || q & 3 != 0) && (p & 6 & !q == 0),
                    _ => unreachable!(),
                };
                let a = check(false, true);
                let b = check(true, true);
                let c = check(false, false);
                let d = check(true, false);
                assert_eq!([a, b, c, d], [expected; 4], "{kind} {p} {q}");
                println!("{kind},{p},{q},{a},{b},{c},{d}");
            }
        }
    }
}

#[cfg(exact)]
fn main() {
    use stateright::temporal::*;
    for relapse in [false, true] {
        let m = Agreement { relapse };
        let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
        let agree = Formula::state("agree", |s: &u8| *s != 0);
        let recur = agree.clone().eventually().always();
        let stable = agree.always().eventually();
        assert_eq!(g.check(&recur, &[]), Verdict::Verified);
        let result = g.check(&stable, &[]);
        match &result {
            Verdict::Verified if !relapse => (),
            Verdict::Violated(t) if relapse => {
                assert!(g.replay(t) && g.holds(t, &stable) == Some(false));
                assert_eq!(g.holds(t, &recur), Some(true));
                println!("{}", g.display(t).unwrap());
            }
            _ => panic!("unexpected {result:?}"),
        }
        println!(
            "relapse={relapse} GF=true FG={}",
            result == Verdict::Verified
        );
    }
}
