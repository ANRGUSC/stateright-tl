// Appended to the generated depth-free copies. Prints concrete executions of
// the native model so Python can compare encodings and filter candidates.
mod free {
    use stateright::{Checker, Model};
    use std::fmt::Debug;
    use std::hash::Hash;

    fn step<M: Model>(m: &M, s: &M::State, a: M::Action) -> M::State {
        m.next_state(s, a).expect("illegal action")
    }
    /// Random legal walks. Every line is `<action>|<state fields> <bad>`.
    pub fn sample<M: Model>(m: &M, walks: usize, len: usize, show: impl Fn(&M, &M::State, &str))
    where
        M::Action: Copy + ToString,
    {
        let mut r = 0x9e37_79b9_7f4a_7c15_u64;
        for _ in 0..walks {
            let mut s = m.init_states().remove(0);
            show(m, &s, "");
            for _ in 0..len {
                let mut acts = vec![];
                m.actions(&s, &mut acts);
                r ^= r << 13;
                r ^= r >> 7;
                r ^= r << 17;
                let a = acts[(r >> 20) as usize % acts.len()];
                s = step(m, &s, a);
                show(m, &s, &a.to_string());
            }
        }
    }
    pub fn trace<M: Model>(m: &M, actions: &[String], show: impl Fn(&M, &M::State, &str))
    where
        M::Action: TryFrom<u32>,
    {
        let mut s = m.init_states().remove(0);
        show(m, &s, "");
        for a in actions {
            let n: u32 = a.parse().expect("action");
            s = step(m, &s, M::Action::try_from(n).ok().expect("action range"));
            show(m, &s, a);
        }
    }
    /// Every action sequence up to `depth`, without merging states.
    pub fn tree<M: Model>(m: &M, depth: usize, show: impl Fn(&M, &M::State, &str))
    where
        M::Action: Clone + ToString,
    {
        let mut stack = vec![(m.init_states().remove(0), String::new(), 0)];
        while let Some((s, path, d)) = stack.pop() {
            show(m, &s, &path);
            if d < depth {
                let mut acts = vec![];
                m.actions(&s, &mut acts);
                for a in acts {
                    let path = format!("{path} {}", a.to_string());
                    stack.push((step(m, &s, a), path, d + 1));
                }
            }
        }
    }
    /// Runs until the frontier is empty. States carry no depth, so PASS is an
    /// unbounded verdict for this input domain.
    pub fn bfs<M>(m: M)
    where
        M: Model + Send + Sync + 'static,
        M::State: Clone + Debug + Hash + PartialEq + Send + Sync,
        M::Action: Clone + Debug + PartialEq + Send + Sync,
    {
        let c = m.checker().threads(1).spawn_bfs().join();
        assert!(c.is_done());
        let found = c.discoveries().into_values().next();
        match found {
            Some(p) => println!("FAIL {:?}", p.into_actions()),
            None => println!(
                "PASS states={} transitions={} diameter={}",
                c.unique_state_count(),
                c.state_count(),
                c.max_depth()
            ),
        }
    }
}
