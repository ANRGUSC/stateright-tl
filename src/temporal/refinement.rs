//! Sufficient forward simulation and progress preservation under a supplied map.
use super::*;

impl<M: Model> Graph<'_, M> {
    /// Check every initial, state observation and completed edge against an abstract graph.
    /// A hidden step maps to None and must match an actual completion edge there.
    pub fn simulates<B: Model>(
        &self,
        spec: &Graph<'_, B>,
        map: impl Fn(&M::State) -> B::State,
        action: impl Fn(&M::State, Option<&M::Action>, &M::State) -> Option<B::Action>,
        observe: impl Fn(&M::State, &B::State) -> bool,
    ) -> Verdict
    where
        B::State: Hash + Eq,
        B::Action: PartialEq,
    {
        let ids: HashMap<_, _> = spec
            .states
            .iter()
            .enumerate()
            .map(|(i, s)| (s, i))
            .collect();
        let mapped: Vec<_> = self
            .states
            .iter()
            .map(|s| ids.get(&map(s)).copied())
            .collect();
        for &r in &self.roots {
            if !mapped[r].is_some_and(|i| spec.roots.contains(&i)) {
                return Verdict::Violated(self.path(r));
            }
        }
        for (i, s) in self.states.iter().enumerate() {
            if let Err(r) = self.limits.poll() {
                return Verdict::Inconclusive(r);
            }
            let Some(u) = mapped[i] else {
                return Verdict::Violated(self.path(i));
            };
            if !observe(s, &spec.states[u]) {
                return Verdict::Violated(self.path(i));
            }
            for (k, e) in self.out[i].iter().enumerate() {
                let label = action(s, e.action.as_ref(), &self.states[e.to]);
                if !spec.out[u]
                    .iter()
                    .any(|a| Some(a.to) == mapped[e.to] && a.action == label)
                {
                    let mut t = self.path(i);
                    t.prefix.push((i, k));
                    return Verdict::Violated(t);
                }
            }
        }
        Verdict::Verified
    }
    /// Convert abstract fairness into a formula using abstract enabledness, even
    /// if no corresponding concrete transition exists. Pull back after simulation.
    pub fn fairness_formula(
        &self,
        fs: &[Fairness<M::State, M::Action>],
    ) -> Result<Formula<M::State, M::Action>, Reason>
    where
        M::State: Hash + Eq + Clone + 'static,
        M::Action: PartialEq + Clone + 'static,
    {
        let (bits, _) = self.valuations(fs)?;
        Ok(Formula::all(fs.iter().enumerate().map(|(j, f)| {
            let enabled: std::collections::HashSet<_> = self
                .states
                .iter()
                .enumerate()
                .filter(|(i, _)| bits.state_bits[*i].get(j as u32))
                .map(|(_, s)| s.clone())
                .collect();
            let mut taken = vec![];
            for (i, row) in self.out.iter().enumerate() {
                for (k, e) in row.iter().enumerate() {
                    if bits.edges[i][k].1.get(j as u32) {
                        taken.push((
                            self.states[i].clone(),
                            e.action.clone(),
                            self.states[e.to].clone(),
                        ))
                    }
                }
            }
            let en = Formula::state(format!("enabled {}", f.name), move |s| enabled.contains(s));
            let step = Formula::step(format!("taken {}", f.name), move |s, a, t| {
                taken
                    .iter()
                    .any(|(x, b, y)| s == x && a == b.as_ref() && t == y)
            });
            let premise = if f.strong {
                en.eventually().always()
            } else {
                en.always().eventually()
            };
            premise.implies(step.eventually().always())
        })))
    }
}
