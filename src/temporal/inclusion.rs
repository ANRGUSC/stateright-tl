//! Ramsey inclusion for synchronous observations with state-dependent fairness.
//! A profile retains every path alternative and its sets of requests/responses.
//! See docs/temporal/inclusion.md for the linked-pair argument and costs.
use super::*;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum Inclusion<L> {
    Included { profiles: usize },
    Violated { prefix: Vec<L>, period: Vec<L> },
    Inconclusive(Reason),
}

/// A single letter is emitted on every completed edge, including silent steps.
pub struct TraceLanguage<'a, M: Model, L> {
    graph: &'a Graph<'a, M>,
    start: Vec<usize>,
    letters: BTreeMap<L, Relation>,
}
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
struct Segment {
    src: usize,
    dst: usize,
    requested: BTreeSet<usize>,
    answered: BTreeSet<usize>,
}
type Relation = BTreeSet<Segment>;
#[derive(Clone, Hash, Eq, PartialEq)]
struct Profile(Relation, Relation);
type Link = Option<(usize, usize)>;

impl<'a, M: Model> Graph<'a, M> {
    /// Construct a labeled language under the supplied fair-action assumptions.
    pub fn language<L: Ord>(
        &'a self,
        observe: impl Fn(&M::State, Option<&M::Action>, &M::State) -> L,
        fs: &[Fairness<M::State, M::Action>],
    ) -> Result<TraceLanguage<'a, M, L>, Reason> {
        let (bits, _) = self.valuations(fs)?;
        let mut letters: BTreeMap<L, Relation> = BTreeMap::new();
        for (s, row) in self.out.iter().enumerate() {
            self.limits.poll()?;
            for (k, e) in row.iter().enumerate() {
                let label = observe(&self.states[s], e.action.as_ref(), &self.states[e.to]);
                let mut requested = BTreeSet::new();
                let mut answered = BTreeSet::new();
                for (j, f) in fs.iter().enumerate() {
                    let en = bits.state_bits[s].get(j as u32);
                    if en || !f.strong {
                        requested.insert(j);
                    }
                    if bits.edges[s][k].1.get(j as u32) || (!en && !f.strong) {
                        answered.insert(j);
                    }
                }
                letters.entry(label).or_default().insert(Segment {
                    src: s,
                    dst: e.to,
                    requested,
                    answered,
                });
            }
        }
        Ok(TraceLanguage {
            graph: self,
            start: self.roots.clone(),
            letters,
        })
    }
}

fn compose(
    a: &Relation,
    b: &Relation,
    cap: usize,
    poll: &impl Fn() -> Result<(), Reason>,
) -> Result<Relation, Reason> {
    let mut out = Relation::new();
    for x in a {
        poll()?;
        for y in b.iter().filter(|y| x.dst == y.src) {
            out.insert(Segment {
                src: x.src,
                dst: y.dst,
                requested: x.requested.union(&y.requested).copied().collect(),
                answered: x.answered.union(&y.answered).copied().collect(),
            });
            if out.len() > cap {
                return Err(Reason::Product);
            }
        }
    }
    Ok(out)
}
fn linked_accepts(roots: &[usize], stem: &Relation, period: &Relation) -> bool {
    period.iter().any(|e| {
        e.src == e.dst
            && e.requested.is_subset(&e.answered)
            && stem
                .iter()
                .any(|p| roots.contains(&p.src) && p.dst == e.src)
    })
}
fn word<L: Clone>(links: &[Link], letters: &[L], mut i: usize) -> Vec<L> {
    let mut result = vec![];
    while let Some((j, k)) = links[i] {
        result.push(letters[k].clone());
        i = j;
    }
    result.reverse();
    result
}
impl<M: Model, L: Clone + Ord> TraceLanguage<'_, M, L> {
    /// Decide inclusion for arbitrary finite nondeterministic labeled graphs.
    /// Both caps are mandatory. Intended for small models. No fairness-satisfying
    /// concrete run is diagnosed separately, even though empty inclusion holds.
    pub fn included_in<B: Model>(
        &self,
        spec: &TraceLanguage<'_, B, L>,
        max_profiles: usize,
        max_segments: usize,
    ) -> Inclusion<L> {
        self.compare(spec, max_profiles, max_segments)
            .unwrap_or_else(Inclusion::Inconclusive)
    }
    fn compare<B: Model>(
        &self,
        spec: &TraceLanguage<'_, B, L>,
        max_profiles: usize,
        cap: usize,
    ) -> Result<Inclusion<L>, Reason> {
        let poll = || {
            self.graph.limits.poll()?;
            spec.graph.limits.poll()
        };
        poll()?;
        let append = |x: &Profile, y: &Profile| -> Result<Profile, Reason> {
            Ok(Profile(
                compose(&x.0, &y.0, cap, &poll)?,
                compose(&x.1, &y.1, cap, &poll)?,
            ))
        };
        let alphabet = self.letters.keys().cloned().collect::<Vec<_>>();
        let one = alphabet
            .iter()
            .map(|s| {
                Profile(
                    self.letters[s].clone(),
                    spec.letters.get(s).cloned().unwrap_or_default(),
                )
            })
            .collect::<Vec<_>>();
        // Empty word only seeds the work list. Nonempty representatives,
        // even identities, are always interned separately from that seed.
        let mut seen = HashMap::new();
        let mut profiles = vec![Profile(Relation::new(), Relation::new())];
        let mut links = vec![None];
        let mut i = 0;
        while i < profiles.len() {
            for (k, letter) in one.iter().enumerate() {
                poll()?;
                let next = if i == 0 {
                    letter.clone()
                } else {
                    append(&profiles[i], letter)?
                };
                if next.0.is_empty() {
                    continue;
                }
                if next.0.len() > cap || next.1.len() > cap {
                    return Err(Reason::Product);
                }
                if !seen.contains_key(&next) {
                    if seen.len() >= max_profiles {
                        return Err(Reason::Product);
                    }
                    seen.insert(next.clone(), profiles.len());
                    profiles.push(next);
                    links.push(Some((i, k)));
                }
            }
            i += 1;
        }
        let mut feasible = false;
        for (j, r) in profiles.iter().enumerate().skip(1) {
            if append(r, r)? != *r {
                continue;
            }
            for (i, p) in profiles.iter().enumerate().skip(1) {
                poll()?;
                if !linked_accepts(&self.start, &p.0, &r.0) || append(p, r)? != *p {
                    continue;
                }
                feasible = true;
                if !linked_accepts(&spec.start, &p.1, &r.1) {
                    return Ok(Inclusion::Violated {
                        prefix: word(&links, &alphabet, i),
                        period: word(&links, &alphabet, j),
                    });
                }
            }
        }
        poll()?;
        if !feasible {
            return Err(Reason::NoFairBehavior);
        }
        Ok(Inclusion::Included {
            profiles: seen.len(),
        })
    }
}
