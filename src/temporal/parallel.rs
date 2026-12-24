//! Sequential Tarjan or parallel forward/backward decomposition with independent Kosaraju passes.
//! No pruning or symmetry assumptions. Does not replace Streett acceptance.
use super::*;
use std::thread;

pub(super) trait Target {
    fn target(&self) -> usize;
}
impl<A> Target for Edge<A> {
    fn target(&self) -> usize {
        self.to
    }
}
impl Target for (u32, tlx_live::Bits) {
    fn target(&self) -> usize {
        self.0 as usize
    }
}

struct Csr {
    offsets: Vec<usize>,
    targets: Vec<usize>,
}
impl Csr {
    fn reverse<A: Target>(out: &[Vec<A>], limits: &Limits) -> Result<Self, Reason> {
        let mut offsets = vec![0; out.len() + 1];
        for row in out {
            limits.poll()?;
            for edge in row {
                offsets[edge.target() + 1] += 1;
            }
        }
        for i in 1..offsets.len() {
            offsets[i] += offsets[i - 1];
        }
        let mut targets = vec![0; offsets[out.len()]];
        for (i, row) in out.iter().enumerate() {
            limits.poll()?;
            for e in row {
                offsets[e.target() + 1] -= 1;
                targets[offsets[e.target() + 1]] = i;
            }
        }
        offsets.rotate_left(1);
        offsets[out.len()] = targets.len();
        Ok(Self { offsets, targets })
    }
    fn row(&self, i: usize) -> &[usize] {
        &self.targets[self.offsets[i]..self.offsets[i + 1]]
    }
}
fn flood(
    l: &Limits,
    n: usize,
    pivot: usize,
    neighbors: impl Fn(usize, &mut Vec<usize>),
) -> Result<Vec<bool>, Reason> {
    let mut seen = vec![false; n];
    let mut stack = vec![pivot];
    while let Some(v) = stack.pop() {
        l.poll()?;
        if !seen[v] {
            seen[v] = true;
            neighbors(v, &mut stack);
        }
    }
    Ok(seen)
}

impl<M: Model> Graph<'_, M>
where
    M::Action: Sync,
{
    /// Return the least member ID of each state's strongly connected component.
    /// With more than one worker split once about a pivot, then use at most three
    /// independent workers. A single large SCC is finished by the two floods.
    pub fn components(&self, workers: usize) -> Result<Vec<usize>, Reason> {
        partition(
            &self.out,
            &self.limits,
            workers,
            &vec![true; self.states.len()],
        )
    }

    /// Universal F via parallel SCC search restricted to paths that avoid p.
    /// More scratch space than the serial DFS. No fairness is assumed.
    pub fn parallel_eventually(&self, workers: usize, p: impl Fn(&M::State) -> bool) -> Verdict {
        let run = || -> Result<Verdict, Reason> {
            let n = self.states.len();
            let mut parent = vec![None; n];
            let mut reachable = vec![false; n];
            let mut queue = vec![];
            for &s in &self.roots {
                if !p(&self.states[s]) {
                    reachable[s] = true;
                    queue.push(s);
                }
            }
            let mut i = 0;
            while i < queue.len() {
                self.limits.poll()?;
                let s = queue[i];
                for (slot, e) in self.out[s].iter().enumerate() {
                    if !reachable[e.to] && !p(&self.states[e.to]) {
                        parent[e.to] = Some((s, slot));
                        reachable[e.to] = true;
                        queue.push(e.to);
                    }
                }
                i += 1;
            }
            let label = partition(&self.out, &self.limits, workers, &reachable)?;
            let internal = |s: usize| {
                self.out[s]
                    .iter()
                    .position(|e| reachable[e.to] && label[e.to] == label[s])
            };
            for s in queue {
                self.limits.poll()?;
                if internal(s).is_none() {
                    continue;
                }
                let mut prefix = vec![];
                let mut start = s;
                while let Some(h) = parent[start] {
                    prefix.push(h);
                    start = h.0;
                }
                prefix.reverse();
                // Every member of a cyclic SCC has an internal successor.
                let mut v = s;
                let mut positions = HashMap::new();
                loop {
                    self.limits.poll()?;
                    if let Some(index) = positions.insert(v, prefix.len()) {
                        let cycle = prefix.split_off(index);
                        return Ok(Verdict::Violated(Trace {
                            start,
                            prefix,
                            cycle,
                        }));
                    }
                    let slot = internal(v).ok_or_else(|| Reason::Internal("broken SCC".into()))?;
                    prefix.push((v, slot));
                    v = self.out[v][slot].to;
                }
            }
            self.limits.poll()?;
            Ok(Verdict::Verified)
        };
        run().unwrap_or_else(Verdict::Inconclusive)
    }
    /// Run independent queries against one immutable graph in input order.
    /// Construct non-Send formulas in each query. Each worker has its own product budget.
    pub fn batch<Q>(&self, workers: usize, queries: &[Q]) -> Result<Vec<Verdict>, Reason>
    where
        Q: Fn(&Self) -> Verdict + Sync,
        M: Sync,
        M::State: Sync,
    {
        if workers == 0 {
            return Err(Reason::Invalid("zero workers".into()));
        }
        let size = queries.len().div_ceil(workers).max(1);
        thread::scope(|scope| {
            let jobs = queries
                .chunks(size)
                .map(|chunk| {
                    scope.spawn(move || chunk.iter().map(|query| query(self)).collect::<Vec<_>>())
                })
                .collect::<Vec<_>>();
            let mut answers = vec![];
            for job in jobs {
                answers.extend(
                    job.join()
                        .map_err(|_| Reason::Internal("query panicked".into()))?,
                );
            }
            self.limits.poll()?;
            Ok(answers)
        })
    }
}
pub(super) fn partition<T: Target + Sync>(
    out: &[Vec<T>],
    l: &Limits,
    workers: usize,
    active: &[bool],
) -> Result<Vec<usize>, Reason> {
    if workers == 0 {
        return Err(Reason::Invalid("zero workers".into()));
    }
    l.poll()?;
    let Some(seed) = active.iter().position(|&x| x) else {
        return Ok(vec![0; out.len()]);
    };
    if workers == 1 {
        return tarjan(out, l, active);
    }
    kosaraju(out, l, workers, active, seed)
}

// Inspired by verse-lab/Lasso's TarjanSCC and StreettPrune. Close only
// maximal SCCs of the induced graph. CTL* can change active between rounds.
// This Rust implementation does not inherit the Lean proof.
fn tarjan<T: Target>(out: &[Vec<T>], l: &Limits, active: &[bool]) -> Result<Vec<usize>, Reason> {
    let n = out.len();
    let mut index = vec![n; n];
    let mut low = vec![0; n];
    // A discovered vertex with label n is still on the component stack.
    let mut label = vec![n; n];
    let mut pending = Vec::new();
    let mut frames = Vec::new();
    let mut next = 0;
    for root in 0..n {
        l.poll()?;
        if !active[root] {
            label[root] = 0;
            continue;
        }
        if index[root] != n {
            continue;
        }
        frames.push((root, 0));
        while let Some((v, k)) = frames.pop() {
            l.poll()?;
            if k == 0 {
                index[v] = next;
                low[v] = next;
                next += 1;
                pending.push(v);
            }
            if let Some(edge) = out[v].get(k) {
                frames.push((v, k + 1));
                let w = edge.target();
                if active[w] {
                    if index[w] == n {
                        frames.push((w, 0));
                    } else if label[w] == n {
                        low[v] = low[v].min(index[w]);
                    }
                }
                continue;
            }
            if low[v] == index[v] {
                // DFS order can differ from ID order. Preserve canonical labels.
                let mut start = pending.len();
                let mut least = v;
                loop {
                    l.poll()?;
                    start -= 1;
                    let w = pending[start];
                    least = least.min(w);
                    if w == v {
                        break;
                    }
                }
                for w in pending.drain(start..) {
                    label[w] = least;
                }
            }
            if let Some(&(parent, _)) = frames.last() {
                low[parent] = low[parent].min(low[v]);
            }
        }
    }
    l.poll()?;
    Ok(label)
}

fn kosaraju<T: Target + Sync>(
    out: &[Vec<T>],
    l: &Limits,
    workers: usize,
    active: &[bool],
    seed: usize,
) -> Result<Vec<usize>, Reason> {
    let rev = Csr::reverse(out, l)?;
    let n = out.len();
    let mut part = vec![0u8; n];
    if workers > 1 {
        let (a, b) = thread::scope(|scope| -> Result<_, Reason> {
            let forward = scope.spawn(|| {
                flood(l, n, seed, |v, q| {
                    q.extend(out[v].iter().map(|e| e.target()).filter(|&t| active[t]))
                })
            });
            let backward = flood(l, n, seed, |v, q| {
                q.extend(rev.row(v).iter().copied().filter(|&t| active[t]))
            })?;
            Ok((
                forward
                    .join()
                    .map_err(|_| Reason::Internal("flood panicked".into()))??,
                backward,
            ))
        })?;
        for i in 0..n {
            part[i] = u8::from(a[i]) + 2 * u8::from(b[i]);
        }
    }
    // Membership in each reachability set is constant throughout an SCC.
    // The intersection is precisely the component containing the pivot.
    let pivot = part.iter().position(|x| *x == 3).unwrap_or(0);
    let mut result = vec![pivot; n];
    let count = if workers == 1 { 1 } else { workers.min(3) };
    let solve = |worker: usize| -> Result<Vec<(usize, usize)>, Reason> {
        let inside = |i: usize| active[i] && part[i] != 3 && (part[i] as usize) % count == worker;
        let mut seen = vec![false; n];
        let mut order = vec![];
        let mut stack = vec![];
        for s in 0..n {
            l.poll()?;
            if !inside(s) || seen[s] {
                continue;
            }
            seen[s] = true;
            stack.push((s, 0));
            while let Some((v, k)) = stack.pop() {
                l.poll()?;
                if k == out[v].len() {
                    order.push(v);
                    continue;
                }
                stack.push((v, k + 1));
                let t = out[v][k].target();
                if inside(t) && !seen[t] {
                    seen[t] = true;
                    stack.push((t, 0));
                }
            }
        }
        let mut labels = vec![];
        let mut todo = vec![];
        for s in order.into_iter().rev() {
            if !seen[s] {
                continue;
            }
            let start = labels.len();
            let mut least = s;
            todo.push(s);
            seen[s] = false;
            while let Some(v) = todo.pop() {
                l.poll()?;
                least = least.min(v);
                labels.push((v, 0));
                for &t in rev.row(v) {
                    if seen[t] {
                        seen[t] = false;
                        todo.push(t);
                    }
                }
            }
            for pair in &mut labels[start..] {
                pair.1 = least;
            }
        }
        Ok(labels)
    };
    thread::scope(|scope| -> Result<(), Reason> {
        let jobs = (1..count)
            .map(|w| scope.spawn(move || solve(w)))
            .collect::<Vec<_>>();
        for (i, label) in solve(0)? {
            result[i] = label;
        }
        for job in jobs {
            for (i, label) in job
                .join()
                .map_err(|_| Reason::Internal("SCC worker panicked".into()))??
            {
                result[i] = label;
            }
        }
        l.poll()
    })?;
    Ok(result)
}

#[cfg(test)]
mod scc_tests {
    use super::*;

    struct ArcTo(usize);
    impl Target for ArcTo {
        fn target(&self) -> usize {
            self.0
        }
    }

    #[test]
    fn every_three_vertex_induced_graph() {
        let l = Limits::default();
        for bits in 0..512 {
            let out: Vec<Vec<_>> = (0..3)
                .map(|i| {
                    (0..3)
                        .filter(|j| bits & (1 << (3 * i + j)) != 0)
                        .map(ArcTo)
                        .collect()
                })
                .collect();
            for mask in 0..8 {
                let active: Vec<_> = (0..3).map(|i| mask & (1 << i) != 0).collect();
                let old = kosaraju(&out, &l, 1, &active, 0).unwrap();
                assert_eq!(
                    partition(&out, &l, 1, &active).unwrap(),
                    old,
                    "graph {bits}, mask {mask}"
                );
            }
        }
    }

    #[test]
    fn deep_cycle_and_pruned_chain() {
        let n = 100_000;
        let out: Vec<_> = (0..n).map(|i| vec![ArcTo((i + 1) % n)]).collect();
        let mut active = vec![true; n];
        let l = Limits::default();
        assert_eq!(partition(&out, &l, 1, &active).unwrap(), vec![0; n]);
        active[0] = false;
        assert_eq!(
            partition(&out, &l, 1, &active).unwrap(),
            (0..n).collect::<Vec<_>>()
        );
    }
}
