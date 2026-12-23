//! Versioned, independently consumable finite evidence. See docs/temporal/evidence.md.
use super::{ltl::Expr, *};
use serde_json::{Value, json};
use std::collections::VecDeque;

impl<M: Model> Graph<'_, M> {
    /// Produce a strict descending rank on the reachable avoiding subgraph for F p.
    /// None at an individual state means it is outside the proof domain.
    pub fn ranking(&self, p: impl Fn(&M::State) -> bool) -> Result<Vec<Option<usize>>, Verdict> {
        let mut rank = vec![None; self.states.len()];
        let mut degree = vec![0; self.states.len()];
        let mut reverse = vec![Vec::new(); self.states.len()];
        let mut work: Vec<_> = self.roots.clone();
        let mut queue = VecDeque::new();
        let mut count = 0;
        while let Some(v) = work.pop() {
            self.limits.poll().map_err(Verdict::Inconclusive)?;
            if rank[v].is_some() || p(&self.states[v]) {
                continue;
            }
            rank[v] = Some(0usize);
            count += 1;
            for e in &self.out[v] {
                if !p(&self.states[e.to]) {
                    degree[v] += 1;
                    reverse[e.to].push(v);
                    work.push(e.to)
                }
            }
            if degree[v] == 0 {
                queue.push_back(v)
            }
        }
        while let Some(v) = queue.pop_front() {
            self.limits.poll().map_err(Verdict::Inconclusive)?;
            count -= 1;
            for &u in &reverse[v] {
                rank[u] = Some(rank[u].unwrap().max(rank[v].unwrap() + 1));
                degree[u] -= 1;
                if degree[u] == 0 {
                    queue.push_back(u)
                }
            }
        }
        if count > 0 {
            return Err(self.eventually(p));
        }
        Ok(rank)
    }
}

impl<M: Model> Graph<'_, M>
where
    M::State: Serialize,
    M::Action: Serialize,
{
    /// Export states, transitions, legacy state predicates, formula DAG, edge valuations and fairness.
    pub fn evidence(
        &self,
        p: &Formula<M::State, M::Action>,
        fs: &[Fairness<M::State, M::Action>],
    ) -> Result<Value, Reason> {
        let (bits, _) = self.valuations(fs)?;
        let pairs: Vec<_> = fs
            .iter()
            .enumerate()
            .map(|(j, f)| {
                let enabled: Vec<_> = bits.state_bits.iter().map(|b| b.get(j as u32)).collect();
                let taken: Vec<Vec<bool>> = bits
                    .edges
                    .iter()
                    .map(|row| row.iter().map(|(_, b)| b.get(j as u32)).collect())
                    .collect();
                json!({"name":f.name,"strong":f.strong,"enabled":enabled,"taken":taken})
            })
            .collect();
        let predicates: Vec<_> = self
            .model
            .properties()
            .iter()
            .map(|p| {
                let truth: Vec<_> = self
                    .states
                    .iter()
                    .map(|s| (p.condition)(self.model, s))
                    .collect();
                json!({"name":p.name,"values":truth})
            })
            .collect();
        let mut nodes = vec![];
        let root = self.encode(p, &mut nodes, &mut HashMap::new(), 0)?;
        let encode_error = |e: serde_json::Error| Reason::Invalid(e.to_string());
        let states = serde_json::to_value(&self.states).map_err(encode_error)?;
        let edges = serde_json::to_value(&self.out).map_err(encode_error)?;
        self.limits.poll()?;
        Ok(
            json!({"schema":"stateright.graph/1","mode":self.mode,"initial":self.roots,"states":states,"edges":edges,"predicates":predicates,"fairness":pairs,"root":root,"formula":nodes}),
        )
    }
    fn encode(
        &self,
        f: &Formula<M::State, M::Action>,
        nodes: &mut Vec<Value>,
        ids: &mut HashMap<usize, usize>,
        depth: usize,
    ) -> Result<usize, Reason> {
        self.limits.poll()?;
        if depth > 256 {
            return Err(Reason::Unsupported("formula depth exceeds 256".into()));
        }
        let key = Arc::as_ptr(&f.0) as usize;
        if let Some(&id) = ids.get(&key) {
            return Ok(id);
        }
        let mut sub = |x| self.encode(x, nodes, ids, depth + 1);
        use Expr::*;
        let node = match f.0.as_ref() {
            Const(v) => json!(["const", v]),
            Atom(name, test, _) => {
                let truth: Vec<Vec<bool>> = self
                    .out
                    .iter()
                    .enumerate()
                    .map(|(i, row)| {
                        row.iter()
                            .map(|e| test(&self.states[i], e.action.as_ref(), &self.states[e.to]))
                            .collect()
                    })
                    .collect();
                json!(["atom", name, truth])
            }
            Not(x) => json!(["not", sub(x)?]),
            Next(x) => json!(["X", sub(x)?]),
            And(a, b) => json!(["and", sub(a)?, sub(b)?]),
            Or(a, b) => json!(["or", sub(a)?, sub(b)?]),
            Until(a, b) => json!(["U", sub(a)?, sub(b)?]),
            Release(a, b) => json!(["R", sub(a)?, sub(b)?]),
        };
        let id = nodes.len();
        nodes.push(node);
        ids.insert(key, id);
        Ok(id)
    }
}
