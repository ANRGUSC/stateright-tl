//! Two-bit storage for models whose states are already exact dense indices.
use super::*;

struct Colors(Vec<u8>);
impl Colors {
    fn read(&self, s: usize) -> u8 {
        (self.0[s / 4] >> ((s % 4) * 2)) & 3
    }
    fn set(&mut self, s: usize, c: u8) {
        let shift = (s % 4) * 2;
        self.0[s / 4] = (self.0[s / 4] & !(3 << shift)) | (c << shift);
    }
}

/// Check F p without hashing or retaining the full graph. State values must
/// be in 0..capacity. All reachable transitions are checked before the
/// avoiding pass. Trace source IDs are raw model states. Depth denotes DFS
/// stack depth. The logical byte budget charges the color array only.
pub fn dense_eventually<M: Model<State = usize>>(
    model: &M,
    capacity: usize,
    mode: Mode,
    limits: &Limits,
    p: impl Fn(usize) -> bool,
) -> Result<(Stats, Verdict), Reason> {
    limits.poll()?;
    let roots = model.init_states();
    if roots.is_empty() {
        return Err(Reason::Invalid("empty initial set".into()));
    }
    let size = capacity.div_ceil(4);
    if limits.bytes.is_some_and(|b| size > b) {
        return Err(Reason::Memory);
    }
    let mut colors = Colors(Vec::new());
    colors
        .0
        .try_reserve_exact(size)
        .map_err(|_| Reason::Memory)?;
    colors.0.resize(size, 0);
    let mut stats = Stats {
        logical_bytes: size,
        ..Default::default()
    };
    let mut actions = vec![];
    let mut rows: Vec<Vec<usize>> = vec![];
    let mut stack: Vec<Hop> = vec![];
    let valid = |v| {
        if v >= capacity {
            return Err(Reason::States);
        }
        if !model.within_boundary(&v) {
            return Err(Reason::Boundary);
        }
        Ok(())
    };
    for avoiding in [false, true] {
        colors.0.fill(0);
        for &start in &roots {
            valid(start)?;
            stack.push((start, 0));
            while let Some(&(v, k)) = stack.last() {
                limits.poll()?;
                let depth = stack.len() - 1;
                if k == 0 {
                    if colors.read(v) == 2 || (avoiding && p(v)) {
                        stack.pop();
                        continue;
                    }
                    if limits.depth.is_some_and(|n| depth > n) {
                        return Err(Reason::Depth);
                    }
                    colors.set(v, 1);
                    if rows.len() <= depth {
                        rows.push(vec![]);
                    }
                    let row = &mut rows[depth];
                    row.clear();
                    model.actions(&v, &mut actions);
                    for a in actions.drain(..) {
                        limits.poll()?;
                        if let Some(t) = model.next_state(&v, a) {
                            valid(t)?;
                            row.push(t);
                        }
                    }
                    if row.is_empty() || mode == Mode::Tlc {
                        row.push(v);
                    }
                    if !avoiding {
                        stats.states += 1;
                        stats.edges = stats.edges.checked_add(row.len()).ok_or(Reason::Edges)?;
                        stats.depth = stats.depth.max(depth);
                        if limits.states.is_some_and(|n| stats.states > n) {
                            return Err(Reason::States);
                        }
                        if limits.edges.is_some_and(|n| stats.edges > n) {
                            return Err(Reason::Edges);
                        }
                    }
                }
                if let Some(&t) = rows[depth].get(k) {
                    stack[depth].1 += 1;
                    match colors.read(t) {
                        0 => stack.push((t, 0)),
                        1 if avoiding => {
                            let index = stack
                                .iter()
                                .position(|x| x.0 == t)
                                .ok_or_else(|| Reason::Internal("active vertex missing".into()))?;
                            let mut prefix: Vec<Hop> =
                                stack.iter().map(|&(s, j)| (s, j - 1)).collect();
                            let cycle = prefix.split_off(index);
                            return Ok((
                                stats,
                                Verdict::Violated(Trace {
                                    start,
                                    prefix,
                                    cycle,
                                }),
                            ));
                        }
                        _ => (),
                    }
                } else {
                    stack.pop();
                    colors.set(v, 2);
                }
            }
        }
    }
    limits.poll()?;
    Ok((stats, Verdict::Verified))
}
