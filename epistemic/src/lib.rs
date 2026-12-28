//! Offline S5 evaluation on a complete finite set of reachable states.
//!
//! Each agent supplies one observation ID per state. Equal IDs within one
//! agent's row must mean exactly equal local observations. Use interned
//! values, not unchecked hashes. The proposition vector uses the same state
//! order. Nest operators by passing the resulting truth vector to another.
//! All functions panic on mismatched lengths.

use std::collections::{HashMap, HashSet};

/// Individual knowledge. A single false state rules out its whole class.
pub fn know(view: &[usize], p: &[bool]) -> Vec<bool> {
    assert_eq!(view.len(), p.len());
    let bad: HashSet<usize> = view
        .iter()
        .zip(p)
        .filter_map(|(&id, &holds)| (!holds).then_some(id))
        .collect();
    view.iter().map(|id| !bad.contains(id)).collect()
}

/// Everyone knows p. The empty conjunction is true everywhere.
pub fn everyone(views: &[Vec<usize>], p: &[bool]) -> Vec<bool> {
    let mut result = vec![true; p.len()];
    for view in views {
        for (value, known) in result.iter_mut().zip(know(view, p)) {
            *value &= known;
        }
    }
    result
}

/// Return the first state refuting knowledge at s, possibly s itself.
/// Panics if s is out of bounds.
pub fn witness(view: &[usize], p: &[bool], s: usize) -> Option<usize> {
    assert_eq!(view.len(), p.len());
    let id = view[s];
    view.iter()
        .zip(p)
        .position(|(&other, &holds)| other == id && !holds)
}

fn root(parent: &mut [usize], mut s: usize) -> usize {
    while parent[s] != s {
        parent[s] = parent[parent[s]];
        s = parent[s];
    }
    s
}

/// Exact common knowledge over the reflexive transitive closure of the
/// union of observation relations. For an empty group this returns p.
/// Each equivalence class needs only a star of unions around its first
/// member. For k agents and n states this takes O(n) auxiliary space and
/// expected O(n + kn alpha(n)) time for nonempty state sets.
pub fn common(views: &[Vec<usize>], p: &[bool]) -> Vec<bool> {
    let mut parent: Vec<_> = (0..p.len()).collect();
    let mut size = vec![1usize; p.len()];
    let mut holds = p.to_vec();
    for view in views {
        assert_eq!(view.len(), p.len());
        let mut first = HashMap::new();
        for (s, &id) in view.iter().enumerate() {
            let other = *first.entry(id).or_insert(s);
            if other == s {
                continue;
            }
            let mut a = root(&mut parent, s);
            let mut b = root(&mut parent, other);
            if a == b {
                continue;
            }
            if size[a] < size[b] {
                std::mem::swap(&mut a, &mut b);
            }
            parent[b] = a;
            size[a] += size[b];
            holds[a] &= holds[b];
        }
    }
    (0..p.len()).map(|s| holds[root(&mut parent, s)]).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bits(mask: usize) -> Vec<usize> {
        (0..4).map(|s| (mask >> s) & 1).collect()
    }

    #[test]
    fn exhaustive_four_states_two_binary_views() {
        for a in 0..16 {
            for b in 0..16 {
                let views = [bits(a), bits(b)];
                for mask in 0..16 {
                    let p: Vec<_> = bits(mask).iter().map(|&x| x == 1).collect();
                    let e = everyone(&views, &p);
                    let c = common(&views, &p);
                    let k = know(&views[0], &p);
                    for s in 0..4 {
                        let bad = (0..4).find(|&t| views[0][s] == views[0][t] && !p[t]);
                        assert_eq!(witness(&views[0], &p, s), bad);
                        assert_eq!(k[s], bad.is_none());
                        // Explicit one-hop neighbors, then graph reachability.
                        let adjacent =
                            |u: usize, v: usize| views.iter().any(|row| row[u] == row[v]);
                        assert_eq!(e[s], (0..4).all(|t| !adjacent(s, t) || p[t]));
                        let mut seen = [false; 4];
                        let mut stack = vec![s];
                        seen[s] = true;
                        while let Some(u) = stack.pop() {
                            for (v, visited) in seen.iter_mut().enumerate() {
                                if !*visited && adjacent(u, v) {
                                    *visited = true;
                                    stack.push(v);
                                }
                            }
                        }
                        assert_eq!(c[s], (0..4).all(|t| !seen[t] || p[t]));
                    }
                }
            }
        }
    }

    #[test]
    fn sparse_ids_and_empty_group() {
        let p = [true, true, false];
        let views = [vec![usize::MAX, usize::MAX, 1], vec![1, 0, 0]];
        assert_eq!(everyone(&views, &p), [true, false, false]);
        assert_eq!(common(&views, &p), [false; 3]);
        assert_eq!(everyone(&[], &p), [true; 3]);
        assert_eq!(common(&[], &p), p);
        assert!(common(&[vec![]], &[]).is_empty());
    }

    #[test]
    #[should_panic]
    fn rejects_truncated_observations() {
        common(&[vec![0]], &[true, false]);
    }
}
