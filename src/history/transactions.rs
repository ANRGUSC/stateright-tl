use super::{Report, Transaction};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ops::Bound::{Excluded, Unbounded};

// A duplicate JSON key would otherwise drop an access silently.
pub(super) fn items<'de, D: serde::Deserializer<'de>>(
    d: D,
) -> Result<BTreeMap<String, u64>, D::Error> {
    struct Items;
    impl<'de> serde::de::Visitor<'de> for Items {
        type Value = BTreeMap<String, u64>;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a single version per item")
        }
        fn visit_map<A: serde::de::MapAccess<'de>>(
            self,
            mut map: A,
        ) -> Result<Self::Value, A::Error> {
            let mut items = BTreeMap::new();
            while let Some((item, version)) = map.next_entry()? {
                if items.insert(item, version).is_some() {
                    return Err(serde::de::Error::custom("duplicate transaction item"));
                }
            }
            Ok(items)
        }
    }
    d.deserialize_map(Items)
}

// Only committed writes appear in version order. Aborted writes are kept
// separately for G1a. Versions can have gaps and do not encode wall time.
type Versions<'a> = BTreeMap<&'a str, BTreeMap<u64, usize>>;
type Graph = Vec<BTreeSet<usize>>;

pub(super) fn check(tx: &[Transaction]) -> Result<Report, String> {
    let mut writers = Versions::new();
    let mut committed = Versions::new();
    for (i, t) in tx.iter().enumerate() {
        if t.reads.is_empty() && t.writes.is_empty() {
            return Err(format!("empty transaction at {i}"));
        }
        for (key, &version) in &t.writes {
            if version == 0 || writers.entry(key).or_default().insert(version, i).is_some() {
                return Err(format!("initial or duplicate version at {i} for {key}"));
            }
            if !t.aborted {
                committed.entry(key).or_default().insert(version, i);
            }
        }
    }

    let mut report = Report::clean();
    let mut flow = vec![BTreeSet::new(); tx.len()];
    let mut anti = BTreeSet::new();
    for versions in committed.values() {
        for (&a, &b) in versions.values().zip(versions.values().skip(1)) {
            flow[a].insert(b); // ww
        }
    }
    for (i, t) in tx.iter().enumerate() {
        for (key, &version) in &t.reads {
            if version != 0 {
                let w = *writers
                    .get(key.as_str())
                    .and_then(|m| m.get(&version))
                    .ok_or_else(|| format!("unknown writer at {i} for {key} version {version}"))?;
                if w == i {
                    return Err(format!("read of own future write at {i} for {key}"));
                }
                if !t.aborted {
                    if tx[w].aborted {
                        report.record("G1a", [w, i]);
                        continue;
                    }
                    flow[w].insert(i); // wr
                }
            }
            if t.aborted {
                continue;
            }
            let Some(versions) = committed.get(key.as_str()) else {
                continue;
            };
            if let Some((&next, &w)) = versions.range((Excluded(version), Unbounded)).next() {
                if w != i {
                    anti.insert((i, w)); // rw
                    if t.writes.get(key).is_some_and(|&v| v > next) {
                        report.record("P4", [i, w]);
                    }
                }
            }
        }
    }

    // Close a selected first edge with a path in the allowed subgraph.
    // Keep rw distinct, even when it has the same endpoints as a ww/wr edge.
    let mut all = flow.clone();
    for &(a, b) in &anti {
        all[a].insert(b);
    }
    let dependencies = flow
        .iter()
        .enumerate()
        .flat_map(|(i, row)| row.iter().map(move |&j| (i, j)));
    find_cycle(&mut report, "G1c", dependencies, &flow);
    find_cycle(&mut report, "G-single", anti.iter().copied(), &flow);
    find_cycle(&mut report, "G2-item", anti.into_iter(), &all);
    long_fork(tx, &committed, &mut report);
    Ok(report)
}

fn find_cycle(
    report: &mut Report,
    kind: &'static str,
    edges: impl Iterator<Item = (usize, usize)>,
    graph: &Graph,
) {
    for (a, b) in edges {
        let mut parent = vec![None; graph.len()];
        parent[b] = Some(b);
        let mut queue = VecDeque::from([b]);
        while let Some(node) = queue.pop_front() {
            if node == a {
                let mut path = vec![a];
                let mut v = a;
                while v != b {
                    v = parent[v].unwrap();
                    path.push(v);
                }
                path.reverse(); // b -> ... -> a, then a -> b
                path.rotate_right(1);
                report.record(kind, path);
                return;
            }
            for &dst in &graph[node] {
                if parent[dst].is_none() {
                    parent[dst] = Some(node);
                    queue.push_back(dst);
                }
            }
        }
    }
}

// Incomparable observations by two readers of different writers' disjoint
// updates. Comparing versions also permits intervening committed overwrites.
fn long_fork(tx: &[Transaction], committed: &Versions<'_>, report: &mut Report) {
    for (i, a) in tx.iter().enumerate().filter(|(_, t)| !t.aborted) {
        for (j, b) in tx[..i].iter().enumerate().filter(|(_, t)| !t.aborted) {
            let mut newer = BTreeSet::new();
            let mut older = BTreeSet::new();
            for (key, &av) in &a.reads {
                let Some(&bv) = b.reads.get(key) else {
                    continue;
                };
                if av == bv {
                    continue;
                }
                let Some(versions) = committed.get(key.as_str()) else {
                    continue;
                };
                if (av != 0 && !versions.contains_key(&av))
                    || (bv != 0 && !versions.contains_key(&bv))
                {
                    continue;
                }
                let w = versions[&av.max(bv)];
                if w != i && w != j {
                    if av > bv {
                        newer.insert(w);
                    } else {
                        older.insert(w);
                    }
                }
            }
            for x in newer {
                for &y in &older {
                    if !tx[x].writes.keys().any(|k| tx[y].writes.contains_key(k)) {
                        report.record("Long Fork", [x, i, y, j]);
                        return;
                    }
                }
            }
        }
    }
}
