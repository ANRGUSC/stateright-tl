//! Opt-in storage experiments. The forward graph and the reverse CTL index
//! can be changed independently. A flat row retains order and multiplicity.
use std::ops::Index;

pub(super) struct Rows<T> {
    offsets: Vec<usize>,
    data: Vec<T>,
}

impl<T> Index<usize> for Rows<T> {
    type Output = [T];

    fn index(&self, i: usize) -> &[T] {
        &self.data[self.offsets[i]..self.offsets[i + 1]]
    }
}

#[cfg(feature = "csr-forward")]
impl<T> Default for Rows<T> {
    fn default() -> Self {
        Self { offsets: vec![0], data: Vec::new() }
    }
}

#[cfg(feature = "csr-forward")]
impl<T> Rows<T> {
    pub(super) fn len(&self) -> usize {
        self.offsets.len() - 1
    }

    // Discovery can run ahead of expansion. Only allocate a row once it
    // is committed, in BFS order, including in parallel exploration.
    pub(super) fn begin(&mut self, i: usize) {
        assert_eq!(i, self.len());
        self.offsets.push(self.data.len());
    }

    pub(super) fn append(&mut self, i: usize, edge: T) {
        debug_assert_eq!(i + 1, self.len());
        self.data.push(edge);
        self.offsets[i + 1] = self.data.len();
    }

    // A partial graph may stop in the middle of a row. All remaining
    // discovered but unexpanded states get empty rows, never stutters.
    pub(super) fn pad(&mut self, n: usize) {
        self.offsets.resize(n + 1, self.data.len());
    }

    pub(super) fn iter(&self) -> Iter<'_, T> {
        Iter { spans: self.offsets.windows(2), data: &self.data }
    }
}

#[cfg(feature = "csr-forward")]
pub(super) struct Iter<'a, T> {
    spans: std::slice::Windows<'a, usize>,
    data: &'a [T],
}

#[cfg(feature = "csr-forward")]
impl<'a, T> Iterator for Iter<'a, T> {
    type Item = &'a [T];

    fn next(&mut self) -> Option<Self::Item> {
        let span = self.spans.next()?;
        Some(&self.data[span[0]..span[1]])
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.spans.size_hint()
    }
}

#[cfg(feature = "csr-forward")]
impl<'a, T> IntoIterator for &'a Rows<T> {
    type Item = &'a [T];
    type IntoIter = Iter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

#[cfg(feature = "csr-forward")]
impl<T: serde::Serialize> serde::Serialize for Rows<T> {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.collect_seq(self.iter())
    }
}

#[cfg(feature = "csr-reverse")]
impl Rows<usize> {
    pub(super) fn reverse<M: super::Model>(
        g: &super::Graph<'_, M>,
    ) -> Result<Self, super::Reason> {
        let n = g.states.len();
        let mut offsets = vec![0usize; n + 1];
        for row in &g.out {
            g.limits.poll()?;
            for edge in row {
                offsets[edge.to + 1] += 1;
            }
        }
        for i in 1..=n {
            offsets[i] += offsets[i - 1];
        }
        g.limits.poll()?;
        let mut data = vec![0; offsets[n]];
        let mut cursor = offsets[..n].to_vec();
        // Stable forward fill preserves certificate discovery ranks.
        for (src, row) in g.out.iter().enumerate() {
            g.limits.poll()?;
            for edge in row {
                data[cursor[edge.to]] = src;
                cursor[edge.to] += 1;
            }
        }
        Ok(Self { offsets, data })
    }
}

#[cfg(any(all(test, feature = "csr-reverse"), all(feature = "temporal-disk", feature = "csr-forward")))]
impl<T> From<Vec<Vec<T>>> for Rows<T> {
    fn from(rows: Vec<Vec<T>>) -> Self {
        let mut offsets = vec![0];
        let mut data = Vec::new();
        for row in rows {
            data.extend(row);
            offsets.push(data.len());
        }
        Self { offsets, data }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Ctl, Graph, Limits, Mode, Model, Partial, Reason, Verdict};

    struct Fixture;

    impl Model for Fixture {
        type State = usize;
        type Action = usize;

        fn init_states(&self) -> Vec<usize> {
            vec![0, 1, 0]
        }

        fn actions(&self, s: &usize, out: &mut Vec<usize>) {
            match s {
                0 => out.extend([9, 2, 2]), // disabled slot then parallel edges
                1 => out.extend([2, 1]),
                _ => (),
            }
        }

        fn next_state(&self, _: &usize, action: usize) -> Option<usize> {
            (action != 9).then_some(action)
        }
    }

    #[test]
    fn preserves_slots_stutters_certificates_and_logical_limits() {
        for mode in [Mode::Terminal, Mode::Tlc] {
            let g = Graph::explore(&Fixture, mode, Limits::default()).unwrap();
            let parallel = Graph::parallel(&Fixture, mode, Limits::default(), 2).unwrap();
            assert_eq!(g.initial(), &[0, 1]);
            assert_eq!(g.states(), &[0, 1, 2]);
            assert_eq!(g.stats().edges, if mode == Mode::Terminal { 5 } else { 7 });
            assert_eq!(g.edges(0)[0].index, Some(1));
            assert_eq!(g.edges(0)[1].index, Some(2));
            assert_eq!(g.edges(2)[0].action, None);
            assert_eq!(g.components(2).unwrap(), [0, 1, 2]);
            assert_eq!(serde_json::to_value(&g.out).unwrap(),
                       serde_json::to_value(&parallel.out).unwrap());
            let Verdict::Witness(path) = g.reach(|s| *s == 2) else { panic!() };
            assert_eq!(path.prefix, [(0, 0)]);
            assert!(g.replay(&path));
            let q = Ctl::state("dead", |s: &usize| *s == 2).af();
            let labels = g.ctl_labels(&q).unwrap();
            assert_eq!(labels, [mode == Mode::Terminal, false, true]);
            let cert = g.ctl_certificate(&q).unwrap();
            assert_eq!(g.ctl_problem(&q).unwrap().validate(&cert).unwrap(), labels.as_slice());
            let bytes = g.stats().logical_bytes;
            let limit = |b| Limits { bytes: Some(b), ..Limits::default() };
            assert!(Graph::explore(&Fixture, mode, limit(bytes)).is_ok());
            assert!(matches!(Graph::explore(&Fixture, mode, limit(bytes - 1)), Err(Reason::Memory)));
        }
    }

    #[test]
    fn partial_rows_are_safe_after_interruption() {
        let limits = Limits { edges: Some(2), ..Limits::default() };
        let p = Partial::explore(&Fixture, Mode::Terminal, limits).unwrap();
        assert_eq!(p.missing(), Some(&Reason::Edges));
        assert_eq!(p.edges(0).len(), 2);
        for i in [1, 2] {
            assert!(p.open(i));
            assert!(p.edges(i).is_empty());
        }
    }
}
