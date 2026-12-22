//! Explicit exploration of the cluster in cluster.rs, native replay and oracles for the tests.
use ahash::{HashMap, HashSet};
use stateright::{Checker, Model, Property};
use std::collections::BTreeSet;
use std::io::{BufRead, Write};
use std::panic::{catch_unwind, AssertUnwindSafe};

// What the generated file needs: a flat text form of states, as in ../extraction/native.
type Tokens<'a> = std::str::SplitWhitespace<'a>;
trait Io: Sized {
    fn load(t: &mut Tokens) -> Self;
    fn dump(&self, out: &mut String);
}
macro_rules! int_io {
    ($($t:ty)*) => {$(impl Io for $t {
        fn load(t: &mut Tokens) -> Self { t.next().unwrap().parse().unwrap() }
        fn dump(&self, out: &mut String) { *out += &format!(" {self}") }
    })*};
}
int_io!(u8 u64 usize);
impl Io for bool {
    fn load(t: &mut Tokens) -> Self {
        t.next().unwrap() == "1"
    }
    fn dump(&self, out: &mut String) {
        *out += if *self { " 1" } else { " 0" }
    }
}
impl Io for () {
    fn load(_: &mut Tokens) -> Self {}
    fn dump(&self, _: &mut String) {}
}
fn attempt<S: Io, R: Io>(mut s: S, f: impl FnOnce(&mut S) -> R) -> String {
    match catch_unwind(AssertUnwindSafe(|| f(&mut s))) {
        Ok(r) => {
            let mut out = String::from("ok");
            s.dump(&mut out);
            r.dump(&mut out);
            out
        }
        Err(_) => "panic".into(),
    }
}
include!(env!("EXTRACTED"));
use model::{Leader, Peer};

/// Follower (or the number of followers for the leader's own append), kind, x, y.
type Event = (usize, u8, u64, u64);
const APPEND: u8 = 8;
/// The largest index for which `index + 1` cannot overflow.
const MAX: u64 = u64::MAX - 1;

fn inputs(last: u64) -> impl Iterator<Item = (u8, u64, u64)> {
    (0..APPEND).flat_map(move |k| {
        let most = [last, last, last, last, last, 0, 1, 0][k as usize];
        (0..=most).flat_map(move |x| {
            let top = if k == 1 { 2 } else { x * (k == 2) as u64 };
            (0..=top).map(move |y| (k, x, y))
        })
    })
}

/// One follower event. Err is a panic or a violated follower property.
fn move_peer(p: Peer, e: (u8, u64, u64), last: u64, committed: u64) -> Result<(Peer, u8), ()> {
    catch_unwind(|| {
        let mut q = p;
        let done = q.step(e.0, e.1, e.2, last, committed);
        let good = q.safe(last) && q.p.matched >= p.p.matched;
        (good || done == 0).then_some((q, done)).ok_or(())
    })
    .unwrap_or(Err(()))
}

fn commit(l: &mut Leader, peers: &[Peer]) {
    let m = |i: usize| peers.get(i).map_or(0, |p| p.p.matched);
    l.maybe_commit(m(0), m(1), m(2), m(3));
}

fn good(l: &Leader, peers: &[Peer]) -> bool {
    let m = |i: usize| peers.get(i).map_or(0, |p| p.p.matched);
    peers.iter().all(|p| p.safe(l.last))
        && l.quorum(m(0), m(1), m(2), m(3))
        && l.unblocked(peers.iter().filter(|p| p.in_snapshot()).count() as u8)
}

/// The plain model: no interning, no caching.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Cluster {
    leader: Leader,
    peers: Vec<Peer>,
}

impl Cluster {
    fn step(&self, (who, kind, x, y): Event) -> Result<Option<Cluster>, ()> {
        let mut s = self.clone();
        let commits = if kind == APPEND {
            if x > MAX || y != 0 || who != s.peers.len() || !s.leader.append(x) {
                return Ok(None);
            }
            true
        } else {
            let (l, e) = (s.leader, (kind, x, y));
            let (p, done) = move_peer(s.peers[who], e, l.last, l.committed)?;
            if done == 0 {
                return Ok(None);
            }
            s.peers[who] = p;
            done == 2
        };
        if commits {
            commit(&mut s.leader, &s.peers);
        }
        let ok = good(&s.leader, &s.peers) && s.leader.committed >= self.leader.committed;
        ok.then_some(Some(s)).ok_or(())
    }

    fn events(&self, bound: u64) -> Vec<Event> {
        let f = self.peers.len();
        let mut out: Vec<_> = (self.leader.last + 1..=bound)
            .map(|x| (f, APPEND, x, 0))
            .collect();
        out.extend(
            (0..f).flat_map(|i| inputs(self.leader.last).map(move |(k, x, y)| (i, k, x, y))),
        );
        out
    }

    fn init(haves: &[u64], last: u64) -> Cluster {
        Cluster {
            leader: Leader::init(haves.len() as u8 + 1, last),
            peers: haves.iter().map(|&h| Peer::init(last, h)).collect(),
        }
    }

    fn inits(f: usize, bound: u64, symmetric: bool) -> Vec<Cluster> {
        let mut out = vec![];
        for last in 0..=bound {
            let mut haves = vec![vec![]];
            for _ in 0..f {
                haves = haves
                    .iter()
                    .flat_map(|v: &Vec<u64>| {
                        let low = if symmetric {
                            v.last().copied().unwrap_or(0)
                        } else {
                            0
                        };
                        (low..=last).map(move |h| [v.clone(), vec![h]].concat())
                    })
                    .collect();
            }
            out.extend(haves.iter().map(|h| Cluster::init(h, last)));
        }
        out
    }
}

/// Breadth-first search to a fixpoint. A follower's successors depend only on the follower, last
/// and committed, so they are computed once with the native code and reused. A state packs last,
/// committed and four 24-bit follower numbers, sorted when symmetry is on.
#[derive(Default)]
struct Search {
    symmetric: bool,
    f: usize,
    peers: Vec<Peer>,
    ids: HashMap<Peer, u32>,
    cache: HashMap<(u32, u64, u64), (usize, usize)>,
    /// (follower, whether maybe_commit follows), or BAD
    moves: Vec<(u32, bool)>,
    seen: HashSet<u128>,
    order: Vec<(u128, u32)>,
    edges: u64,
}
const BAD: u32 = u32::MAX;
const CAPACITY: usize = 10_000_000;

impl Search {
    fn id(&mut self, p: Peer) -> u32 {
        *self.ids.entry(p).or_insert_with(|| {
            self.peers.push(p);
            self.peers.len() as u32 - 1
        })
    }

    fn pack(&self, l: &Leader, mut ids: [u32; 4]) -> u128 {
        if self.symmetric {
            ids[..self.f].sort_unstable();
        }
        let head = (l.last as u128) << 8 | l.committed as u128;
        ids.iter().fold(head, |s, &i| s << 24 | i as u128)
    }

    fn unpack(&self, s: u128) -> (Leader, [u32; 4]) {
        let mut l = Leader::init(self.f as u8 + 1, (s >> 104) as u64);
        l.committed = (s >> 96) as u64 & 255;
        let ids = [72, 48, 24, 0].map(|shift| (s >> shift) as u32 & 0xff_ffff);
        (l, ids)
    }

    fn pack_cluster(&mut self, c: &Cluster) -> u128 {
        let mut ids = [0; 4];
        for (slot, p) in ids.iter_mut().zip(&c.peers) {
            *slot = self.id(*p);
        }
        self.pack(&c.leader, ids)
    }

    fn moves(&mut self, id: u32, l: &Leader) -> (usize, usize) {
        let key = (id, l.last, l.committed);
        if let Some(&r) = self.cache.get(&key) {
            return r;
        }
        let mut found = vec![];
        let p = self.peers[id as usize];
        for e in inputs(l.last) {
            let m = match move_peer(p, e, l.last, l.committed) {
                Ok((_, 0)) => continue,
                Ok((q, done)) => (self.id(q), done == 2),
                Err(()) => (BAD, false),
            };
            if m != (id, false) {
                found.push(m);
            }
        }
        found.sort_unstable();
        found.dedup();
        let start = self.moves.len();
        self.moves.append(&mut found);
        self.cache.insert(key, (start, self.moves.len()));
        (start, self.moves.len())
    }

    /// False if the state is new and violates a property.
    fn visit(&mut self, l: &Leader, ids: [u32; 4], parent: u32) -> bool {
        self.edges += 1;
        let s = self.pack(l, ids);
        if !self.seen.insert(s) {
            return true;
        }
        self.order.push((s, parent));
        let mut peers = [self.peers[0]; 4];
        for (p, &i) in peers.iter_mut().zip(&ids[..self.f]) {
            *p = self.peers[i as usize];
        }
        good(l, &peers[..self.f])
    }

    /// Err holds the number of the last safe state on a shortest violating path.
    fn run(&mut self, bound: u64) -> Result<(), u32> {
        for c in Cluster::inits(self.f, bound, self.symmetric) {
            let ids = self.pack_cluster(&c);
            let (l, ids) = self.unpack(ids);
            assert!(self.visit(&l, ids, u32::MAX), "unsafe initial state");
        }
        let mut n = 0;
        while n < self.order.len() {
            assert!(
                self.order.len() < CAPACITY,
                "UNKNOWN: more than {CAPACITY} states"
            );
            let (old, ids) = self.unpack(self.order[n].0);
            for i in 0..self.f + 1 {
                if self.symmetric && i > 0 && i < self.f && ids[i] == ids[i - 1] {
                    continue;
                }
                let (a, b) = if i < self.f {
                    self.moves(ids[i], &old)
                } else {
                    (old.last as usize + 1, bound as usize + 1)
                };
                for j in a..b {
                    let (mut l, mut ids, mut commits) = (old, ids, true);
                    if i < self.f {
                        (ids[i], commits) = self.moves[j];
                        if ids[i] == BAD {
                            return Err(n as u32);
                        }
                    } else {
                        l.append(j as u64);
                    }
                    if commits {
                        let m = |k: usize| {
                            if k < self.f {
                                self.peers[ids[k] as usize].p.matched
                            } else {
                                0
                            }
                        };
                        l.maybe_commit(m(0), m(1), m(2), m(3));
                    }
                    if l.committed < old.committed || !self.visit(&l, ids, n as u32) {
                        return Err(n as u32);
                    }
                }
            }
            n += 1;
        }
        Ok(())
    }

    /// Turns a path of canonical states into concrete events by re-running the plain model.
    fn trace(&mut self, mut n: u32, bound: u64) -> String {
        let mut path = vec![];
        while n != u32::MAX {
            let (s, parent) = self.order[n as usize];
            path.push(s);
            n = parent;
        }
        let (l, ids) = self.unpack(path.pop().unwrap());
        let mut c = Cluster {
            leader: l,
            peers: ids[..self.f]
                .iter()
                .map(|&i| self.peers[i as usize])
                .collect(),
        };
        let haves: Vec<_> = c.peers.iter().map(|p| p.have.to_string()).collect();
        let mut out = format!("{} {}", l.last, haves.join(" "));
        loop {
            let want = path.pop();
            let hit = c
                .events(bound)
                .into_iter()
                .find_map(|e| match (c.step(e), want) {
                    (Ok(Some(d)), Some(s)) => (self.pack_cluster(&d) == s).then_some((e, d)),
                    (Err(()), None) => Some((e, c.clone())),
                    _ => None,
                });
            let ((who, k, x, y), next) = hit.expect("canonical path has no concrete event");
            out += &format!(" {who},{k},{x},{y}");
            if want.is_none() {
                return out;
            }
            c = next;
        }
    }

    fn summary(&self) -> String {
        let used: BTreeSet<u32> = (self.order.iter())
            .flat_map(|&(s, _)| self.unpack(s).1[..self.f].to_vec())
            .collect();
        let states: BTreeSet<_> = used
            .iter()
            .map(|&i| self.peers[i as usize].p.state as u8)
            .collect();
        let committed = self
            .order
            .iter()
            .map(|&(s, _)| self.unpack(s).0.committed)
            .max();
        format!(
            "states={} edges={} followers={} progress_states={states:?} max_committed={}",
            self.order.len(),
            self.edges,
            used.len(),
            committed.unwrap()
        )
    }
}

fn bfs(f: usize, bound: u64, symmetric: bool) -> (String, Search) {
    assert!(bound < 255);
    let mut s = Search {
        symmetric,
        f,
        ..Search::default()
    };
    let out = match s.run(bound) {
        Ok(()) => format!("PASS unbounded for indexes<={bound} {}", s.summary()),
        Err(n) => format!("FAIL {}", s.trace(n, bound)),
    };
    (out, s)
}

/// The symmetric search must visit exactly the canonical images of the full one.
fn symmetry(f: usize, bound: u64) -> String {
    let ((a, full), (b, mut small)) = (bfs(f, bound, false), bfs(f, bound, true));
    assert!(a.starts_with("PASS") && b.starts_with("PASS"));
    let mut images = HashSet::default();
    for &(s, _) in &full.order {
        let (l, ids) = full.unpack(s);
        let peers = ids[..f].iter().map(|&i| full.peers[i as usize]).collect();
        images.insert(small.pack_cluster(&Cluster { leader: l, peers }));
    }
    assert!(images == small.seen, "symmetry is not a bisimulation");
    format!("full={} symmetric={}", full.order.len(), small.order.len())
}

/// Every event in every reachable state: "state;event;V", "...;D" or "...;next state".
fn edges(f: usize, bound: u64) -> String {
    let flat = |c: &Cluster| {
        let mut out = format!("{} {}", c.leader.last, c.leader.committed);
        c.peers.iter().for_each(|p| p.dump(&mut out));
        out
    };
    let mut todo = Cluster::inits(f, bound, false);
    let mut seen: HashSet<Cluster> = todo.iter().cloned().collect();
    let mut out = String::new();
    while let Some(c) = todo.pop() {
        for e in c.events(bound) {
            let r = match c.step(e) {
                Err(()) => "V".into(),
                Ok(None) => "D".into(),
                Ok(Some(d)) => {
                    let r = flat(&d);
                    if seen.insert(d.clone()) {
                        todo.push(d);
                    }
                    r
                }
            };
            out += &format!("{};{} {} {} {};{r}\n", flat(&c), e.0, e.1, e.2, e.3);
        }
    }
    out
}

/// Plain Stateright over the plain model, without symmetry or caching. None is a violation.
struct Plain(usize, u64);
impl Model for Plain {
    type State = Option<Cluster>;
    type Action = Event;
    fn init_states(&self) -> Vec<Self::State> {
        Cluster::inits(self.0, self.1, false)
            .into_iter()
            .map(Some)
            .collect()
    }
    fn actions(&self, s: &Self::State, out: &mut Vec<Event>) {
        out.extend(s.iter().flat_map(|s| s.events(self.1)));
    }
    fn next_state(&self, s: &Self::State, e: Event) -> Option<Self::State> {
        s.as_ref()
            .unwrap()
            .step(e)
            .map_or(Some(None), |t| t.map(Some))
    }
    fn properties(&self) -> Vec<Property<Self>> {
        vec![Property::<Self>::always("safe", |_, s| s.is_some())]
    }
}

/// One follower for all indexes up to bound, while last and committed grow arbitrarily. Prints
/// the (control, matched >= committed) pairs it reaches and the edges between them.
fn local(bound: u64) -> String {
    type State = (Peer, u64, u64);
    // Event kinds of the environment: last or committed grows by one, repeatedly if needed.
    const LAST: u8 = 100;
    const COMMITTED: u8 = 101;
    let class = |(p, _, committed): State| {
        let q = &p.p;
        let control = (q.state as u8, q.paused, q.ins.count, q.recent_active);
        (control, q.matched >= committed)
    };
    let (mut init, mut states, mut edges) =
        (HashSet::default(), HashSet::default(), HashSet::default());
    let mut order: Vec<(State, usize, (u8, u64, u64))> = vec![];
    for last in 0..=bound {
        for have in 0..=last {
            let s = (Peer::init(last, have), last, 0);
            init.insert(class(s));
            order.push((s, usize::MAX, (0, last, have)));
        }
    }
    let mut seen: HashSet<State> = order.iter().map(|o| o.0).collect();
    let mut n = 0;
    while n < order.len() {
        let s @ (p, last, committed) = order[n].0;
        states.insert(class(s));
        let mut next = vec![];
        if last < bound {
            next.push(((p, last + 1, committed), (LAST, last + 1, 0)));
        }
        if committed < last {
            next.push(((p, last, committed + 1), (COMMITTED, committed + 1, 0)));
        }
        for e in inputs(last) {
            match move_peer(p, e, last, committed) {
                Ok((_, 0)) => {}
                Ok((q, done)) => {
                    let t = (q, last, committed);
                    edges.insert((class(s), done == 2, class(t)));
                    next.push((t, e));
                }
                Err(()) => {
                    let (mut trace, mut i) = (vec![e], n);
                    while i != usize::MAX {
                        trace.push(order[i].2);
                        i = order[i].1;
                    }
                    trace.reverse();
                    return format!("FAIL {trace:?}");
                }
            }
        }
        for (t, e) in next {
            if seen.insert(t) {
                order.push((t, n, e));
            }
        }
        n += 1;
    }
    format!(
        "PASS states={}\n{init:?}\n{states:?}\n{edges:?}",
        order.len()
    )
}

/// Calls check(leader before, matched) for all indexes up to bound with matched, committed <= last.
fn leaders(f: usize, bound: u64, mut check: impl FnMut(Leader, [u64; 4]) -> bool) -> String {
    let base = bound + 1;
    let mut n = 0;
    for last in 0..=bound {
        for code in 0..base.pow(f as u32 + 1) {
            let v: Vec<u64> = (0..=f as u32).map(|i| code / base.pow(i) % base).collect();
            if v.iter().any(|&x| x > last) {
                continue;
            }
            let mut l = Leader::init(f as u8 + 1, last);
            l.committed = v[f];
            let mut m = [0; 4];
            m[..f].copy_from_slice(&v[..f]);
            n += 1;
            if !check(l, m) {
                return format!(
                    "FAIL {last} {} {}",
                    v[f],
                    m.map(|x| x.to_string()).join(" ")
                );
            }
        }
    }
    format!("PASS cases={n}")
}

/// The commit rule establishes a majority whenever it moves, and moves only forward, up to last.
fn lemma(l: Leader, m: [u64; 4]) -> bool {
    let mut k = l;
    k.maybe_commit(m[0], m[1], m[2], m[3]);
    k == l
        || (k.committed > l.committed && k.committed <= l.last && k.quorum(m[0], m[1], m[2], m[3]))
}

/// The hand-written rule equals RaftLog's comparison applied to the real Configuration.
fn same_rule(l: Leader, m: [u64; 4]) -> bool {
    use upstream::quorum::Configuration;
    struct Acks(Leader, [u64; 4]);
    impl upstream::AckedIndexer for Acks {
        fn acked_index(&self, id: u64) -> Option<upstream::Index> {
            let index = if id == 0 {
                self.0.last
            } else {
                self.1[id as usize - 1]
            };
            Some(upstream::Index { index, group_id: 0 })
        }
    }
    let real = Configuration::new((0..l.voters as u64).collect());
    let index = real.committed_index(false, &Acks(l, m)).0;
    let mut k = l;
    k.maybe_commit(m[0], m[1], m[2], m[3]);
    k.committed == index.max(l.committed)
}

/// Init values, then events. All but the last event must be enabled and safe.
fn replay(f: usize, args: &[String]) -> String {
    let nums: Vec<u64> = args[..=f].iter().map(|a| a.parse().unwrap()).collect();
    assert!(nums[0] <= MAX && nums[1..].iter().all(|&h| h <= nums[0]));
    let mut c = Cluster::init(&nums[1..], nums[0]);
    let mut out = String::new();
    for (i, a) in args[f + 1..].iter().enumerate() {
        let v: Vec<u64> = a.split(',').map(|x| x.parse().unwrap()).collect();
        c = match c.step((v[0] as usize, v[1] as u8, v[2], v[3])) {
            Err(()) => return format!("{out}VIOLATION after {} events", i + 1),
            Ok(None) => return format!("{out}DISABLED {a}"),
            Ok(Some(d)) => d,
        };
        out += &format!("{a} -> {c:?}\n");
    }
    out + "SAFE"
}

fn main() {
    std::panic::set_hook(Box::new(|e| {
        // Panics inside the model are caught and are violations. Ours must stay visible.
        if e.location().is_some_and(|l| l.file().ends_with("main.rs")) {
            println!("{e}");
        }
    }));
    let args: Vec<String> = std::env::args().skip(1).collect();
    let num = |i: usize| args[i].parse::<u64>().unwrap();
    let out = match args[0].as_str() {
        "calls" => {
            let mut out = std::io::BufWriter::new(std::io::stdout().lock());
            for line in std::io::stdin().lock().lines() {
                let r = model::call(&mut line.unwrap().split_whitespace());
                writeln!(out, "{r}").unwrap();
            }
            return;
        }
        "bfs" => bfs(num(1) as usize, num(2), true).0,
        "symmetry" => symmetry(num(1) as usize, num(2)),
        "stateright" => {
            let c = Plain(num(1) as usize, num(2)).checker().spawn_bfs().join();
            let depth = c.discovery("safe").map(|p| p.into_actions().len());
            format!("states={} violation={depth:?}", c.unique_state_count())
        }
        "edges" => edges(num(1) as usize, num(2)),
        "local" => local(num(1)),
        "lemma" => leaders(num(1) as usize, num(2), lemma),
        "rule" => leaders(num(1) as usize, num(2), same_rule),
        "replay" => replay(num(1) as usize, &args[2..]),
        _ => panic!("unknown command"),
    };
    println!("{out}");
}
