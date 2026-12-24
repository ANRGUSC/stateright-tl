//! Decision procedure for LTL under weak and strong fairness on a finite graph.
//!
//! This file is translated to Lean by Charon and Aeneas and proved correct in
//! `verification/`. It is compiled unchanged into the crate and is what
//! [`Graph::check`](super::Graph::check) runs. Keep it free of dependencies,
//! closures, iterators and conditional compilation. After any edit run
//! `verification/check.sh`.
//!
//! The input is plain data. States are numbered from 0. The edges leaving
//! state `s` are numbered `row[s]..row[s + 1]`, and edge `e` leads to `dst[e]`.
//! Atoms and fairness classes are truth tables over states and edges.

/// Vectors indexed by product nodes, product edges or tableau entries stay
/// below this length.
const CAP: usize = 4_294_967_293;

/// Numbers of subformulas and of fairness classes stay below this.
const TABLE: usize = 1_000_000_000;

/// A finite graph in compressed row form. Parallel edges and self-loops are allowed.
pub struct Graph {
    pub roots: Vec<usize>,
    pub row: Vec<usize>,
    pub dst: Vec<usize>,
}

/// One fairness assumption. `enabled` is indexed by state and `taken` by edge.
pub struct Class {
    pub strong: bool,
    pub enabled: Vec<bool>,
    pub taken: Vec<bool>,
}

/// A subformula. Operands are indices of earlier entries.
pub enum Node {
    Const(bool),
    Atom(usize),
    Not(usize),
    And(usize, usize),
    Or(usize, usize),
    Next(usize),
    Until(usize, usize),
    Release(usize, usize),
}

/// A formula as a table of subformulas. `atoms` gives each atom's truth on each edge.
pub struct Formula {
    pub nodes: Vec<Node>,
    pub root: usize,
    pub atoms: Vec<Vec<bool>>,
}

/// A run that follows `prefix` once and `cycle` forever. A step is a state and
/// the position of an edge among those leaving it.
pub struct Trace {
    pub start: usize,
    pub prefix: Vec<(usize, usize)>,
    pub cycle: Vec<(usize, usize)>,
}

pub enum Outcome {
    /// Every fair run satisfies the formula.
    Verified,
    /// The trace is a fair run that violates the formula.
    Violated(Trace),
    /// No run is fair.
    Infeasible,
    /// The input tables are malformed.
    Invalid,
    /// A limit was reached or the caller asked to stop.
    Stopped,
    /// A candidate counterexample failed its final check.
    Internal,
}

/// Bounds on the product of the graph and the tableau.
pub struct Limits {
    pub nodes: usize,
    pub edges: usize,
}

/// Asked regularly whether to go on.
pub trait Poll {
    fn poll(&mut self) -> bool;
}

// ---------------------------------------------------------------- validation

fn all_below(v: &Vec<usize>, n: usize) -> bool {
    let mut i = 0;
    while i < v.len() {
        if v[i] >= n {
            return false;
        }
        i += 1;
    }
    true
}

fn ascending(row: &Vec<usize>) -> bool {
    let mut i = 1;
    while i < row.len() {
        if row[i - 1] > row[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn valid_graph(g: &Graph) -> bool {
    if g.row.len() == 0 || g.row.len() > CAP || g.dst.len() > CAP || g.roots.len() == 0 {
        return false;
    }
    let n = g.row.len() - 1;
    if g.row[0] != 0 || g.row[n] != g.dst.len() {
        return false;
    }
    if !ascending(&g.row) {
        return false;
    }
    if !all_below(&g.dst, n) {
        return false;
    }
    all_below(&g.roots, n)
}

fn valid_classes(fair: &Vec<Class>, states: usize, edges: usize) -> bool {
    if fair.len() > TABLE {
        return false;
    }
    let mut j = 0;
    while j < fair.len() {
        if fair[j].enabled.len() != states || fair[j].taken.len() != edges {
            return false;
        }
        j += 1;
    }
    true
}

fn valid_node(node: &Node, i: usize, atoms: usize) -> bool {
    match node {
        Node::Const(_) => true,
        Node::Atom(a) => *a < atoms,
        Node::Not(a) => *a < i,
        Node::Next(a) => *a < i,
        Node::And(a, b) => *a < i && *b < i,
        Node::Or(a, b) => *a < i && *b < i,
        Node::Until(a, b) => *a < i && *b < i,
        Node::Release(a, b) => *a < i && *b < i,
    }
}

fn valid_nodes(nodes: &Vec<Node>, atoms: usize) -> bool {
    let mut i = 0;
    while i < nodes.len() {
        if !valid_node(&nodes[i], i, atoms) {
            return false;
        }
        i += 1;
    }
    true
}

fn valid_atoms(atoms: &Vec<Vec<bool>>, edges: usize) -> bool {
    let mut a = 0;
    while a < atoms.len() {
        if atoms[a].len() != edges {
            return false;
        }
        a += 1;
    }
    true
}

fn valid_formula(f: &Formula, edges: usize) -> bool {
    if f.nodes.len() > TABLE || f.root >= f.nodes.len() {
        return false;
    }
    if !valid_nodes(&f.nodes, f.atoms.len()) {
        return false;
    }
    valid_atoms(&f.atoms, edges)
}

// ------------------------------------------------------------------- tableau
//
// A requirement set gives some subformulas a wanted truth value. It is a
// vector with 0 for no requirement, 1 for true and 2 for false. A branch
// resolves the requirements at one position from the largest subformula down.
// The result is a list of tests on the current edge, the requirements for the
// next position and the eventualities put off to it.

struct Branch {
    /// Subformulas from here up are resolved.
    pos: usize,
    now: Vec<u8>,
    next: Vec<u8>,
    /// Temporal-free subformulas that must be true, and false, on the edge.
    yes: Vec<usize>,
    no: Vec<usize>,
    defer: Vec<bool>,
}

/// A resolved branch. The next requirement set is given by number.
struct Leaf {
    next: usize,
    yes: Vec<usize>,
    no: Vec<usize>,
    defer: Vec<bool>,
}

fn fork(b: &Branch) -> Branch {
    Branch {
        pos: b.pos,
        now: b.now.clone(),
        next: b.next.clone(),
        yes: b.yes.clone(),
        no: b.no.clone(),
        defer: b.defer.clone(),
    }
}

/// Require a truth value. False if the opposite is already required.
fn want(v: &mut Vec<u8>, i: usize, value: bool) -> bool {
    let code = if value { 1 } else { 2 };
    let old = v[i];
    if old == 0 {
        v[i] = code;
        true
    } else {
        old == code
    }
}

/// Mark the subformulas without temporal operators.
fn plain_node(node: &Node, plain: &Vec<bool>) -> bool {
    match node {
        Node::Const(_) => true,
        Node::Atom(_) => true,
        Node::Not(a) => plain[*a],
        Node::And(a, b) => plain[*a] && plain[*b],
        Node::Or(a, b) => plain[*a] && plain[*b],
        Node::Next(_) => false,
        Node::Until(_, _) => false,
        Node::Release(_, _) => false,
    }
}

fn plain_nodes(nodes: &Vec<Node>) -> Vec<bool> {
    let mut plain = Vec::new();
    let mut i = 0;
    while i < nodes.len() {
        let p = plain_node(&nodes[i], &plain);
        plain.push(p);
        i += 1;
    }
    plain
}

fn eventual_node(node: &Node) -> bool {
    match node {
        Node::Const(_) => false,
        Node::Atom(_) => false,
        Node::Not(_) => false,
        Node::And(_, _) => false,
        Node::Or(_, _) => false,
        Node::Next(_) => false,
        Node::Until(_, _) => true,
        Node::Release(_, _) => true,
    }
}

fn eventual_nodes(nodes: &Vec<Node>) -> Vec<bool> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < nodes.len() {
        out.push(eventual_node(&nodes[i]));
        i += 1;
    }
    out
}

/// Require the opposite value of a temporal-free subformula. This keeps
/// alternatives disjoint. Others are left open.
fn exclude(plain: &Vec<bool>, b: &mut Branch, i: usize, value: bool) -> bool {
    if plain[i] {
        want(&mut b.now, i, !value)
    } else {
        true
    }
}

/// Both operands take the value.
fn both(b: &mut Branch, l: usize, r: usize, value: bool) -> bool {
    if want(&mut b.now, l, value) {
        want(&mut b.now, r, value)
    } else {
        false
    }
}

/// At least one operand takes the value. The second alternative goes to `work`.
fn either(
    plain: &Vec<bool>,
    b: &mut Branch,
    l: usize,
    r: usize,
    value: bool,
    work: &mut Vec<Branch>,
) -> bool {
    let mut other = fork(b);
    if exclude(plain, &mut other, l, value) {
        if want(&mut other.now, r, value) {
            work.push(other);
        }
    }
    want(&mut b.now, l, value)
}

/// `r` takes the value now, or `l` does and node `i` is required again at the
/// next position.
fn until(
    plain: &Vec<bool>,
    b: &mut Branch,
    i: usize,
    l: usize,
    r: usize,
    value: bool,
    work: &mut Vec<Branch>,
) -> bool {
    let mut later = fork(b);
    if exclude(plain, &mut later, r, value) {
        if want(&mut later.now, l, value) {
            if want(&mut later.next, i, value) {
                later.defer[i] = true;
                work.push(later);
            }
        }
    }
    want(&mut b.now, r, value)
}

/// `r` takes the value now, and either `l` does too or node `i` is required
/// again at the next position. `again` is the value required of node `i`.
fn release(
    plain: &Vec<bool>,
    b: &mut Branch,
    i: usize,
    l: usize,
    r: usize,
    value: bool,
    work: &mut Vec<Branch>,
) -> bool {
    if want(&mut b.now, r, value) {
        let mut later = fork(b);
        if exclude(plain, &mut later, l, value) {
            if want(&mut later.next, i, value) {
                work.push(later);
            }
        }
        want(&mut b.now, l, value)
    } else {
        false
    }
}

/// Resolve one subformula. False if the branch is contradictory.
fn resolve(nodes: &Vec<Node>, plain: &Vec<bool>, b: &mut Branch, work: &mut Vec<Branch>) -> bool {
    let i = b.pos - 1;
    b.pos = i;
    let code = b.now[i];
    if code == 0 {
        return true;
    }
    let value = code == 1;
    if plain[i] {
        if value {
            b.yes.push(i);
        } else {
            b.no.push(i);
        }
        return true;
    }
    match &nodes[i] {
        Node::Const(_) => true,
        Node::Atom(_) => true,
        Node::Not(a) => want(&mut b.now, *a, !value),
        Node::Next(a) => want(&mut b.next, *a, value),
        Node::And(l, r) => {
            if value {
                both(b, *l, *r, true)
            } else {
                either(plain, b, *l, *r, false, work)
            }
        }
        Node::Or(l, r) => {
            if value {
                either(plain, b, *l, *r, true, work)
            } else {
                both(b, *l, *r, false)
            }
        }
        Node::Until(l, r) => {
            if value {
                until(plain, b, i, *l, *r, true, work)
            } else {
                release(plain, b, i, *l, *r, false, work)
            }
        }
        Node::Release(l, r) => {
            if value {
                release(plain, b, i, *l, *r, true, work)
            } else {
                until(plain, b, i, *l, *r, false, work)
            }
        }
    }
}

/// Resolve a branch to the end. False if it is contradictory.
fn finish(nodes: &Vec<Node>, plain: &Vec<bool>, b: &mut Branch, work: &mut Vec<Branch>) -> bool {
    while b.pos > 0 {
        if work.len() >= CAP {
            return false;
        }
        if !resolve(nodes, plain, b, work) {
            return false;
        }
    }
    true
}

fn same(a: &Vec<u8>, b: &Vec<u8>) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Number of a requirement set. The result is `sets.len()` if it is new.
fn find_set(sets: &Vec<Vec<u8>>, set: &Vec<u8>) -> usize {
    let mut i = 0;
    while i < sets.len() {
        if same(&sets[i], set) {
            return i;
        }
        i += 1;
    }
    i
}

/// The requirement sets met so far and the resolved branches of each.
struct Tableau {
    /// Per subformula, whether it is temporal-free and whether it is an until
    /// or a release.
    plain: Vec<bool>,
    eventual: Vec<bool>,
    sets: Vec<Vec<u8>>,
    ready: Vec<bool>,
    leaves: Vec<Vec<Leaf>>,
}

/// Resolve set `q` if that has not been done. False if a limit is reached.
fn prepare<P: Poll>(nodes: &Vec<Node>, t: &mut Tableau, q: usize, poll: &mut P) -> bool {
    if t.ready[q] {
        return true;
    }
    let m = nodes.len();
    let mut work = Vec::new();
    work.push(Branch {
        pos: m,
        now: t.sets[q].clone(),
        next: vec![0; m],
        yes: Vec::new(),
        no: Vec::new(),
        defer: vec![false; m],
    });
    let mut leaves = Vec::new();
    let mut i = 0;
    while i < work.len() {
        if work.len() >= CAP || t.sets.len() >= CAP {
            return false;
        }
        if !poll.poll() {
            return false;
        }
        let mut b = fork(&work[i]);
        let live = finish(nodes, &t.plain, &mut b, &mut work);
        if work.len() >= CAP {
            return false;
        }
        if live {
            let next = find_set(&t.sets, &b.next);
            if next == t.sets.len() {
                t.sets.push(b.next);
                t.ready.push(false);
                t.leaves.push(Vec::new());
            }
            leaves.push(Leaf {
                next,
                yes: b.yes,
                no: b.no,
                defer: b.defer,
            });
        }
        i += 1;
    }
    t.leaves[q] = leaves;
    t.ready[q] = true;
    true
}

/// Evaluate the temporal-free subformulas on an edge.
fn letter(f: &Formula, plain: &Vec<bool>, e: usize) -> Vec<bool> {
    let mut val: Vec<bool> = Vec::new();
    let mut i = 0;
    while i < f.nodes.len() {
        let v = if plain[i] {
            match &f.nodes[i] {
                Node::Const(v) => *v,
                Node::Atom(a) => f.atoms[*a][e],
                Node::Not(a) => !val[*a],
                Node::And(a, b) => val[*a] && val[*b],
                Node::Or(a, b) => val[*a] || val[*b],
                Node::Next(_) => false,
                Node::Until(_, _) => false,
                Node::Release(_, _) => false,
            }
        } else {
            false
        };
        val.push(v);
        i += 1;
    }
    val
}

fn all_are(val: &Vec<bool>, list: &Vec<usize>, value: bool) -> bool {
    let mut i = 0;
    while i < list.len() {
        if val[list[i]] != value {
            return false;
        }
        i += 1;
    }
    true
}

// ------------------------------------------------------------------- product

/// Reachable pairs of a graph state and a requirement set.
struct Product {
    state: Vec<usize>,
    set: Vec<usize>,
    /// The edge that first reached a node and its source, or 0 for an initial
    /// node. Edge numbers are one higher here.
    via: Vec<usize>,
    parent: Vec<usize>,
    row: Vec<usize>,
    dst: Vec<usize>,
    /// The graph edge and the leaf behind each product edge.
    edge: Vec<usize>,
    leaf: Vec<usize>,
    /// Nodes with the same graph state form a list. Numbers are one higher here.
    head: Vec<usize>,
    link: Vec<usize>,
}

/// Number of the pair, or the number of nodes if it is new.
fn find_node(p: &Product, s: usize, q: usize) -> usize {
    let mut i = p.head[s];
    while i != 0 {
        if p.set[i - 1] == q {
            return i - 1;
        }
        i = p.link[i - 1];
    }
    p.state.len()
}

/// Add the pair unless present. The caller has checked the node limit.
fn intern(p: &mut Product, s: usize, q: usize, via: usize, parent: usize) -> usize {
    let i = find_node(p, s, q);
    if i == p.state.len() {
        p.state.push(s);
        p.set.push(q);
        p.via.push(via);
        p.parent.push(parent);
        let h = p.head[s];
        p.link.push(h);
        p.head[s] = i + 1;
    }
    i
}

/// Add a product edge for each leaf of the source's set that accepts graph edge `e`.
fn join(
    g: &Graph,
    t: &Tableau,
    p: &mut Product,
    u: usize,
    e: usize,
    val: &Vec<bool>,
    lim: &Limits,
) -> bool {
    let q = p.set[u];
    let mut k = 0;
    while k < t.leaves[q].len() {
        if all_are(val, &t.leaves[q][k].yes, true) && all_are(val, &t.leaves[q][k].no, false) {
            if p.state.len() >= lim.nodes || p.state.len() >= CAP {
                return false;
            }
            if p.dst.len() >= lim.edges || p.dst.len() >= CAP {
                return false;
            }
            let next = t.leaves[q][k].next;
            let via = p.dst.len() + 1;
            let w = intern(p, g.dst[e], next, via, u);
            p.dst.push(w);
            p.edge.push(e);
            p.leaf.push(k);
        }
        k += 1;
    }
    true
}

/// Add the edges leaving product node `u`.
fn successors<P: Poll>(
    g: &Graph,
    f: &Formula,
    t: &Tableau,
    p: &mut Product,
    u: usize,
    lim: &Limits,
    poll: &mut P,
) -> bool {
    let s = p.state[u];
    let mut e = g.row[s];
    while e < g.row[s + 1] {
        if !poll.poll() {
            return false;
        }
        let val = letter(f, &t.plain, e);
        if !join(g, t, p, u, e, &val, lim) {
            return false;
        }
        e += 1;
    }
    true
}

fn start_nodes(g: &Graph, p: &mut Product, lim: &Limits) -> bool {
    let mut i = 0;
    while i < g.roots.len() {
        if p.state.len() >= lim.nodes || p.state.len() >= CAP {
            return false;
        }
        intern(p, g.roots[i], 0, 0, 0);
        i += 1;
    }
    true
}

/// Build the reachable product. False if a limit is reached.
fn explore<P: Poll>(
    g: &Graph,
    f: &Formula,
    t: &mut Tableau,
    p: &mut Product,
    lim: &Limits,
    poll: &mut P,
) -> bool {
    if !start_nodes(g, p, lim) {
        return false;
    }
    let mut u = 0;
    while u < p.state.len() {
        if u >= CAP {
            return false;
        }
        let q = p.set[u];
        if !prepare(&f.nodes, t, q, poll) {
            return false;
        }
        if !successors(g, f, t, p, u, lim, poll) {
            return false;
        }
        let end = p.dst.len();
        p.row.push(end);
        u += 1;
    }
    true
}

// ------------------------------------------------ strongly connected components

/// Path-based depth-first search (Purdom, Munro, Cheriyan, Mehlhorn, Gabow).
/// `pend[..np]` holds visited nodes without a component, in order of
/// discovery. `bound[..nb]` cuts it into runs of nodes known to reach each
/// other. `call[..nc]` is the current path.
struct Search {
    /// Position in `pend` plus one, or 0 before discovery.
    pos: Vec<usize>,
    done: Vec<bool>,
    label: Vec<usize>,
    cursor: Vec<usize>,
    pend: Vec<usize>,
    np: usize,
    bound: Vec<usize>,
    nb: usize,
    call: Vec<usize>,
    nc: usize,
}

fn enter(row: &Vec<usize>, s: &mut Search, v: usize) {
    let np = s.np;
    let nb = s.nb;
    let nc = s.nc;
    s.pend[np] = v;
    s.bound[nb] = np;
    s.call[nc] = v;
    s.np = np + 1;
    s.nb = nb + 1;
    s.nc = nc + 1;
    s.pos[v] = np + 1;
    s.cursor[v] = row[v];
}

/// An edge returned to pending node number `at`. Join the runs above it.
fn merge(s: &mut Search, at: usize) {
    while s.bound[s.nb - 1] > at {
        s.nb -= 1;
    }
}

/// The top run is a component. Label it with its first node.
fn close(s: &mut Search, b: usize, v: usize) {
    let mut i = b;
    while i < s.np {
        let u = s.pend[i];
        s.done[u] = true;
        s.label[u] = v;
        i += 1;
    }
    s.np = b;
    s.nb -= 1;
}

fn advance(row: &Vec<usize>, dst: &Vec<usize>, active: &Vec<bool>, s: &mut Search) {
    let v = s.call[s.nc - 1];
    let k = s.cursor[v];
    if k < row[v + 1] {
        s.cursor[v] = k + 1;
        let w = dst[k];
        if active[w] && !s.done[w] {
            if s.pos[w] == 0 {
                enter(row, s, w);
            } else {
                let at = s.pos[w] - 1;
                merge(s, at);
            }
        }
    } else {
        s.nc -= 1;
        let b = s.bound[s.nb - 1];
        if s.pos[v] == b + 1 {
            close(s, b, v);
        }
    }
}

fn walk<P: Poll>(
    row: &Vec<usize>,
    dst: &Vec<usize>,
    active: &Vec<bool>,
    s: &mut Search,
    poll: &mut P,
) -> bool {
    while s.nc > 0 {
        if !poll.poll() {
            return false;
        }
        advance(row, dst, active, s);
    }
    true
}

/// Two active nodes get the same label iff each reaches the other through
/// active nodes. The label is a member of the component. Labels of inactive
/// nodes are meaningless. None if the caller asked to stop.
fn components<P: Poll>(
    row: &Vec<usize>,
    dst: &Vec<usize>,
    active: &Vec<bool>,
    poll: &mut P,
) -> Option<Vec<usize>> {
    let n = active.len();
    let mut s = Search {
        pos: vec![0; n],
        done: vec![false; n],
        label: vec![0; n],
        cursor: vec![0; n],
        pend: vec![0; n],
        np: 0,
        bound: vec![0; n],
        nb: 0,
        call: vec![0; n],
        nc: 0,
    };
    let mut v = 0;
    while v < n {
        if active[v] && !s.done[v] {
            enter(row, &mut s, v);
            if !walk(row, dst, active, &mut s, poll) {
                return None;
            }
        }
        v += 1;
    }
    Some(s.label)
}

// ---------------------------------------------------------------- acceptance

/// Something a fair violating run does infinitely often.
enum Goal {
    /// Take any step.
    Step,
    /// Respect a fairness class.
    Class(usize),
    /// Not put off this eventuality.
    Until(usize),
    /// Arrive at this product node. Only used to close a cycle.
    Node(usize),
}

/// Goals are numbered. The first is a step, then come classes and subformulas.
fn goal(fair: &Vec<Class>, i: usize) -> Goal {
    if i == 0 {
        Goal::Step
    } else if i - 1 < fair.len() {
        Goal::Class(i - 1)
    } else {
        Goal::Until(i - 1 - fair.len())
    }
}

/// Does product edge `k` from `u` meet the goal?
fn meets(fair: &Vec<Class>, t: &Tableau, p: &Product, goal: &Goal, u: usize, k: usize) -> bool {
    match goal {
        Goal::Step => true,
        Goal::Class(j) => {
            if fair[*j].taken[p.edge[k]] {
                true
            } else if fair[*j].strong {
                false
            } else {
                !fair[*j].enabled[p.state[u]]
            }
        }
        Goal::Until(i) => {
            let q = p.set[u];
            !t.leaves[q][p.leaf[k]].defer[*i]
        }
        Goal::Node(v) => p.dst[k] == *v,
    }
}

/// Must a run that never meets the goal again avoid node `u` in the long run?
fn leaves_node(fair: &Vec<Class>, p: &Product, goal: &Goal, u: usize) -> bool {
    match goal {
        Goal::Step => true,
        Goal::Class(j) => {
            if fair[*j].strong {
                fair[*j].enabled[p.state[u]]
            } else {
                true
            }
        }
        Goal::Until(_) => true,
        Goal::Node(_) => true,
    }
}

/// Is product edge `k` inside the component of its source `u`?
fn inside(p: &Product, active: &Vec<bool>, label: &Vec<usize>, u: usize, k: usize) -> bool {
    let w = p.dst[k];
    active[w] && label[w] == label[u]
}

fn meets_from(
    fair: &Vec<Class>,
    t: &Tableau,
    p: &Product,
    goal: &Goal,
    active: &Vec<bool>,
    label: &Vec<usize>,
    u: usize,
) -> bool {
    let mut k = p.row[u];
    while k < p.row[u + 1] {
        if inside(p, active, label, u, k) {
            if meets(fair, t, p, goal, u, k) {
                return true;
            }
        }
        k += 1;
    }
    false
}

/// For each component, whether some inner edge meets the goal.
fn met<P: Poll>(
    fair: &Vec<Class>,
    t: &Tableau,
    p: &Product,
    goal: &Goal,
    active: &Vec<bool>,
    label: &Vec<usize>,
    poll: &mut P,
) -> Option<Vec<bool>> {
    let n = active.len();
    let mut found = vec![false; n];
    let mut u = 0;
    while u < n {
        if !poll.poll() {
            return None;
        }
        if active[u] {
            let c = label[u];
            if !found[c] {
                if meets_from(fair, t, p, goal, active, label, u) {
                    found[c] = true;
                }
            }
        }
        u += 1;
    }
    Some(found)
}

/// Remove the nodes that a goal rules out and mark their components.
fn discard(
    fair: &Vec<Class>,
    t: &Tableau,
    p: &Product,
    goal: &Goal,
    active: &Vec<bool>,
    label: &Vec<usize>,
    found: &Vec<bool>,
    keep: &mut Vec<bool>,
    fail: &mut Vec<bool>,
) {
    let mut u = 0;
    while u < active.len() {
        if active[u] {
            let c = label[u];
            if !found[c] {
                if leaves_node(fair, p, goal, u) {
                    keep[u] = false;
                    fail[c] = true;
                }
            }
        }
        u += 1;
    }
}

/// Judge every component by every goal. False if the caller asked to stop.
fn judge<P: Poll>(
    fair: &Vec<Class>,
    t: &Tableau,
    p: &Product,
    active: &Vec<bool>,
    label: &Vec<usize>,
    keep: &mut Vec<bool>,
    fail: &mut Vec<bool>,
    poll: &mut P,
) -> bool {
    let goals = 1 + fair.len() + t.eventual.len();
    let mut i = 0;
    while i < goals {
        let g = goal(fair, i);
        if relevant(t, &g) {
            match met(fair, t, p, &g, active, label, poll) {
                None => return false,
                Some(found) => discard(fair, t, p, &g, active, label, &found, keep, fail),
            }
        }
        i += 1;
    }
    true
}

/// Only until and release subformulas are ever put off.
fn relevant(t: &Tableau, goal: &Goal) -> bool {
    match goal {
        Goal::Step => true,
        Goal::Class(_) => true,
        Goal::Until(i) => t.eventual[*i],
        Goal::Node(_) => true,
    }
}

/// First active node whose component passed, or the number of nodes.
fn passed(active: &Vec<bool>, label: &Vec<usize>, fail: &Vec<bool>) -> usize {
    let mut u = 0;
    while u < active.len() {
        if active[u] {
            if !fail[label[u]] {
                return u;
            }
        }
        u += 1;
    }
    u
}

fn any(v: &Vec<bool>) -> bool {
    let mut i = 0;
    while i < v.len() {
        if v[i] {
            return true;
        }
        i += 1;
    }
    false
}

/// A component with a fair violating cycle, or the reason there is none.
enum Candidate {
    Empty,
    Found(usize, Vec<bool>, Vec<usize>),
    Stopped,
    Stuck,
}

/// Discard nodes in rounds until a component passes every goal or none is left.
/// A component can fail strong fairness while a smaller cycle inside is fair.
fn accepting<P: Poll>(fair: &Vec<Class>, t: &Tableau, p: &Product, poll: &mut P) -> Candidate {
    let n = p.state.len();
    let mut active = vec![true; n];
    let mut round = 0;
    while round <= n {
        if !any(&active) {
            return Candidate::Empty;
        }
        match components(&p.row, &p.dst, &active, poll) {
            None => return Candidate::Stopped,
            Some(label) => {
                let mut keep = active.clone();
                let mut fail = vec![false; n];
                if !judge(fair, t, p, &active, &label, &mut keep, &mut fail, poll) {
                    return Candidate::Stopped;
                }
                let u = passed(&active, &label, &fail);
                if u < n {
                    return Candidate::Found(u, active, label);
                }
                active = keep;
            }
        }
        round += 1;
    }
    Candidate::Stuck
}

// ------------------------------------------------------------------- witness

/// The nodes and edges of a product path, each edge with its source.
struct Path {
    from: Vec<usize>,
    edge: Vec<usize>,
}

fn append_reversed(path: &mut Path, part: &Path) -> bool {
    let mut i = part.from.len();
    while i > 0 {
        if path.from.len() >= CAP {
            return false;
        }
        i -= 1;
        path.from.push(part.from[i]);
        path.edge.push(part.edge[i]);
    }
    true
}

/// Follow back pointers from `u` to a node without one. Edge numbers in `via`
/// are one higher. False if a limit is reached.
fn trail(via: &Vec<usize>, parent: &Vec<usize>, u: usize, part: &mut Path) -> bool {
    let mut v = u;
    while via[v] != 0 {
        if part.from.len() >= via.len() {
            return false;
        }
        part.from.push(parent[v]);
        part.edge.push(via[v] - 1);
        v = parent[v];
    }
    true
}

/// Breadth-first search inside a component.
struct Flood {
    via: Vec<usize>,
    parent: Vec<usize>,
    queue: Vec<usize>,
}

/// Scan the edges of `u`. Returns the number of an edge that meets the goal
/// plus one, or 0.
fn scan(
    fair: &Vec<Class>,
    t: &Tableau,
    p: &Product,
    goal: &Goal,
    active: &Vec<bool>,
    label: &Vec<usize>,
    from: usize,
    u: usize,
    b: &mut Flood,
) -> usize {
    let mut k = p.row[u];
    while k < p.row[u + 1] {
        if inside(p, active, label, u, k) {
            if meets(fair, t, p, goal, u, k) {
                return k + 1;
            }
            let w = p.dst[k];
            if w != from && b.via[w] == 0 {
                if b.queue.len() >= b.via.len() {
                    return 0;
                }
                b.via[w] = k + 1;
                b.parent[w] = u;
                b.queue.push(w);
            }
        }
        k += 1;
    }
    0
}

/// Extend a path from `from` by a shortest walk inside the component whose last
/// edge meets the goal. Returns where the path ends. If there is no such walk
/// the path is unchanged.
fn extend<P: Poll>(
    fair: &Vec<Class>,
    t: &Tableau,
    p: &Product,
    goal: &Goal,
    active: &Vec<bool>,
    label: &Vec<usize>,
    from: usize,
    path: &mut Path,
    poll: &mut P,
) -> Option<usize> {
    let n = active.len();
    let mut b = Flood {
        via: vec![0; n],
        parent: vec![0; n],
        queue: Vec::new(),
    };
    b.queue.push(from);
    let mut i = 0;
    while i < b.queue.len() {
        if !poll.poll() {
            return None;
        }
        let u = b.queue[i];
        let k = scan(fair, t, p, goal, active, label, from, u, &mut b);
        if k != 0 {
            let mut part = Path {
                from: Vec::new(),
                edge: Vec::new(),
            };
            part.from.push(u);
            part.edge.push(k - 1);
            if !trail(&b.via, &b.parent, u, &mut part) {
                return None;
            }
            if !append_reversed(path, &part) {
                return None;
            }
            return Some(p.dst[k - 1]);
        }
        i += 1;
    }
    Some(from)
}

fn already(fair: &Vec<Class>, t: &Tableau, p: &Product, goal: &Goal, path: &Path) -> bool {
    let mut i = 0;
    while i < path.edge.len() {
        if meets(fair, t, p, goal, path.from[i], path.edge[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// A closed walk from `start` that meets every goal its component can meet.
fn tour<P: Poll>(
    fair: &Vec<Class>,
    t: &Tableau,
    p: &Product,
    active: &Vec<bool>,
    label: &Vec<usize>,
    start: usize,
    poll: &mut P,
) -> Option<Path> {
    let mut path = Path {
        from: Vec::new(),
        edge: Vec::new(),
    };
    let mut at = start;
    let goals = 1 + fair.len() + t.eventual.len();
    let mut i = 0;
    while i < goals {
        let g = goal(fair, i);
        if relevant(t, &g) {
            if !already(fair, t, p, &g, &path) {
                match extend(fair, t, p, &g, active, label, at, &mut path, poll) {
                    None => return None,
                    Some(v) => at = v,
                }
            }
        }
        i += 1;
    }
    if at != start {
        match extend(
            fair,
            t,
            p,
            &Goal::Node(start),
            active,
            label,
            at,
            &mut path,
            poll,
        ) {
            None => return None,
            Some(_) => {}
        }
    }
    Some(path)
}

/// Forget the tableau. A step is a graph state and the position of its edge.
fn project(g: &Graph, p: &Product, path: &Path) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < path.edge.len() {
        let s = p.state[path.from[i]];
        let e = p.edge[path.edge[i]];
        out.push((s, e - g.row[s]));
        i += 1;
    }
    out
}

fn witness<P: Poll>(
    g: &Graph,
    fair: &Vec<Class>,
    t: &Tableau,
    p: &Product,
    active: &Vec<bool>,
    label: &Vec<usize>,
    u: usize,
    poll: &mut P,
) -> Option<Trace> {
    let mut part = Path {
        from: Vec::new(),
        edge: Vec::new(),
    };
    if !trail(&p.via, &p.parent, u, &mut part) {
        return None;
    }
    let mut prefix = Path {
        from: Vec::new(),
        edge: Vec::new(),
    };
    if !append_reversed(&mut prefix, &part) {
        return None;
    }
    match tour(fair, t, p, active, label, u, poll) {
        None => None,
        Some(cycle) => {
            let start = if prefix.from.len() > 0 {
                p.state[prefix.from[0]]
            } else {
                p.state[u]
            };
            Some(Trace {
                start,
                prefix: project(g, p, &prefix),
                cycle: project(g, p, &cycle),
            })
        }
    }
}

// -------------------------------------------------------------------- replay
//
// The trace is checked against the input tables. Nothing here depends on the
// tableau, the product or the search.

fn member(v: &Vec<usize>, x: usize) -> bool {
    let mut i = 0;
    while i < v.len() {
        if v[i] == x {
            return true;
        }
        i += 1;
    }
    false
}

/// Follow steps from state `at` and record their edges. Returns the state
/// reached, or None if a step does not exist or starts elsewhere.
fn follow(
    g: &Graph,
    at: usize,
    steps: &Vec<(usize, usize)>,
    word: &mut Vec<usize>,
) -> Option<usize> {
    let mut s = at;
    let mut i = 0;
    while i < steps.len() {
        let (t, k) = steps[i];
        if t != s || k >= g.row[s + 1] - g.row[s] || word.len() >= CAP {
            return None;
        }
        let e = g.row[s] + k;
        word.push(e);
        s = g.dst[e];
        i += 1;
    }
    Some(s)
}

/// The edges of the trace, or None unless it is a run through a nonempty cycle.
fn connected(g: &Graph, t: &Trace) -> Option<Vec<usize>> {
    if t.cycle.len() == 0 || !member(&g.roots, t.start) {
        return None;
    }
    let mut word = Vec::new();
    match follow(g, t.start, &t.prefix, &mut word) {
        None => None,
        Some(entry) => match follow(g, entry, &t.cycle, &mut word) {
            None => None,
            Some(end) => {
                if end == entry {
                    Some(word)
                } else {
                    None
                }
            }
        },
    }
}

fn taken_in(c: &Class, word: &Vec<usize>, from: usize) -> bool {
    let mut i = from;
    while i < word.len() {
        if c.taken[word[i]] {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether some state on the cycle has this enabledness.
fn enabled_in(c: &Class, cycle: &Vec<(usize, usize)>, value: bool) -> bool {
    let mut i = 0;
    while i < cycle.len() {
        if c.enabled[cycle[i].0] == value {
            return true;
        }
        i += 1;
    }
    false
}

fn fair_class(c: &Class, word: &Vec<usize>, from: usize, cycle: &Vec<(usize, usize)>) -> bool {
    if taken_in(c, word, from) {
        true
    } else if c.strong {
        !enabled_in(c, cycle, true)
    } else {
        enabled_in(c, cycle, false)
    }
}

fn fair_trace(
    fair: &Vec<Class>,
    word: &Vec<usize>,
    from: usize,
    cycle: &Vec<(usize, usize)>,
) -> bool {
    let mut j = 0;
    while j < fair.len() {
        if !fair_class(&fair[j], word, from, cycle) {
            return false;
        }
        j += 1;
    }
    true
}

fn atom_row(table: &Vec<bool>, word: &Vec<usize>) -> Vec<bool> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < word.len() {
        out.push(table[word[i]]);
        i += 1;
    }
    out
}

fn not_row(x: &Vec<bool>) -> Vec<bool> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < x.len() {
        out.push(!x[i]);
        i += 1;
    }
    out
}

fn and_row(x: &Vec<bool>, y: &Vec<bool>) -> Vec<bool> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < x.len() {
        out.push(x[i] && y[i]);
        i += 1;
    }
    out
}

fn or_row(x: &Vec<bool>, y: &Vec<bool>) -> Vec<bool> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < x.len() {
        out.push(x[i] || y[i]);
        i += 1;
    }
    out
}

fn next_row(x: &Vec<bool>, from: usize) -> Vec<bool> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < x.len() {
        if i + 1 < x.len() {
            out.push(x[i + 1]);
        } else {
            out.push(x[from]);
        }
        i += 1;
    }
    out
}

/// Evaluate until (or release if `greatest`) backwards over positions
/// `low..x.len()`, given its value after the last position.
fn sweep(
    x: &Vec<bool>,
    y: &Vec<bool>,
    greatest: bool,
    low: usize,
    last: bool,
    out: &mut Vec<bool>,
) -> bool {
    let mut value = last;
    let mut i = x.len();
    while i > low {
        i -= 1;
        value = if greatest {
            y[i] && (x[i] || value)
        } else {
            y[i] || (x[i] && value)
        };
        out[i] = value;
    }
    value
}

/// One pass over the cycle fixes the value at its entry. A second fills the row.
fn fixpoint_row(x: &Vec<bool>, y: &Vec<bool>, greatest: bool, from: usize) -> Vec<bool> {
    let mut out = vec![false; x.len()];
    let entry = sweep(x, y, greatest, from, greatest, &mut out);
    sweep(x, y, greatest, 0, entry, &mut out);
    out
}

fn node_row(
    f: &Formula,
    i: usize,
    word: &Vec<usize>,
    from: usize,
    truth: &Vec<Vec<bool>>,
) -> Vec<bool> {
    match &f.nodes[i] {
        Node::Const(v) => vec![*v; word.len()],
        Node::Atom(a) => atom_row(&f.atoms[*a], word),
        Node::Not(a) => not_row(&truth[*a]),
        Node::And(a, b) => and_row(&truth[*a], &truth[*b]),
        Node::Or(a, b) => or_row(&truth[*a], &truth[*b]),
        Node::Next(a) => next_row(&truth[*a], from),
        Node::Until(a, b) => fixpoint_row(&truth[*a], &truth[*b], false, from),
        Node::Release(a, b) => fixpoint_row(&truth[*a], &truth[*b], true, from),
    }
}

/// Truth of the formula at the start of a word that returns to position `from`.
fn holds(f: &Formula, word: &Vec<usize>, from: usize) -> bool {
    let mut truth: Vec<Vec<bool>> = Vec::new();
    let mut i = 0;
    while i < f.nodes.len() {
        let r = node_row(f, i, word, from, &truth);
        truth.push(r);
        i += 1;
    }
    truth[f.root][0]
}

/// Is the trace a fair run of the graph that violates the formula?
fn refutes(g: &Graph, fair: &Vec<Class>, f: &Formula, t: &Trace) -> bool {
    match connected(g, t) {
        None => false,
        Some(word) => {
            let from = t.prefix.len();
            if fair_trace(fair, &word, from, &t.cycle) {
                !holds(f, &word, from)
            } else {
                false
            }
        }
    }
}

// --------------------------------------------------------------------- check

enum Answer {
    Empty,
    Found(Trace),
    Stopped,
    Stuck,
}

/// Look for a fair run that violates the formula.
fn search<P: Poll>(
    g: &Graph,
    fair: &Vec<Class>,
    f: &Formula,
    lim: &Limits,
    poll: &mut P,
) -> Answer {
    let m = f.nodes.len();
    let mut set = vec![0; m];
    want(&mut set, f.root, false);
    let mut t = Tableau {
        plain: plain_nodes(&f.nodes),
        eventual: eventual_nodes(&f.nodes),
        sets: Vec::new(),
        ready: Vec::new(),
        leaves: Vec::new(),
    };
    t.sets.push(set);
    t.ready.push(false);
    t.leaves.push(Vec::new());
    let mut p = Product {
        state: Vec::new(),
        set: Vec::new(),
        via: Vec::new(),
        parent: Vec::new(),
        row: Vec::new(),
        dst: Vec::new(),
        edge: Vec::new(),
        leaf: Vec::new(),
        head: vec![0; g.row.len() - 1],
        link: Vec::new(),
    };
    p.row.push(0);
    if !explore(g, f, &mut t, &mut p, lim, poll) {
        return Answer::Stopped;
    }
    match accepting(fair, &t, &p, poll) {
        Candidate::Empty => Answer::Empty,
        Candidate::Stopped => Answer::Stopped,
        Candidate::Stuck => Answer::Stuck,
        Candidate::Found(u, active, label) => {
            match witness(g, fair, &t, &p, &active, &label, u, poll) {
                None => Answer::Stopped,
                Some(t) => Answer::Found(t),
            }
        }
    }
}

/// Whether every fair run satisfies the formula. Does not report infeasible
/// assumptions, under which every formula is verified.
pub fn refute<P: Poll>(
    g: &Graph,
    fair: &Vec<Class>,
    f: &Formula,
    lim: &Limits,
    poll: &mut P,
) -> Outcome {
    if !valid_graph(g) || !valid_classes(fair, g.row.len() - 1, g.dst.len()) {
        return Outcome::Invalid;
    }
    if !valid_formula(f, g.dst.len()) {
        return Outcome::Invalid;
    }
    match search(g, fair, f, lim, poll) {
        Answer::Empty => Outcome::Verified,
        Answer::Stopped => Outcome::Stopped,
        Answer::Stuck => Outcome::Internal,
        Answer::Found(t) => {
            if refutes(g, fair, f, &t) {
                Outcome::Violated(t)
            } else {
                Outcome::Internal
            }
        }
    }
}

/// Whether some run is fair. `Violated` gives one and `Infeasible` means there is none.
pub fn feasible<P: Poll>(g: &Graph, fair: &Vec<Class>, lim: &Limits, poll: &mut P) -> Outcome {
    let mut nodes = Vec::new();
    nodes.push(Node::Const(false));
    let f = Formula {
        nodes,
        root: 0,
        atoms: Vec::new(),
    };
    match refute(g, fair, &f, lim, poll) {
        Outcome::Verified => Outcome::Infeasible,
        other => other,
    }
}

/// Check a formula on all fair runs. Reports `Infeasible` if there are none.
pub fn check<P: Poll>(
    g: &Graph,
    fair: &Vec<Class>,
    f: &Formula,
    lim: &Limits,
    poll: &mut P,
) -> Outcome {
    if fair.len() > 0 {
        match feasible(g, fair, lim, poll) {
            Outcome::Violated(_) => refute(g, fair, f, lim, poll),
            other => other,
        }
    } else {
        refute(g, fair, f, lim, poll)
    }
}
