fn compare_graph<M: stateright::Model<State: 'static, Action: 'static>>(
    g: &stateright::temporal::Graph<'_, M>,
    p: fn(&M::State) -> bool, q: fn(&M::State) -> bool,
    taken: impl Fn(&M::State, &M::Action) -> bool + Clone + 'static,
) {
    use stateright::temporal::{Fairness, Formula, Verdict};
    use std::io::Write;
    let mut out = std::io::BufWriter::new(std::fs::File::create(
        std::env::var_os("GRAPH").unwrap()).unwrap());
    writeln!(out, "{}", g.initial().iter().map(usize::to_string)
        .collect::<Vec<_>>().join(" ")).unwrap();
    for (i, s) in g.states().iter().enumerate() {
        write!(out, "{}", p(s) as usize + 2 * q(s) as usize).unwrap();
        for edge in g.edges(i) {
            let hit = edge.action.as_ref().is_some_and(|a| taken(s, a));
            write!(out, " {}", 2 * edge.to + hit as usize).unwrap();
        }
        writeln!(out).unwrap();
    }
    out.flush().unwrap();
    let weak = taken.clone();
    let fs = [
        vec![],
        vec![Fairness::weak("step", move |s, a, _| weak(s, a))],
        vec![Fairness::strong("step", move |s, a, _| taken(s, a))],
    ];
    let p = Formula::state("p", p);
    let q = Formula::state("q", q);
    let props = [
        p.clone().eventually(), p.clone().always(),
        q.clone().eventually().always(), q.clone().always().eventually(),
        q.clone().implies(p.clone().eventually()).always(),
        q.clone().until(p.clone()), q.clone().next(),
        p.clone().implies(p.clone().next()).always(), p.and(q).eventually(),
    ];
    for (i, prop) in props.iter().enumerate() {
        for (j, assumptions) in fs.iter().enumerate() {
            let start = std::time::Instant::now();
            let verdict = g.check(prop, assumptions);
            let ns = start.elapsed().as_nanos();
            let answer = match verdict {
                Verdict::Verified => "V",
                Verdict::Violated(_) => "X",
                other => panic!("incomplete: {other:?}"),
            };
            println!("CASE,{},{i},{j},{answer},{ns}", g.states().len());
        }
    }
}
