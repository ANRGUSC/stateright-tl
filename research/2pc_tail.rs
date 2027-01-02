fn main() {
    let args: Vec<_> = std::env::args().collect();
    let n: usize = args[1].parse().unwrap();
    let model = TwoPhaseSys { rms: 0..n };
    let props = properties();
    let spec = Specification::new(&props);
    let start = std::time::Instant::now();
    let r = stateright::BfsChecker::default()
        .threads(1)
        .check(&model, &spec);
    let elapsed = start.elapsed().as_nanos();
    r.assert_properties();
    let paths = ["abort agreement", "commit agreement"].map(|name| {
        let path = r.assert_any_discovery(name);
        let mut state = model.init_states().pop().unwrap();
        for a in path.actions() {
            state = model.next_state(&state, a).unwrap();
        }
        assert_eq!(&state, path.last_state());
        path.actions().count()
    });
    println!(
        "{} {} {} {} {} {}",
        elapsed,
        r.unique_state_count(),
        r.state_count(),
        r.max_depth(),
        paths[0],
        paths[1]
    );
}
