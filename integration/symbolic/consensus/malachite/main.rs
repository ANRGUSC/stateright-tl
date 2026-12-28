//! Native graph exporter for the existing Malachite driver model.
#[path = "../export.rs"]
mod export;
#[path = "../../direct/lazy.rs"]
mod lazy;

use malachite_tl::model::{NIL, State, Tendermint, config, props};
use std::path::Path;

fn violated(m: &Tendermint, s: &State) -> bool {
    !props::agreement(s)
        || !props::valid_decisions(m, s)
        || !props::no_fault(s)
        || !props::no_honest_equivocation(m, s)
        || s.nodes.iter().any(|n| {
            // Last vote tuple is (round, value), while the lock stores (value, round).
            // A later lock can supersede the witness of an earlier precommit.
            n.snap.last[1].is_some_and(|(r, v)| {
                v != NIL
                    && !n
                        .snap
                        .locked
                        .is_some_and(|(w, l)| l > r || (l == r && v == w))
            })
        })
}

fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.len() < 2 {
        return Err("usage: mal-clean PATH DEPTH [key=value ...]".into());
    }
    let m = Tendermint::new(config(&args[2..]));
    let k = args[1].parse().map_err(|_| "invalid depth")?;
    if std::env::var_os("SRTL_LAZY").is_some() {
        return lazy::check(&m, k, 100_000, |s| violated(&m, s));
    }
    let max_round = std::cell::Cell::new(0u8);
    export::write(&m, k, 100_000, Path::new(&args[0]), |s| {
        for n in &s.nodes {
            max_round.set(max_round.get().max(n.snap.round));
        }
        violated(&m, s)
    })?;
    eprintln!("Maximum honest round reached: {}", max_round.get());
    Ok(())
}
