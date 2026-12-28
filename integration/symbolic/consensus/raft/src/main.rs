#[path = "../../export.rs"]
mod export;
#[path = "../../../direct/lazy.rs"]
mod lazy;
#[allow(unused_imports, dead_code, clippy::all)]
mod original {
    include!(concat!(env!("OUT_DIR"), "/raft_model.rs"));
    pub(super) fn checks() -> [Property<'static, <RaftModel as Model>::State>; 4] {
        properties()
    }
}
use original::{RaftActor, RaftModelCfg, Role};
use stateright::{
    Model,
    actor::{ActorModel, Network},
};
use std::{cell::Cell, path::Path, sync::Arc};

type Native = ActorModel<RaftActor, RaftModelCfg>;
struct Adapter {
    model: Native,
    fault: bool,
}

impl Adapter {
    fn new(nodes: usize, fault: bool) -> Self {
        Adapter {
            model: RaftModelCfg {
                server_count: nodes,
                network: Network::new_unordered_nonduplicating([]),
            }
            .into_model(),
            fault,
        }
    }
}
impl Model for Adapter {
    type State = <Native as Model>::State;
    type Action = <Native as Model>::Action;
    fn init_states(&self) -> Vec<Self::State> {
        self.model.init_states()
    }
    fn actions(&self, state: &Self::State, out: &mut Vec<Self::Action>) {
        self.model.actions(state, out)
    }
    fn next_state(&self, state: &Self::State, action: Self::Action) -> Option<Self::State> {
        let mut after = self.model.next_state(state, action)?;
        if self.fault {
            // Negative control: a self-vote is sufficient for election.
            for node in &mut after.actor_states {
                if node.current_role == Role::Candidate && node.votes_received.contains(&node.id) {
                    Arc::make_mut(node).current_role = Role::Leader;
                }
            }
        }
        Some(after)
    }
    fn within_boundary(&self, state: &Self::State) -> bool {
        Model::within_boundary(&self.model, state)
    }
}

fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args().collect();
    if args.len() != 6 || !matches!(args[3].as_str(), "normal" | "fault") {
        return Err("expected NODES DEPTH normal|fault LIMIT OUTPUT".into());
    }
    let num = |i: usize| {
        args[i]
            .parse::<usize>()
            .map_err(|_| format!("invalid argument {i}"))
    };
    let nodes = num(1)?;
    if nodes < 2 {
        return Err("need two or more servers".into());
    }
    let model = Adapter::new(nodes, args[3] == "fault");
    let checks = original::checks();
    assert_eq!(checks[2].name, "Election Safety");
    assert_eq!(checks[3].name, "State Machine Safety");
    if std::env::var_os("SRTL_LAZY").is_some() {
        return lazy::check(&model, num(2)?, num(4)?, |s| {
            !(checks[2].condition)(s) || !(checks[3].condition)(s)
        });
    }
    let leader = Cell::new(false);
    let commit = Cell::new(false);
    let election_bad = Cell::new(false);
    let delivery_bad = Cell::new(false);
    export::write(&model, num(2)?, num(4)?, Path::new(&args[5]), |s| {
        let election = !(checks[2].condition)(s);
        let delivery = !(checks[3].condition)(s);
        leader.set(leader.get() || (checks[0].condition)(s));
        commit.set(commit.get() || (checks[1].condition)(s));
        election_bad.set(election_bad.get() || election);
        delivery_bad.set(delivery_bad.get() || delivery);
        election || delivery
    })?;
    eprintln!(
        "leader={} commit={} election_bad={} delivery_bad={}",
        leader.get(),
        commit.get(),
        election_bad.get(),
        delivery_bad.get()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn two_self_votes_break_election_safety_only_in_control() {
        for fault in [false, true] {
            let model = Adapter::new(3, fault);
            let start = model.init_states().pop().unwrap();
            let safe = original::checks()[2].condition;
            let successors = model.next_states(&start);
            assert!(successors.iter().all(safe));
            assert_eq!(
                successors
                    .iter()
                    .any(|s| model.next_states(s).iter().any(|t| !safe(t))),
                fault
            );
        }
    }
}

#[test]
fn six_steps_can_commit_without_a_safety_violation() {
    let model = Adapter::new(2, false);
    let dir = std::env::temp_dir().join(format!("srtl-raft-test-{}.json", std::process::id()));
    let checks = original::checks();
    let commits = Cell::new(false);
    export::write(&model, 6, 20000, &dir, |s| {
        commits.set(commits.get() || (checks[1].condition)(s));
        !(checks[2].condition)(s) || !(checks[3].condition)(s)
    })
    .unwrap();
    let graph: serde_json::Value = serde_json::from_slice(&std::fs::read(&dir).unwrap()).unwrap();
    std::fs::remove_file(dir).unwrap();
    assert!(commits.get());
    assert_eq!(graph["native"], serde_json::json!([]));
}
