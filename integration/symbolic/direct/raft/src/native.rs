// Native differential oracle. All events here must be present in Model::actions.
#[allow(unused_imports, dead_code, clippy::all)]
mod raft {
    include!(concat!(env!("OUT_DIR"), "/raft_model.rs"));
    pub(super) fn safe(s: &<RaftModel as Model>::State) -> bool {
        let checks = properties();
        (checks[2].condition)(s) && (checks[3].condition)(s)
    }
}
use raft::{RaftActor, RaftMessage as Msg, RaftModelCfg, RaftTimer as Timer, Role};
use stateright::{
    Model,
    actor::{ActorModel, ActorModelAction as Act, Network},
};
use std::sync::Arc;

type Native = ActorModel<RaftActor, RaftModelCfg>;
type State = <Native as Model>::State;
type Action = <Native as Model>::Action;

fn select(action: &Action, c: usize) -> Option<u64> {
    match action {
        Act::Timeout(id, Timer::ElectionTimeout) if usize::from(*id) == c => Some(0),
        Act::Timeout(id, Timer::ReplicationTimeout) if usize::from(*id) == c => Some(6),
        Act::Deliver { src, dst, msg } => match (usize::from(*src), usize::from(*dst), msg) {
            (id, 2, Msg::VoteRequest(_)) if id == c => Some(1),
            (2, id, Msg::VoteResponse(_)) if id == c => Some(2),
            (id, to, Msg::Broadcast(_)) if id == c && to == c => Some(3),
            (id, 2, Msg::LogRequest(a)) if id == c && !a.suffix.is_empty() => Some(4),
            (2, id, Msg::LogResponse(a)) if id == c && a.ack == 1 => Some(5),
            (id, 2, Msg::LogRequest(a)) if id == c && a.leader_commit == 1 => Some(7),
            _ => None,
        },
        _ => None,
    }
}

fn model() -> Native {
    RaftModelCfg {
        server_count: 3,
        network: Network::new_unordered_nonduplicating([]),
    }
    .into_model()
}

fn project(s: &State, actions: &[Action]) -> [u64; 4] {
    let voter = &s.actor_states[2];
    let phase = |c: usize| {
        let candidate = &s.actor_states[c];
        let pending = |ev: u64| actions.iter().find(|a| select(a, c) == Some(ev));
        if candidate.current_term == 0 {
            return 0;
        }
        if candidate.current_role == Role::Candidate {
            if pending(1).is_some() {
                return 1;
            }
            if let Some(Act::Deliver {
                msg: Msg::VoteResponse(v),
                ..
            }) = pending(2)
            {
                return if v.granted { 2 } else { 3 };
            }
            return 4;
        }
        assert_eq!(candidate.current_role, Role::Leader);
        if candidate.log.is_empty() {
            return 5;
        }
        if voter.log.is_empty() {
            return 6;
        }
        if candidate.commit_length == 0 {
            return 7;
        }
        if voter.commit_length != 0 {
            return 10;
        }
        if pending(7).is_some() {
            return 9;
        }
        8
    };
    [
        phase(0),
        phase(1),
        voter.voted_for.map_or(0, |id| id as u64 + 1),
        u64::from(!raft::safe(s)),
    ]
}
fn actions(m: &Native, s: &State) -> Vec<Action> {
    let mut a = vec![];
    m.actions(s, &mut a);
    a
}
fn apply(m: &Native, s: &State, input: u64, fault: bool) -> Option<State> {
    let c = (input % 2) as usize;
    let a = actions(m, s);
    let p = project(s, &a);
    let event = match p[c] {
        0 => 0,
        1 => 1,
        2 | 3 => 2,
        5 => 3,
        6 => 4,
        7 => 5,
        8 => 6,
        9 => 7,
        _ => return None,
    };
    if event != input / 2 || p[3] != 0 {
        return None;
    }
    let action = a
        .into_iter()
        .find(|a| select(a, c) == Some(event))
        .expect("required native event missing");
    let mut state = s.clone();
    if fault && event == 1 && state.actor_states[2].log.is_empty() {
        Arc::make_mut(&mut state.actor_states[2]).voted_for = None;
    }
    Some(m.next_state(&state, action).expect("native event refused"))
}
