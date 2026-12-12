use super::*;
use std::fmt::Debug;
impl<M: Model> Graph<'_, M> {
    /// Validate graph indices, starting point, adjacency and cycle closure.
    pub fn connected(&self, t: &Trace) -> bool {
        if !self.roots.contains(&t.start) {
            return false;
        }
        let mut i = t.start;
        for part in [&t.prefix, &t.cycle] {
            let entry = i;
            for &(s, k) in part {
                if i != s {
                    return false;
                }
                let Some(e) = self.out[s].get(k) else {
                    return false;
                };
                i = e.to;
            }
            if std::ptr::eq(part, &t.cycle) && entry != i {
                return false;
            }
        }
        true
    }
}
impl<M: Model> Graph<'_, M>
where
    M::State: Eq,
    M::Action: Clone + PartialEq,
{
    /// Re-enumerate actions on the underlying Rust model, including terminal checks.
    pub fn replay(&self, t: &Trace) -> bool {
        if !self.connected(t) || !self.model.init_states().contains(&self.states[t.start]) {
            return false;
        }
        for &(s, k) in t.prefix.iter().chain(&t.cycle) {
            let state = &self.states[s];
            let e = &self.out[s][k];
            let mut actions = vec![];
            self.model.actions(state, &mut actions);
            if let Some(i) = e.index {
                if actions.get(i) != e.action.as_ref()
                    || self.model.next_state(state, actions[i].clone()).as_ref()
                        != Some(&self.states[e.to])
                {
                    return false;
                }
            } else if e.to != s
                || (self.mode == Mode::Terminal
                    && actions
                        .into_iter()
                        .any(|a| self.model.next_state(state, a).is_some()))
            {
                return false;
            }
        }
        true
    }
}
impl<M: Model> Graph<'_, M>
where
    M::State: Debug,
    M::Action: Debug,
{
    /// Versioned display record for the Explorer import control.
    pub fn trace_json(&self, t: &Trace) -> Option<serde_json::Value> {
        if !self.connected(t) {
            return None;
        }
        let render = |h: &[Hop]| {
            h.iter()
                .map(|&(s, k)| {
                    let e = &self.out[s][k];
                    let label = e
                        .action
                        .as_ref()
                        .map(|a| self.model.format_action(a))
                        .unwrap_or_else(|| "stutter".into());
                    format!("#{s} --{label}--> #{} {:?}", e.to, self.states[e.to])
                })
                .collect::<Vec<_>>()
        };
        Some(
            serde_json::json!({"schema":"stateright.trace/1","mode":self.mode,"trace":t,"start":format!("#{} {:?}",t.start,self.states[t.start]),"prefix":render(&t.prefix),"cycle":render(&t.cycle)}),
        )
    }
    pub fn display(&self, t: &Trace) -> Option<String> {
        let j = self.trace_json(t)?;
        let mut lines = vec![j["start"].as_str()?.to_owned()];
        for part in ["prefix", "cycle"] {
            if part == "cycle" && !t.cycle.is_empty() {
                lines.push("Repeat forever".to_owned())
            }
            for line in j[part].as_array()? {
                lines.push(line.as_str()?.to_owned())
            }
        }
        Some(lines.join("\n"))
    }
}
