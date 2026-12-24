//! Resolve an audited query on the initial states. Missing fair paths
//! prevent success, but must never mask a failure at a different root.
pub enum Answer {
    Pass,
    Fail(usize),
    Missing,
}

pub fn decide(initial: &Vec<usize>, labels: &Vec<bool>, feasible: &Vec<bool>) -> Answer {
    let mut missing = false;
    let mut j = 0;
    while j < initial.len() {
        let s = initial[j];
        if !feasible[s] {
            missing = true;
        } else if !labels[s] {
            return Answer::Fail(s);
        }
        j += 1;
    }
    if missing {
        Answer::Missing
    } else {
        Answer::Pass
    }
}
