//! Checked refinement gate for the shared CTL* product. Keep this in the
//! extractable subset. Every vertex must appear in both rows.
pub fn agrees(shared: &Vec<bool>, reference: &Vec<bool>, states: usize) -> bool {
    if shared.len() != states || reference.len() != states {
        return false;
    }
    let mut i = 0;
    while i < shared.len() {
        if shared[i] != reference[i] {
            return false;
        }
        i += 1;
    }
    true
}
