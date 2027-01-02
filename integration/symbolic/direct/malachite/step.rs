// Three honest validators and silent v3. Receive at most one message per input.
// Stages 0..5 count proposal, two peer prevotes and two peer precommits.
pub fn step(s: [u64; 12], input: u64) -> [u64; 12] {
    let mutant = 0u64;
    let start = s[3] == 0;
    let value = if start { input % 2 + 1 } else { s[3] };
    let proposals = s[0] > 0 && s[1] > 0 && s[2] > 0;
    let prevotes = s[0] >= 3 && s[1] >= 3 && s[2] >= 3;
    let stop = if prevotes {
        5
    } else {
        if proposals {
            3
        } else {
            1
        }
    };
    let a = if start || (input == 0 && s[0] < stop) {
        s[0] + 1
    } else {
        s[0]
    };
    let b = if !start && input == 1 && s[1] < stop {
        s[1] + 1
    } else {
        s[1]
    };
    let c = if !start && input == 2 && s[2] < stop {
        s[2] + 1
    } else {
        s[2]
    };
    let x = if a >= 3 && mutant == 0 { value } else { 0 };
    let y = if b >= 3 && mutant == 0 { value } else { 0 };
    let z = if c >= 3 && mutant == 0 { value } else { 0 };
    let d = if a == 5 { value } else { 0 };
    let e = if b == 5 { value } else { 0 };
    let f = if c == 5 { value } else { 0 };
    let unlocked = (a >= 3 && x != value) || (b >= 3 && y != value) || (c >= 3 && z != value);
    let conflict = (d != 0 && e != 0 && d != e)
        || (d != 0 && f != 0 && d != f)
        || (e != 0 && f != 0 && e != f);
    let bad = if unlocked || conflict { 1 } else { 0 };
    let all_voted = if a >= 3 && b >= 3 && c >= 3 { 1 } else { 0 };
    [a, b, c, value, all_voted, x, y, z, d, e, f, bad]
}
