pub fn step(s: [u64; 4], input: u64) -> [u64; 4] {
    let mutant = 0u64;
    let c = input % 2;
    let event = input / 2;
    let p = if c == 0 { s[0] } else { s[1] };
    // An empty log cannot win a vote after the voter has appended.
    let fresh = s[0] < 7 && s[1] < 7;
    let grant = fresh && (s[2] == 0 || s[2] == c + 1 || mutant == 1);
    let reply = if grant { 2 } else { 3 };
    let result = if p == 2 { 5 } else { 4 };
    let later = if p >= 5 && p < 10 && event + 2 == p {
        p + 1
    } else {
        p
    };
    let vote = if (p == 2 || p == 3) && event == 2 {
        result
    } else {
        later
    };
    let request = if p == 1 && event == 1 { reply } else { vote };
    let timeout = if p == 0 && event == 0 { 1 } else { request };
    let next = if s[3] == 0 { timeout } else { p };
    let a = if c == 0 { next } else { s[0] };
    let b = if c == 1 { next } else { s[1] };
    let voted = if p == 1 && next == 2 { c + 1 } else { s[2] };
    let bad = if a >= 5 && b >= 5 { 1 } else { 0 };
    [a, b, voted, bad]
}
