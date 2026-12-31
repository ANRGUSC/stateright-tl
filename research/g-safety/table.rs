struct Table {
    labels: Vec<bool>,
    rows: Vec<Vec<usize>>,
}

impl Model for Table {
    type State = usize;
    type Action = usize;
    fn init_states(&self) -> Vec<usize> { vec![0] }
    fn actions(&self, s: &usize, out: &mut Vec<usize>) {
        out.extend(0..self.rows[*s].len());
    }
    fn next_state(&self, s: &usize, a: usize) -> Option<usize> {
        self.rows[*s].get(a).copied()
    }
}

fn input() -> Table {
    use std::io::{self, Read};
    let mut text = String::new();
    io::stdin().read_to_string(&mut text).unwrap();
    let mut ints = text.split_whitespace().map(|x| x.parse::<usize>().unwrap());
    let n = ints.next().unwrap();
    let mut m = Table { labels: Vec::new(), rows: Vec::new() };
    for _ in 0..n {
        m.labels.push(ints.next().unwrap() == 1);
        let k = ints.next().unwrap();
        m.rows.push(ints.by_ref().take(k).collect());
    }
    assert!(ints.next().is_none());
    m
}
