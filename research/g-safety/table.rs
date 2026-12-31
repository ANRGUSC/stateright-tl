struct Table {
    labels: Vec<bool>,
    rows: Vec<Vec<usize>>,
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
