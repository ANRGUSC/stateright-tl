//! BFS on one thread, Z3 on another, first conclusive verdict wins.
use crate::bfs::{bfs, Control, Verdict};
use crate::models::Proto;
use crate::smt::{smt, Encoding, Gate};
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::sync::{mpsc, Arc};
use std::time::{Duration, Instant};

pub struct Outcome {
    pub verdict: Verdict,
    pub winner: &'static str,
    /// From the start to the first conclusive verdict.
    pub decided: Duration,
    /// From that verdict until the losing engine had stopped.
    pub drain: Duration,
}
fn conclusive(v: &Verdict) -> bool {
    !matches!(v, Verdict::Unknown(_))
}

/// Releases the other two threads if the SMT engine panics. Otherwise the watcher
/// would interrupt forever and the panic would show up as a hang.
struct OnPanic<'a>(&'a AtomicBool, &'a AtomicBool);
impl Drop for OnPanic<'_> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            self.0.store(true, Relaxed);
            self.1.store(true, Relaxed);
        }
    }
}

pub fn race<const N: usize, P: Proto<N>>(
    p: &P,
    depth: usize,
    e: Encoding,
    head_start: Duration,
    timeout_ms: u32,
) -> Outcome {
    let start = Instant::now();
    let control = Arc::new(Control::default());
    std::thread::scope(|scope| {
        let (send, recv) = mpsc::channel();
        let shared = control.clone();
        scope.spawn(move || {
            let v = bfs(p, Some(depth), &shared);
            let _ = send.send((v, start.elapsed()));
        });
        if !head_start.is_zero() {
            if let Ok((verdict, decided)) = recv.recv_timeout(head_start) {
                return Outcome {
                    verdict,
                    winner: "bfs",
                    decided,
                    drain: start.elapsed() - decided,
                };
            }
        }
        let gate = Gate::default();
        let (stop, done) = (AtomicBool::new(false), AtomicBool::new(false));
        let ctx = z3::Context::thread_local();
        let (b, s) = std::thread::scope(|inner| {
            let handle = ctx.handle();
            let (gate, stop, done) = (&gate, &stop, &done);
            let watcher = inner.spawn(move || {
                let result = recv.recv().expect("BFS thread panicked");
                if conclusive(&result.0) {
                    stop.store(true, Relaxed);
                    // Repeat: an interrupt that lands before a check starts may be lost.
                    while !done.load(Relaxed) {
                        gate.interrupt(&handle);
                        std::thread::sleep(Duration::from_micros(200));
                    }
                }
                result
            });
            let _release = OnPanic(done, &control.cancel);
            let (v, _) = smt(p, depth, e, timeout_ms, gate, &|| stop.load(Relaxed));
            let at = start.elapsed();
            done.store(true, Relaxed);
            if conclusive(&v) {
                control.cancel.store(true, Relaxed);
            }
            (watcher.join().unwrap(), (v, at))
        });
        let end = start.elapsed();
        if conclusive(&b.0) && conclusive(&s.0) {
            let safe = |v: &Verdict| matches!(v, Verdict::Safe { .. });
            assert_eq!(safe(&b.0), safe(&s.0), "engines disagree");
        }
        let bfs_wins = conclusive(&b.0) && (!conclusive(&s.0) || b.1 <= s.1);
        let (winner, (verdict, decided)) = if bfs_wins { ("bfs", b) } else { ("smt", s) };
        Outcome {
            verdict,
            winner,
            decided,
            drain: end - decided,
        }
    })
}
