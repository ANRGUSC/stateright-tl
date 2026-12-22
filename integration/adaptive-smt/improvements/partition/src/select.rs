//! Online choice of the partition. Every arm is one mask in a forked process,
//! so SIGSTOP and SIGCONT pause it without losing work, even inside a query.
use crate::model::Model;
use crate::symbolic::Engine;
use std::time::{Duration, Instant};

const QUANTUM: Duration = Duration::from_millis(2);

struct Arm {
    mask: u32,
    share: f64,
    clock: f64,
    child: Option<(libc::pid_t, libc::c_int)>,
    dead: bool,
}
impl Arm {
    fn new(mask: u32, share: f64) -> Self {
        Arm { mask, share, clock: 0.0, child: None, dead: false }
    }
    /// Run for one time slice. Some(code) if the arm reached a verdict.
    fn slice(&mut self, m: &Model, time: Duration) -> Option<u8> {
        unsafe {
            if let Some((pid, _)) = self.child {
                libc::kill(pid, libc::SIGCONT);
            } else {
                let mut fd = [0; 2];
                assert_eq!(libc::pipe(fd.as_mut_ptr()), 0);
                let pid = libc::fork();
                assert!(pid >= 0);
                if pid == 0 {
                    libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL);
                    let code = crate::solve(m, self.mask, false);
                    libc::write(fd[1], (&code as *const u8).cast(), 1);
                    libc::_exit(0);
                }
                libc::close(fd[1]);
                self.child = Some((pid, fd[0]));
            }
            let (pid, fd) = self.child.unwrap();
            let mut p = libc::pollfd { fd, events: libc::POLLIN, revents: 0 };
            let wait = libc::timespec {
                tv_sec: time.as_secs() as i64,
                tv_nsec: time.subsec_nanos() as i64,
            };
            if libc::ppoll(&mut p, 1, &wait, std::ptr::null()) == 0 {
                libc::kill(pid, libc::SIGSTOP);
                return None;
            }
            // Readable, or closed without a verdict if the arm crashed.
            let mut code = 2u8;
            libc::read(fd, (&mut code as *mut u8).cast(), 1);
            self.kill();
            self.dead = true;
            (code < 2).then_some(code)
        }
    }
    fn kill(&mut self) {
        if let Some((pid, fd)) = self.child.take() {
            unsafe {
                libc::kill(pid, libc::SIGKILL);
                libc::waitpid(pid, std::ptr::null_mut(), 0);
                libc::close(fd);
            }
        }
    }
}

/// Serve the live arm whose clock would be least AFTER one more quantum, where
/// clock = time used / share. So whenever arm k has not finished after using t,
/// no arm j has used more than share_j * (t + quantum) / share_k. Summing over
/// all arms gives the bound in the README.
fn dovetail(m: &Model, mut arms: Vec<Arm>) -> Option<(u32, u8)> {
    let mut won = None;
    let due = |a: &Arm| a.clock + QUANTUM.as_secs_f64() / a.share;
    while won.is_none() {
        let live = arms.iter_mut().filter(|a| !a.dead);
        let Some(arm) = live.min_by(|a, b| due(a).total_cmp(&due(b))) else { break };
        let t = Instant::now();
        won = arm.slice(m, QUANTUM).map(|code| (arm.mask, code));
        arm.clock += t.elapsed().as_secs_f64() / arm.share;
    }
    arms.iter_mut().for_each(Arm::kill);
    won
}
/// Restart every arm from scratch with budgets 4, 8, 16, ... ms.
fn doubling(m: &Model, masks: &[u32]) -> Option<(u32, u8)> {
    let mut dead = vec![false; masks.len()];
    let mut budget = Duration::from_millis(4);
    while dead.contains(&false) {
        for (k, &mask) in masks.iter().enumerate().filter(|x| !dead[x.0]).collect::<Vec<_>>() {
            let mut arm = Arm::new(mask, 1.0);
            let r = arm.slice(m, budget);
            arm.kill();
            dead[k] = arm.dead;
            if let Some(code) = r {
                return Some((mask, code));
            }
        }
        budget *= 2;
    }
    None
}

pub fn select(m: &Model, strategy: &str) -> u8 {
    // Fully explicit first, a fixed order chosen without looking at results.
    let all: Vec<u32> = (0..=m.full()).rev().collect();
    let guess = || Engine::new(m, 0).heuristic();
    let each = |masks: &[u32]| masks.iter().map(|&k| Arm::new(k, 1.0)).collect();
    let won = match strategy {
        "static" => dovetail(m, each(&[guess()])),
        "extremes" => dovetail(m, each(&[m.full(), 0])),
        "dovetail" => dovetail(m, each(&all)),
        "doubling" => doubling(m, &all),
        // A quarter each to the guess and both extremes, a quarter to all.
        "prior" => {
            let g = guess();
            let quarter = |b: bool| 0.25 * b as u32 as f64;
            let share = |k: u32| {
                quarter(k == g) + quarter(k == m.full()) + quarter(k == 0) + 0.25 / all.len() as f64
            };
            dovetail(m, all.iter().map(|&k| Arm::new(k, share(k))).collect())
        }
        _ => panic!("unknown strategy"),
    };
    match won {
        Some((mask, code)) => {
            println!("{} mask={mask}", ["SAFE", "VIOLATION"][code as usize]);
            code
        }
        None => {
            println!("UNKNOWN");
            2
        }
    }
}
