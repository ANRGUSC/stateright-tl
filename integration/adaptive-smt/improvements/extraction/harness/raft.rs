// Closes raft-rs Progress over the messages a leader handles for one follower.
// Native Stateright and the lowering both consume this file.

// Stub: Inflights without its ring buffer. Progress only observes full() and may
// panic in add(). Upstream indexes are strictly increasing, so free_first_one frees
// one slot. Upstream set_cap and free_to are not modelled (see run.py, stub test).
struct Inflights {
    count: usize,
    cap: usize,
}

impl Inflights {
    pub fn new(cap: usize) -> Inflights {
        Inflights { count: 0, cap }
    }
    pub fn full(&self) -> bool {
        self.count == self.cap
    }
    pub fn add(&mut self, _inflight: u64) {
        if self.full() {
            panic!("cannot add into a full inflights")
        }
        self.count += 1;
    }
    pub fn free_first_one(&mut self) {
        if self.count > 0 {
            self.count -= 1;
        }
    }
    pub fn reset(&mut self) {
        self.count = 0;
    }
}

struct Sys {
    p: Progress,
    bad: bool,
}

impl Sys {
    fn init() -> Self {
        Sys {
            p: Progress::new(1, 2),
            bad: false,
        }
    }

    // Returns false when raft.rs would not make this call in this state.
    fn step(&mut self, kind: u8, x: u64, y: u64) -> bool {
        let matched = self.p.matched;
        let committed = self.p.committed_index;
        match kind {
            // handle_append_response, accepted at index x
            0 => {
                self.p.recent_active = true;
                self.p.update_committed(x);
                let advanced = self.p.maybe_update(x);
                if advanced {
                    match self.p.state {
                        ProgressState::Probe => self.p.become_replicate(),
                        ProgressState::Snapshot => {
                            if self.p.is_snapshot_caught_up() {
                                self.p.become_probe();
                            }
                        }
                        // Upstream frees acknowledged slots here. Keeping them only pauses earlier.
                        ProgressState::Replicate => {}
                    }
                }
                self.bad = self.p.matched < x || advanced != (matched < x);
            }
            // handle_append_response, rejected at index x with probe hint y
            1 => {
                self.p.recent_active = true;
                if self.p.maybe_decr_to(x, y, INVALID_INDEX)
                    && self.p.state == ProgressState::Replicate
                {
                    self.p.become_probe();
                }
            }
            // the same message requesting a snapshot at index y
            2 => {
                if y == INVALID_INDEX {
                    return false;
                }
                self.p.recent_active = true;
                if self.p.maybe_decr_to(x, 0, y) && self.p.state == ProgressState::Replicate {
                    self.p.become_probe();
                }
            }
            // maybe_send_append, entries next_idx..=x
            3 => {
                if self.p.is_paused()
                    || self.p.pending_request_snapshot != INVALID_INDEX
                    || x < self.p.next_idx
                {
                    return false;
                }
                self.p.update_state(x);
            }
            // maybe_send_append falling back to a snapshot at index x
            4 => {
                if self.p.is_paused() || !self.p.recent_active || x == 0 {
                    return false;
                }
                self.p.become_snapshot(x);
            }
            // handle_heartbeat_response with commit index x
            5 => {
                self.p.update_committed(x);
                self.p.recent_active = true;
                self.p.resume();
                if self.p.state == ProgressState::Replicate && self.p.ins.full() {
                    self.p.ins.free_first_one();
                }
            }
            // handle_snapshot_status, success or failure
            6 => {
                if self.p.state != ProgressState::Snapshot || x > 1 {
                    return false;
                }
                if x == 1 {
                    self.p.snapshot_failure();
                }
                self.p.become_probe();
                self.p.pause();
                self.p.pending_request_snapshot = INVALID_INDEX;
            }
            // handle_unreachable
            7 => {
                if self.p.state != ProgressState::Replicate {
                    return false;
                }
                self.p.become_probe();
            }
            // new term: reset with last_index + 1
            _ => {
                if x == 0 {
                    return false;
                }
                self.p.reset(x);
                return true;
            }
        }
        // Acknowledged and committed indexes never move backwards within a term.
        self.bad = self.bad || self.p.matched < matched || self.p.committed_index < committed;
        true
    }

    fn safe(&self) -> bool {
        !self.bad
            && self.p.matched < self.p.next_idx
            && (self.p.pending_snapshot == 0 || self.p.state == ProgressState::Snapshot)
            && (!self.p.paused || self.p.state == ProgressState::Probe)
            && (self.p.ins.count == 0 || self.p.state == ProgressState::Replicate)
    }

    // Candidate strengthening for induction. It is checked, never assumed.
    fn inv(&self, bound: u64) -> bool {
        self.p.matched < bound
            && self.p.next_idx <= bound
            && self.p.pending_snapshot < bound
            && self.p.ins.count <= self.p.ins.cap
            && self.p.ins.cap == 2
    }
}
