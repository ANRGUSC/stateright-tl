// A Raft leader in one term with up to four followers. Compiled natively and lowered to Z3 from this
// one text, after the upstream Progress and the Inflights stub of ../extraction. See README.md.

struct Peer {
    p: Progress,
    // The whole network and the follower: the highest index the follower has stored. Stored entries
    // stay stored, so every acknowledgement ever sent carries an index of at most this.
    have: u64,
}

impl Peer {
    // Raft::reset in become_leader. The follower already stores a prefix of the leader's log.
    pub fn init(last: u64, have: u64) -> Peer {
        Peer {
            p: Progress::new(last + 1, 2),
            have,
        }
    }

    // 0: disabled. 1: done. 2: done, and raft.rs calls maybe_commit next.
    pub fn step(&mut self, kind: u8, x: u64, y: u64, last: u64, committed: u64) -> u8 {
        if x > last || (y != 0 && kind != 1 && kind != 2) {
            return 0;
        }
        match kind {
            // An append or snapshot arrives and the follower now stores everything up to x.
            0 => {
                if x <= self.have {
                    return 0;
                }
                self.have = x;
            }
            // handle_append_response, accepted at x. free_to drops y of the inflight slots.
            1 => {
                if x > self.have
                    || (y != 0
                        && (self.p.state != ProgressState::Replicate
                            || x <= self.p.matched
                            || y > self.p.ins.count as u64))
                {
                    return 0;
                }
                self.p.recent_active = true;
                self.p.update_committed(0);
                if !self.p.maybe_update(x) {
                    return 1;
                }
                match self.p.state {
                    ProgressState::Probe => self.p.become_replicate(),
                    ProgressState::Snapshot => {
                        if self.p.is_snapshot_caught_up() {
                            self.p.become_probe();
                        }
                    }
                    ProgressState::Replicate => {
                        if y > 0 {
                            self.p.ins.free_first_one();
                        }
                        if y > 1 {
                            self.p.ins.free_first_one();
                        }
                    }
                }
                return 2;
            }
            // handle_append_response, an append after x was refused with hint y. The hint may exceed
            // `have`, since a follower can hold a divergent tail. A hint of x acts like x - 1.
            2 => {
                if y >= x {
                    return 0;
                }
                self.p.recent_active = true;
                self.p.update_committed(0);
                if self.p.maybe_decr_to(x, y, INVALID_INDEX)
                    && self.p.state == ProgressState::Replicate
                {
                    self.p.become_probe();
                }
            }
            // maybe_send_append, entries next_idx..=x
            3 => {
                if self.p.is_paused() || x < self.p.next_idx {
                    return 0;
                }
                self.p.update_state(x);
            }
            // maybe_send_append falls back to a snapshot at x, because next_idx is compacted
            4 => {
                if self.p.is_paused()
                    || !self.p.recent_active
                    || x < self.p.next_idx
                    || x > committed
                {
                    return 0;
                }
                self.p.become_snapshot(x);
            }
            // handle_heartbeat_response
            5 => {
                if x != 0 {
                    return 0;
                }
                self.p.update_committed(0);
                self.p.recent_active = true;
                self.p.resume();
                if self.p.state == ProgressState::Replicate && self.p.ins.full() {
                    self.p.ins.free_first_one();
                }
            }
            // handle_snapshot_status, failed if x is 1
            6 => {
                if self.p.state != ProgressState::Snapshot || x > 1 {
                    return 0;
                }
                if x == 1 {
                    self.p.snapshot_failure();
                }
                self.p.become_probe();
                self.p.pause();
                self.p.pending_request_snapshot = INVALID_INDEX;
            }
            // handle_unreachable, a loss that the transport noticed
            7 => {
                if self.p.state != ProgressState::Replicate || x != 0 {
                    return 0;
                }
                self.p.become_probe();
            }
            _ => return 0,
        }
        1
    }

    // Checked in every reachable state, for every follower.
    pub fn safe(&self, last: u64) -> bool {
        self.p.matched < self.p.next_idx
            && self.p.matched <= last
            && self.p.matched <= self.have
            && (self.p.pending_snapshot == 0 || self.p.state == ProgressState::Snapshot)
            && (!self.p.paused || self.p.state == ProgressState::Probe)
            && (self.p.ins.count == 0 || self.p.state == ProgressState::Replicate)
    }

    pub fn in_snapshot(&self) -> bool {
        self.p.state == ProgressState::Snapshot
    }

    // Strengthening for the unbounded SMT proofs. It is proved there, never assumed.
    pub fn inv(&self, last: u64, committed: u64) -> bool {
        self.safe(last)
            && self.have <= last
            && self.p.next_idx - 1 <= last
            && self.p.ins.cap == 2
            && self.p.ins.count <= 2
            && self.p.pending_request_snapshot == 0
            && (self.p.state == ProgressState::Probe || self.p.recent_active)
            && (self.p.state != ProgressState::Snapshot
                || (self.p.matched < self.p.pending_snapshot
                    && self.p.pending_snapshot <= committed))
    }
}

// Hand-written, because Configuration::committed_index and RaftLog need collections.
struct Leader {
    voters: u8,
    last: u64,
    committed: u64,
}

impl Leader {
    pub fn init(voters: u8, last: u64) -> Leader {
        Leader {
            voters,
            last,
            committed: 0,
        }
    }

    // append_entry followed by on_persist_entries: the log grows to x.
    pub fn append(&mut self, x: u64) -> bool {
        if x <= self.last {
            return false;
        }
        self.last = x;
        true
    }

    // Raft::maybe_commit for the matched indexes of the followers, 0 if absent. The leader
    // counts with its last index. Sorts in descending order and takes entry quorum - 1.
    pub fn maybe_commit(&mut self, a: u64, b: u64, c: u64, d: u64) {
        let hi = cmp::max(a, b);
        let hj = cmp::max(c, d);
        let lo = cmp::min(a, b);
        let lj = cmp::min(c, d);
        let top = cmp::max(hi, hj);
        let upper = cmp::max(cmp::min(hi, hj), cmp::max(lo, lj));
        let lower = cmp::min(cmp::min(hi, hj), cmp::max(lo, lj));
        // The leader is never behind a follower. Inserting it by comparison avoids relying on that.
        let l = self.last;
        let rank = self.voters / 2;
        let index = match rank {
            0 => cmp::max(l, top),
            1 => cmp::max(cmp::min(l, top), upper),
            _ => cmp::max(cmp::min(l, upper), lower),
        };
        if index > self.committed {
            self.committed = index;
        }
    }

    // A leader needs a quorum that is not waiting for a snapshot, itself included.
    pub fn unblocked(&self, snapshots: u8) -> bool {
        self.voters - snapshots > self.voters / 2
    }

    // The property, by counting: a majority has matched the committed index.
    pub fn quorum(&self, a: u64, b: u64, c: u64, d: u64) -> bool {
        let count = (self.last >= self.committed) as u8
            + (self.voters > 1 && a >= self.committed) as u8
            + (self.voters > 2 && b >= self.committed) as u8
            + (self.voters > 3 && c >= self.committed) as u8
            + (self.voters > 4 && d >= self.committed) as u8;
        count > self.voters / 2
    }
}
