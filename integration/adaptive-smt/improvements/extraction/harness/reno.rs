// Closes smoltcp Reno over its Controller callbacks after a handshake with MSS 1480.
struct Sys {
    r: Reno,
    bad: bool,
}

impl Sys {
    fn init() -> Self {
        let mut r = Reno::new();
        r.set_mss(1480);
        Sys { r, bad: false }
    }

    fn step(&mut self, kind: u8, x: u64, _y: u64) -> bool {
        let old_cwnd = self.r.window();
        let old_ssthresh = self.r.ssthresh;
        let fast = self.r.in_fast_recovery;
        let timed_out = self.r.in_rto_recovery;
        let bytes = x as usize * 1024;
        match kind {
            // x KiB of new data acknowledged, zero for a window update
            0 => {
                self.r.on_ack((), bytes, 0, &());
                if x == 0 {
                    self.bad = self.r.window() != old_cwnd || self.r.in_fast_recovery != fast;
                } else if fast {
                    self.bad = self.r.window() != old_ssthresh || self.r.in_fast_recovery;
                } else {
                    // Grows by at most one MSS per ACK and stays below the receive window.
                    self.bad = self.r.window() > old_cwnd.saturating_add(self.r.mss)
                        || self.r.window() > self.r.rwnd;
                }
            }
            1 => {
                self.r.on_dup_ack((), 1480, 0);
                self.bad = !fast && self.r.window() != old_cwnd;
            }
            2 => {
                self.r.on_loss((), bytes);
                self.bad = !self.r.in_fast_recovery
                    || fast && (self.r.window() != old_cwnd || self.r.ssthresh != old_ssthresh);
            }
            3 => {
                self.r.on_rto((), bytes);
                self.bad = self.r.window() != self.r.mss
                    || self.r.in_fast_recovery
                    || timed_out && self.r.ssthresh != old_ssthresh;
            }
            _ => {
                self.r.set_remote_window(bytes);
                self.bad = self.r.rwnd < bytes;
            }
        }
        true
    }

    fn safe(&self) -> bool {
        !self.bad && self.r.cwnd >= self.r.mss && self.r.ssthresh >= 2 * self.r.mss
    }

    fn inv(&self, _bound: u64) -> bool {
        self.r.mss == 1480 && self.r.rwnd >= 65536
    }
}
