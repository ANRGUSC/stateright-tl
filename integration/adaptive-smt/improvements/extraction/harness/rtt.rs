// Closes the smoltcp RTT estimator over samples and retransmission timeouts.
struct Sys {
    e: RttEstimator,
    bad: bool,
}

impl Sys {
    // RttEstimator::default() without its two Option fields, which are not modelled.
    fn init() -> Self {
        Sys {
            e: RttEstimator {
                have_measurement: false,
                srtt: 0,
                rttvar: 0,
                rto: RTTE_INITIAL_RTO,
                min_rto: RTTE_MIN_RTO,
                initial_rto: RTTE_INITIAL_RTO,
                rto_count: 0,
            },
            bad: false,
        }
    }

    fn step(&mut self, kind: u8, x: u64, _y: u64) -> bool {
        let old = self.e.rto;
        match kind {
            0 => {
                self.e.sample(x as u32);
                self.bad = !self.e.have_measurement
                    || (self.e.rto as u32) < self.e.srtt.min(RTTE_MAX_RTO as u32);
            }
            _ => {
                self.e.on_rto();
                self.bad = self.e.rto < old;
            }
        }
        true
    }

    fn safe(&self) -> bool {
        !self.bad
            && self.e.rto >= self.e.min_rto
            && self.e.rto <= RTTE_MAX_RTO
            && self.e.rto_count < 3
            && self.e.retransmission_timeout().total_millis() == self.e.rto as u64
    }

    fn inv(&self, bound: u64) -> bool {
        (self.e.srtt as u64) < bound
            && (self.e.rttvar as u64) < bound
            && self.e.min_rto == RTTE_MIN_RTO
    }
}
