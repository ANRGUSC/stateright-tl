// ThresholdParam is a pure function, so there is nothing to explore. `safe` is its
// documented contract: min_expected is the smallest weight that meets the threshold.
struct Sys {
    unit: bool,
}

impl Sys {
    fn quorum(total: u64) -> bool {
        Sys::exact(ThresholdParam::TWO_F_PLUS_ONE, total)
    }
    fn honest(total: u64) -> bool {
        Sys::exact(ThresholdParam::F_PLUS_ONE, total)
    }
    fn exact(param: ThresholdParam, total: u64) -> bool {
        let min = param.min_expected(total);
        param.is_met(min, total) && !param.is_met(min - 1, total)
    }
}
