//! Admission estimates, not hard limits. Unknown memory disables extra workers.
use std::{env, fs, path::Path};

#[derive(Clone, Copy, Debug)]
pub struct Resources {
    pub cpus: usize,
    pub available_mib: u64,
}
fn read(path: impl AsRef<Path>) -> Option<String> {
    fs::read_to_string(path).ok()
}
fn cap(name: &str) -> u64 {
    env::var(name)
        .map(|s| s.parse().unwrap_or(0))
        .unwrap_or(u64::MAX)
}
impl Resources {
    pub fn detect() -> Self {
        let mut cpus = std::thread::available_parallelism().map_or(1, usize::from) as u64;
        let mut bytes = read("/proc/meminfo")
            .and_then(|s| {
                s.lines().find_map(|l| {
                    l.strip_prefix("MemAvailable:")?
                        .split_whitespace()
                        .next()?
                        .parse::<u64>()
                        .ok()
                })
            })
            .unwrap_or(0)
            .saturating_mul(1024);
        let root = Path::new("/sys/fs/cgroup");
        let group = read("/proc/self/cgroup")
            .and_then(|s| {
                s.lines()
                    .find_map(|l| l.strip_prefix("0::/").map(str::to_owned))
            })
            .unwrap_or_default();
        let mut dir = root.to_owned();
        for part in Path::new(&group).components() {
            if let std::path::Component::Normal(name) = part {
                dir.push(name)
            }
        }
        for path in dir.ancestors().take_while(|p| p.starts_with(root)) {
            if let Some(max) =
                read(path.join("memory.max")).and_then(|x| x.trim().parse::<u64>().ok())
            {
                let used = read(path.join("memory.current"))
                    .and_then(|x| x.trim().parse().ok())
                    .unwrap_or(max);
                bytes = bytes.min(max.saturating_sub(used));
            }
            if let Some(s) = read(path.join("cpu.max")) {
                let mut fields = s.split_whitespace().map(str::parse::<u64>);
                if let (Some(Ok(q)), Some(Ok(period))) = (fields.next(), fields.next()) {
                    cpus = cpus.min(q.checked_div(period).unwrap_or(0));
                }
            }
        }
        Self {
            cpus: cpus.min(cap("SRTL_CPUS")) as usize,
            available_mib: (bytes >> 20).min(cap("SRTL_MEMORY_MIB")),
        }
    }
}
