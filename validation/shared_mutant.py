"""Exercise a masked fault in the shared CTL* product after cargo fetch.

Both builds must compile and run. The same expected top-level label survives
the mutation in the fast search. Only checking the inner row can expose it.
"""
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
DRIVER = r"""
#[path = "../tests/common/mod.rs"]
mod common;
use common::Net;
use stateright::temporal::{CtlStar, Graph, Limits, Mode, Reason, Verdict};

fn main() {
    let mutant = std::env::args().nth(1).unwrap() == "mutant";
    let m = Net(vec![0], vec![(0, 0)], None);
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    let inner = CtlStar::state("zero", |s: &u8| *s == 0).next().exists();
    let outer = CtlStar::constant(true).or(inner.clone().always().exists());
    // Confirm that we exercised the intended fault and that the independent
    // kernel still sees the true inner and outer results.
    assert_eq!(g.ctl_star_labels(&inner).unwrap(), [!mutant]);
    assert_eq!(g.kernel_ctl_star_labels(&inner, &[]).unwrap(), [true]);
    assert_eq!(g.ctl_star_labels(&outer).unwrap(), [true]);
    assert_eq!(g.kernel_ctl_star_labels(&outer, &[]).unwrap(), [true]);
    let labels = g.audited_ctl_star_labels(&outer, &[]);
    let verdict = g.check_audited_ctl_star(&outer, &[]);
    if mutant {
        let error = Reason::Internal("CTL* shared/kernel row disagreement".into());
        assert_eq!(labels, Err(error.clone()));
        assert_eq!(verdict, Verdict::Inconclusive(error));
    } else {
        assert_eq!(labels.unwrap(), [true]);
        assert_eq!(verdict, Verdict::Verified);
    }
}
"""


def run(base, mode):
    subprocess.run(
        ["cargo", "run", "--offline", "--locked", "--features", "temporal",
         "--example", "shared_mutant", "--", mode],
        cwd=base, check=True, timeout=300,
    )
    print(f"shared CTL* {mode} control passed", flush=True)


def mutate(text):
    start = "fn existential_labels(&self, path: Letter, fair: &Assumptions) -> Result<Vec<bool>, Reason> {"
    finish = "good.truncate(n);"
    if text.count(start) != 1 or text.count(finish) != 1:
        raise ValueError("shared-product mutation points changed")
    return text.replace(
        start, start + "\n        let flip = matches!(&*path.0, ltl::Expr::Next(_));"
    ).replace(finish, finish + "\n        if flip { good[0] = !good[0]; }")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        base = Path(directory)
        for name in ["Cargo.toml", "Cargo.lock", "README.md"]:
            shutil.copy(ROOT / name, base)
        for name in ["src", "tests", "docs", "examples", "ui"]:
            shutil.copytree(ROOT / name, base / name)
        (base / "examples/shared_mutant.rs").write_text(DRIVER)
        source = base / "src/temporal/ctl_star.rs"
        changed = mutate(source.read_text())
        run(base, "baseline")
        source.write_text(changed)
        run(base, "mutant")
