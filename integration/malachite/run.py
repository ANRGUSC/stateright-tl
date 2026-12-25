"""Build the Malachite experiment against a pinned external checkout. The checkout is not modified.

    python integration/malachite/run.py ../malachite                  # build, run acceptance tests
    python integration/malachite/run.py ../malachite -- size rounds=1  # arguments for the check binary
    python integration/malachite/run.py ../malachite --mutant never-locks -- size
    python integration/malachite/run.py ../malachite --baseline base --stateright ../stateright-upstream -- run name=x search=bfs

A mutant is a copy of Malachite's `code` directory under `target/` with one edit applied.
A baseline builds `baseline.rs` against Stateright itself: `base` is 0.31.0 and `prs` is the
tree that `prs.py` builds. `experiments.py` and `baselines.py` drive the matrix and write
`sample/`.
"""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys

import prs

REV = "0a7347f3a73202336459626563dfef1bdf9546d1"
CRATES = ["core-types", "core-state-machine", "core-votekeeper", "core-driver"]
SM = "core-state-machine/src/state_machine.rs"
# name: (file under code/crates, text to find exactly once, replacement, what changes)
MUTANTS = {
    "lock-ignored": (
        SM,
        "debug_trace!(state, Line::L26ValidAndLockedValue);\n            NilOrVal::Nil",
        "debug_trace!(state, Line::L26ValidAndLockedValue);\n            NilOrVal::Val(proposed)",
        "A validator locked on another value prevotes a fresh proposal anyway (L22-L26).",
    ),
    "never-locks": (
        SM,
        "        .set_locked(value.clone())\n        .set_valid(value.clone())",
        "        .set_valid(value.clone())",
        "Precommitting a value no longer locks it (L38).",
    ),
    "decide-first-proposal": (
        "core-driver/src/mux.rs",
        "if let Some(proposal) = self.valid_proposal_for_round_and_value(threshold_round, v)\n",
        "if let Some(proposal) = self.proposals_and_validities_for_round(threshold_round)"
        ".first().map(|p| &p.0).filter(|_| { let _ = &v; true })\n",
        "A precommit quorum decides the first proposal stored for the round, whatever its value (L49).",
    ),
    "lock-never-released": (
        SM,
        "        Some(locked) if locked.round <= vr => {",
        "        Some(locked) if locked.round <= vr && false => {",
        "A re-proposal backed by a later polka no longer releases an older lock (L28-L30).",
    ),
    "no-precommit-timeout": (
        SM,
        "    if state.check_timeout(TimeoutKind::Precommit) {",
        "    if state.check_timeout(TimeoutKind::Precommit) && false {",
        "The precommit timeout is never scheduled (L47-L48).",
    ),
}

here = Path(__file__).resolve().parent
root = here.parents[1]


def pinned(checkout):
    checkout = checkout.resolve()
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checkout, text=True).strip()
    if head != REV:
        raise SystemExit(f"Expected {checkout} at {REV}, found {head}")
    paths = ["code/Cargo.toml"] + [f"code/crates/{c}" for c in CRATES]
    subprocess.run(["git", "diff", "--exit-code", "HEAD", "--", *paths], cwd=checkout, check=True)
    return checkout


def mutate(checkout, name):
    """Copy the sources once and apply the edit. Returns the mutated crates directory."""
    file, old, new, _ = MUTANTS[name]
    code = root / "target" / "malachite" / "mutants" / name / "code"
    if not code.exists():
        shutil.copytree(checkout / "code", code, ignore=shutil.ignore_patterns("target"))
    path = code / "crates" / file
    text = path.read_text(encoding="utf-8")
    if new not in text:
        if text.count(old) != 1:
            raise SystemExit(f"{name}: expected one occurrence in {file}")
        path.write_text(text.replace(old, new), encoding="utf-8", newline="\n")
    return code / "crates"


def stateright(checkout, mode):
    """Check that a Stateright checkout is the pinned source of baseline `mode`."""
    checkout = checkout.resolve()
    want, ref = (prs.BASE, "HEAD") if mode == "base" else (prs.TREE, "HEAD^{tree}")
    found = subprocess.check_output(["git", "rev-parse", ref], cwd=checkout, text=True).strip()
    if found != want:
        raise SystemExit(f"Expected {checkout} at {ref} = {want}, found {found}")
    subprocess.run(["git", "diff", "--exit-code", "HEAD", "--", "Cargo.toml", "src"],
                   cwd=checkout, check=True)
    return checkout


def project(checkout, mutant=None, baseline=None, lasso=False):
    """Write the Cargo project and return its folder and binary name.

    `baseline` is a mode and a Stateright checkout. Without it the library is this fork.
    `lasso` adds the `compare` command and the library's optional Lasso backend.
    """
    crates = mutate(checkout, mutant) if mutant else checkout / "code" / "crates"
    mode, library = baseline or ("tl", root)
    binary = "check" if mode == "tl" else "baseline"
    features = 'features=["temporal"],' if mode == "tl" else ""
    if lasso:
        features = 'features=["temporal-lasso"],'
    folder = root / "target" / "malachite" / ("lasso" if lasso else mutant or mode)
    folder.mkdir(parents=True, exist_ok=True)
    deps = "".join(
        f'malachitebft-{c}={{package="arc-malachitebft-{c}",path={json.dumps(str(crates / c))}}}\n'
        for c in CRATES
    )
    (folder / "Cargo.toml").write_text(
        f"""[workspace]
[package]
name="malachite-tl"
version="0.1.0"
edition="2021"
[features]
default=["{mode}"{',"lasso"' if lasso else ""}]
lasso=[]
tl=[]
base=[]
prs=[]
[lib]
path={json.dumps(str(here / "lib.rs"))}
[[bin]]
name="{binary}"
path={json.dumps(str(here / f"{binary}.rs"))}
[dependencies]
stateright={{{features}path={json.dumps(str(library))}}}
serde={{version="1",features=["derive"]}}
serde_json="1"
{deps}
# Malachite's debug assertions stay on in optimized runs. A reachable one is a finding.
[profile.release]
debug-assertions=true
overflow-checks=true
"""
    )
    return folder, binary


def build(checkout, mutant=None, baseline=None, lasso=False):
    """Build the binary and return a private copy of it."""
    folder, name = project(checkout, mutant, baseline, lasso)
    cargo = ["cargo", "build", "--quiet", "--release", "--target-dir", str(root / "target")]
    subprocess.run(cargo + ["--bin", name], cwd=folder, check=True)
    suffix = ".exe" if sys.platform == "win32" else ""
    binary = folder / f"{name}{suffix}"
    shutil.copy2(root / "target" / "release" / f"{name}{suffix}", binary)
    return binary


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("malachite", type=Path)
    parser.add_argument("--mutant", choices=sorted(MUTANTS))
    parser.add_argument("--baseline", choices=["base", "prs"])
    parser.add_argument("--stateright", type=Path, help="Stateright checkout for --baseline")
    parser.add_argument("rest", nargs="*")
    args = parser.parse_args()
    checkout = pinned(args.malachite)
    baseline = None
    if args.baseline:
        baseline = (args.baseline, stateright(args.stateright, args.baseline))
    if args.rest:
        binary = build(checkout, args.mutant, baseline)
        sys.exit(subprocess.run([str(binary), *args.rest]).returncode)
    folder, _ = project(checkout, args.mutant)
    cargo = ["cargo", "test", "--quiet", "--release", "--target-dir", str(root / "target")]
    sys.exit(subprocess.run(cargo + ["--lib"], cwd=folder).returncode)
