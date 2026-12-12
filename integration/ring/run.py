"""Run the demo with external, pinned Rust sources. No checkout is modified."""
import argparse
import json
from pathlib import Path
import subprocess

here = Path(__file__).resolve().parent
root = here.parents[1]
parser = argparse.ArgumentParser()
parser.add_argument("protocols", type=Path)
parser.add_argument("--upstream", type=Path)
parser.add_argument("--pr94", type=Path)
args = parser.parse_args()


def pinned(path, rev, files):
    path = path.resolve()
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True)
    if head.strip() != rev:
        raise SystemExit(f"Expected {path} at {rev}")
    subprocess.run(["git", "diff", "--exit-code", "HEAD", "--", *files], cwd=path, check=True)
    return path


protocols = pinned(args.protocols, "f54dda2aa9d5f9e83ceffd600c61083a43621aaf",
                   ["Cargo.toml", "protocol-api", "protocols/stabilizing-ring"])


def run(name, checkout, mode):
    folder = root / "target" / "ring" / mode
    folder.mkdir(parents=True, exist_ok=True)
    features = 'features=["temporal"],' if mode == "tl" else ""
    main = "check.rs" if mode == "tl" else "baseline.rs"
    manifest = f"""[workspace]
[package]
name="ring-{mode}"
version="0.1.0"
edition="2021"
[features]
default=["{mode}"]
base=[]
pr=[]
tl=[]
[[bin]]
name="demo"
path={json.dumps(str(here / main))}
[dependencies]
stateright={{{features}path={json.dumps(str(checkout))}}}
stabilizing-ring={{path={json.dumps(str(protocols / 'protocols/stabilizing-ring'))}}}
"""
    if mode == "tl":
        manifest += 'serde_json="1"\n'
    (folder / "Cargo.toml").write_text(manifest)
    print(name, flush=True)
    cargo = ["cargo", "run", "--quiet", "--target-dir", str(root / "target")]
    subprocess.run(cargo + ["--bin", "demo"], cwd=folder, check=True)
    if mode == "tl":
        subprocess.run(cargo + ["--bin", "replay"], cwd=folder, check=True)


for mode, name, path, rev in [
    ("base", "Upstream 0.31.0", args.upstream, "ab8c8be9341505e0f71edbe5dd88ed275bd976a4"),
    ("pr", "PR #94", args.pr94, "6805536782f94639179e271ea56934424d7a2c3f"),
]:
    if path:
        run(name, pinned(path, rev, ["Cargo.toml", "src"]), mode)
run("Stateright-TL", root, "tl")
