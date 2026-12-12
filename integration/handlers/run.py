"""Compile against a clean checkout, keeping noncommercial sources external."""

from pathlib import Path
import json, subprocess, sys

root = Path(__file__).resolve().parents[2]
source_root = Path(sys.argv[1]).resolve()
rev = "f54dda2aa9d5f9e83ceffd600c61083a43621aaf"
if (
    subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=source_root, text=True
    ).strip()
    != rev
):
    raise SystemExit(f"Expected protocol source revision {rev}")
subprocess.run(
    [
        "git",
        "diff",
        "--exit-code",
        "HEAD",
        "--",
        "protocols",
        "protocol-api",
        "Cargo.toml",
    ],
    cwd=source_root,
    check=True,
)
# Optional negative control in an isolated source copy. Never alter the checkout.
mutate = "--mutate" in sys.argv
if mutate:
    import tempfile, shutil

    scratch = tempfile.TemporaryDirectory()
    temp = Path(scratch.name)
    for name in ["protocols", "protocol-api", "cohort-test"]:
        shutil.copytree(source_root / name, temp / name)
    workspace = (source_root / "Cargo.toml").read_text()
    workspace = (
        workspace[: workspace.index("members =")]
        + 'members = ["protocol-api","protocols/*","cohort-test"]\n'
        + workspace[workspace.index("[workspace.package]") :]
    )
    (temp / "Cargo.toml").write_text(workspace)
    source = temp / "protocols/two-phase-commit/src/lib.rs"
    before = source.read_text()
    loop = "for to in PARTICIPANTS {"
    assert before.count(loop) == 2
    first, after = before.rsplit(loop, 1)
    source.write_text(first + "for to in PARTICIPANTS.into_iter().take(2) {" + after)
    source_root = temp
folder = root / ("target/handler-mutation" if mutate else "target/handler-adapter")
folder.mkdir(parents=True, exist_ok=True)
manifest = f"""[workspace]
[package]
name="handler-adapter"
edition="2021"
version="0.1.0"
[[bin]]
name="handler-adapter"
path={json.dumps(str(Path(__file__).with_name("main.rs").resolve()))}
[dependencies]
serde_json="1"
stateright={{path={json.dumps(str(root))}, features=["temporal"]}}
"""
for path in [
    "protocol-api",
    "protocols/aodv",
    "protocols/two-phase-commit",
    "protocols/coap-confirmable",
    "protocols/leader-election",
]:
    manifest += f"{Path(path).name}={{path={json.dumps(str(source_root/path))}}}\n"
(folder / "Cargo.toml").write_text(manifest)
subprocess.run(
    [
        "cargo",
        "run",
        "--manifest-path",
        str(folder / "Cargo.toml"),
        "--target-dir",
        str(root / "target"),
        *(["--", "--mutate"] if mutate else []),
    ],
    cwd=folder,
    check=True,
)

if mutate:
    sys.path.insert(0, str(root / "validation"))
    from compare import tlc

    for c in json.loads((folder / "mutation.json").read_text()):
        ok = tlc(c)
        assert ok == (c["op"] == "G")
        print("TLC", c["op"], ok)
