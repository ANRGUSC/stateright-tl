"""Compile against a clean checkout, keeping noncommercial sources external."""

from pathlib import Path
import json, subprocess, sys

root = Path(__file__).resolve().parents[2]
esp = Path(sys.argv[1]).resolve()
rev = "f54dda2aa9d5f9e83ceffd600c61083a43621aaf"
if (
    subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=esp, text=True).strip()
    != rev
):
    raise SystemExit(f"Expected espnow-protocols-rust revision {rev}")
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
    cwd=esp,
    check=True,
)
folder = root / "target/esp-adapter"
folder.mkdir(parents=True, exist_ok=True)
manifest = f"""[workspace]
[package]
name="esp-adapter"
edition="2021"
version="0.1.0"
[[bin]]
name="esp-adapter"
path={json.dumps(str(Path(__file__).with_name("main.rs").resolve()))}
[dependencies]
stateright={{path={json.dumps(str(root))}, features=["temporal"]}}
"""
for path in [
    "protocol-api",
    "protocols/aodv",
    "protocols/two-phase-commit",
    "protocols/coap-confirmable",
    "protocols/leader-election",
]:
    manifest += f"{Path(path).name}={{path={json.dumps(str(esp/path))}}}\n"
(folder / "Cargo.toml").write_text(manifest)
subprocess.run(
    [
        "cargo",
        "run",
        "--manifest-path",
        str(folder / "Cargo.toml"),
        "--target-dir",
        str(root / "target"),
    ],
    cwd=folder,
    check=True,
)
