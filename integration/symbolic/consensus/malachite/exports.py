"""Build the pinned Malachite driver and export exact bounded graph instances."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "malachite"))
import run as harness

TARGET = harness.root / "target" / "symbolic-malachite"
SHA256 = "d3807ebac179f74356bcd74bc8d9e16dd28cc36f464be97e38edc8e4f0d1ae2a"


def source():
    TARGET.mkdir(parents=True, exist_ok=True)
    archive = TARGET / "source.tar.gz"
    if not archive.exists():
        url = f"https://codeload.github.com/circlefin/malachite/tar.gz/{harness.REV}"
        subprocess.run(["curl", "-fsSL", url, "-o", archive], check=True)
    if hashlib.sha256(archive.read_bytes()).hexdigest() != SHA256:
        raise RuntimeError(f"unexpected Malachite archive digest at {archive}")
    checkout = TARGET / "source"
    if not checkout.exists():
        with tempfile.TemporaryDirectory(dir=TARGET) as staging:
            subprocess.run(["tar", "xzf", archive, "--strip-components=1", "-C", staging], check=True)
            Path(staging).rename(checkout)
    return checkout


def build(fault):
    checkout = source()
    if fault:
        mutant = TARGET / "never-locks"
        if not mutant.exists():
            shutil.copytree(checkout / "code", mutant / "code")
        file, old, new, _ = harness.MUTANTS["never-locks"]
        sm = Path("code/crates") / file
        text = (checkout / sm).read_text()
        if text.count(old) != 1:
            raise RuntimeError("unexpected Malachite state machine version")
        if (mutant / sm).read_text() != text.replace(old, new):
            (mutant / sm).write_text(text.replace(old, new))
        checkout = mutant
    harness.root = TARGET
    folder, _ = harness.project(checkout, baseline=("tl", HERE.parents[3]))
    name = "mal-fault" if fault else "mal-clean"
    location = TARGET / name
    location.mkdir(exist_ok=True)
    manifest = (folder / "Cargo.toml").read_text()
    manifest += f'\n[[bin]]\nname="{name}"\npath={json.dumps(str(HERE / "main.rs"))}\n'
    (location / "Cargo.toml").write_text(manifest)
    subprocess.run(["cargo", "build", "--release", "--bin", name, "--target-dir", TARGET],
                   cwd=location, check=True)
    return TARGET / "release" / name


def export(directory, binary, validator, adversary, depth, fault):
    proposer = validator == 0
    faulty = "0001" if proposer else "1000"
    name = f"mal-v{validator}-a{adversary}-d{depth}" + ("-fault" if fault else "")
    path = directory / f"{name}.json"
    command = [str(binary), str(path), str(depth), "sched=turn", f"faulty={faulty}",
               f"adversary={adversary}", "early=0", "rounds=1", "nil=0", "anyround=0"]
    print(" ".join(command), flush=True)
    path.unlink(missing_ok=True)
    subprocess.run(command, check=True)
    graph = json.loads(path.read_text())
    expected_bad = fault and (validator, adversary, depth) != (0, 2, 10)
    if bool(graph["native"]) != expected_bad:
        raise RuntimeError(f"unexpected safety result for {name}")


if __name__ == "__main__":
    directory = Path(sys.argv[1]) if len(sys.argv) == 2 else TARGET / "graphs"
    directory.mkdir(parents=True, exist_ok=True)
    for fault in (False, True):
        binary = build(fault)
        cases = [(3, 0, 8), (3, 1, 8), (3, 2, 8), (0, 2, 10), (0, 3, 10), (0, 1, 24)]
        for case in cases:
            export(directory, binary, *case, fault)
