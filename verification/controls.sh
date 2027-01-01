#!/bin/sh
# Run after check.sh. Workers only modify their own copies of Kernel and the build.
set -eu
cd "$(dirname "$0")"
exec python3 -I - <<'PY'
import os
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

lean = Path("lean").resolve()
packages = lean / ".lake/packages"
cases = [line.split("|", 3) for line in Path("controls.txt").read_text().splitlines() if line]
if not cases:
    raise SystemExit("No negative controls")
source = (lean / "Kernel.lean").read_text()


def check(directory, rows):
    failed = False
    for name, module, old, new in rows:
        old, new = old.replace(r"\n", "\n"), new.replace(r"\n", "\n")
        if not old or old not in source or old == new:
            raise ValueError("Invalid mutation: " + name)
        (directory / "Kernel.lean").write_text(source.replace(old, new, 1))
        subprocess.run(["lake", "build", "Kernel"], cwd=directory, check=True,
                       stdout=subprocess.DEVNULL)
        result = subprocess.run(["lake", "build", module], cwd=directory, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        expected = module.replace(".", "/") + ".lean"
        if result.returncode > 0 and f"error: {expected}:" in result.stdout:
            print(f"ok    {name}: rejected by {expected}", flush=True)
        else:
            print(f"BAD   {name}: expected proof error in {expected}\n{result.stdout}", flush=True)
            failed = True
    return failed


with tempfile.TemporaryDirectory() as tmp:
    first = Path(tmp) / "0"
    (first / ".lake").mkdir(parents=True)
    for file in ("Kernel.lean", "Proofs.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        shutil.copy2(lean / file, first)
    shutil.copytree(lean / "Proofs", first / "Proofs")
    shutil.copytree(lean / ".lake/build", first / ".lake/build")
    (first / ".lake/packages").symlink_to(packages)
    subprocess.run(["lake", "build"], cwd=first, check=True, stdout=subprocess.DEVNULL)

    # Only use parallel workers on disposable CI runners. Keep the large, already
    # built Mathlib dependencies read-only and avoid copying them for each worker.
    if os.getenv("GITHUB_ACTIONS") == "true" and os.getenv("RUNNER_ENVIRONMENT") == "github-hosted":
        second = Path(tmp) / "1"
        shutil.copytree(first, second, symlinks=True)
        os.environ["LEAN_NUM_THREADS"] = "2"
        modes = {}
        try:
            for path in [packages, *packages.rglob("*")]:
                if not path.is_symlink():
                    mode = path.stat().st_mode
                    if mode & 0o222:
                        modes[path] = mode
                        path.chmod(mode & ~0o222)
            with ThreadPoolExecutor(max_workers=2) as pool:
                results = list(pool.map(check, [first, second], [cases[::2], cases[1::2]]))
        finally:
            for path, mode in modes.items():
                path.chmod(mode)
    else:
        results = [check(first, cases)]
    raise SystemExit(int(any(results)))
PY
