"""Optional upstream differential check. Run python3 tests/upstream.py.

No external Python dependencies. The upstream files are never committed.
Pass --local DIR to use existing raft.rs, reno.rs and ring.rs files instead.
"""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
RAFT = "tikv/raft-rs/tar.gz/b7a2521ac2fb5a68fab382eb62145f29ae1f4163"
TCP = "smoltcp-rs/smoltcp/tar.gz/9061cfcd2806fba9c4e8352140ebc61fbe14ae24"
PINS = {
    "raft": (
        RAFT,
        "src/tracker/progress.rs",
        "5b56fd9bd3ae6f36a3d0d1027f8c5e47993f85ffb17fff9834e18a9568f491b3",
        "impl Progress",
        ["maybe_update", "resume"],
    ),
    "reno": (
        TCP,
        "src/socket/tcp/congestion/reno.rs",
        "5be17386cc63326b1bcc5357b53737b10a6b25b7538ccda17a5a1919a020f50c",
        "impl Reno",
        ["new", "on_loss", "on_rto"],
    ),
    "ring": (
        TCP,
        "src/storage/ring_buffer.rs",
        "c1995593174301b1f84e467215befc57c41660e22ead3d968bafcb1c44be8259",
        "impl<T> RingBuffer<T>",
        [
            "capacity",
            "len",
            "window",
            "is_empty",
            "is_full",
            "get_idx_unchecked",
            "dequeue_one_with",
            "dequeue_one",
            "enqueue_one_with",
            "enqueue_one",
        ],
    ),
}


def download(directory, repo, path):
    archive = directory / repo.split("/")[-1]
    if not archive.exists():
        subprocess.run(
            [
                "curl",
                "-fsSL",
                "--max-time",
                "60",
                "--retry",
                "2",
                "https://codeload.github.com/" + repo,
                "-o",
                archive,
            ],
            check=True,
        )
    with tarfile.open(archive) as stream:
        (member,) = [
            m for m in stream if m.isfile() and m.name.partition("/")[2] == path
        ]
        return stream.extractfile(member).read()


def bench_native(methods):
    import csv
    import statistics
    import time

    root = HERE.parent
    folder = root / "src/bin"
    folder.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(prefix="native_", suffix=".rs", dir=folder) as src:
        types = (HERE / "upstream/driver.rs").read_text().split("fn check(")[0]
        src.write(types.replace("use srtl_symbolic::workloads::build;", "").encode())
        src.write((HERE / "upstream/native.rs").read_bytes())
        src.flush()
        name = Path(src.name).stem
        subprocess.run(
            ["cargo", "build", "--locked", "--release", "--bin", name],
            cwd=root,
            check=True,
            env=dict(os.environ, SRTL_PINNED_METHODS=str(methods)),
        )
        binary = root / "target/release" / name
        if os.environ.get("CARGO_TARGET_DIR"):
            binary = Path(os.environ["CARGO_TARGET_DIR"]) / "release" / name
        with (root / "results.csv").open() as f, (root / "native.csv").open("w") as out:
            writer = csv.writer(out, lineterminator="\n")
            writer.writerow(
                [
                    "model",
                    "choices",
                    "depth",
                    "states",
                    "median_ms",
                    "t1",
                    "t2",
                    "t3",
                    "t4",
                    "t5",
                ]
            )
            for row in csv.DictReader(f):
                if row["variant"] != "ok":
                    continue
                case = [row[key] for key in ("model", "choices", "depth")]
                times = []
                for _ in range(5):
                    start = time.perf_counter()
                    states = int(subprocess.check_output([binary, *case]))
                    times.append(round((time.perf_counter() - start) * 1000, 3))
                writer.writerow([*case, states, statistics.median(times), *times])
                out.flush()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local", type=Path)
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    local = args.local
    with tempfile.TemporaryDirectory() as directory:
        temp = Path(directory)
        methods = temp / "methods.rs"
        with methods.open("w") as out:
            for name, (repo, path, expected, impl, names) in PINS.items():
                source = (
                    (local / f"{name}.rs").read_bytes()
                    if local
                    else download(temp, repo, path)
                )
                if sha256(source).hexdigest() != expected:
                    raise ValueError(f"unexpected upstream revision of {name}")
                print(impl, "{", file=out)
                for fn in names:
                    # Pinned formatting. Each closing method brace is at column five.
                    pattern = rf"^    (?:pub )?fn {fn}\b.*?^    }}"
                    (body,) = re.findall(pattern, source.decode(), re.M | re.S)
                    print(body, file=out)
                print("}", file=out)
        if args.native:
            bench_native(methods)
            return
        # A unique ephemeral integration-test target keeps offline Cargo tests
        # independent of the two GitHub source archives.
        with tempfile.NamedTemporaryFile(
            prefix="upstream_", suffix=".rs", dir=HERE
        ) as test:
            test.write((HERE / "upstream/driver.rs").read_bytes())
            test.flush()
            subprocess.run(
                ["cargo", "test", "--locked", "--test", Path(test.name).stem],
                cwd=HERE.parent,
                check=True,
                env=dict(os.environ, SRTL_PINNED_METHODS=str(methods)),
            )


if __name__ == "__main__":
    main()
