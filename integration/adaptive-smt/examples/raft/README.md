# TiKV Raft progress

[TiKV raft-rs Progress](https://github.com/tikv/raft-rs/blob/b7a2521ac2fb5a68fab382eb62145f29ae1f4163/src/tracker/progress.rs).
The extractor starts at maybe_update and follows its call to resume.
Start matched at 3 and next_idx at 5 as in test_progress_update, with
paused true. Action a acknowledges index a. Check both running maxima,
the returned advance flag and pause behavior. The mutant forces paused
true after advancement.

## Run from the repository root

Use Git, stable Rust and Python 3.10+ on 64-bit Linux. The first command installs the pinned Python dependencies. The next two run BFS and Z3 at identical bounds. The last command deliberately triggers a violation and should exit with status 1 after replay.

```sh
python3 -m pip install -r integration/adaptive-smt/extraction/requirements.txt
python3 integration/adaptive-smt/extraction/run.py raft 2048 6 --mode bfs
python3 integration/adaptive-smt/extraction/run.py raft 2048 6 --mode smt
python3 integration/adaptive-smt/extraction/run.py raft 8 4 --mode smt --mutant
```

Omit the mode to try automatic scheduling. The numeric arguments give the number of possible inputs per step and the maximum depth.

The [native harness](../../extraction/native.rs) compiles selected methods over reduced structs. The [extractor](../../extraction/lower.py) translates those method bodies for the [symbolic driver](../../extraction/run.py). See [scope and validation](../../extraction/) for the modeling assumptions and [timings](../../extraction/README.md#timings) for the input sweep.
