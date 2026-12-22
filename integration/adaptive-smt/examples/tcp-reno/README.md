# smoltcp TCP Reno

[smoltcp TCP Reno](https://github.com/smoltcp-rs/smoltcp/blob/9061cfcd2806fba9c4e8352140ebc61fbe14ae24/src/socket/tcp/congestion/reno.rs).
Extract on_loss and on_rto. Even actions signal loss, odd actions timeout,
with flight size floor(a/2) times 1024 bytes. Use the source constructor's
default field values, MSS 1024 and window limit 65536. Check window and
threshold lower bounds, entry into recovery, no further change on duplicate
loss during fast recovery, collapse to one MSS on timeout and preservation
of ssthresh on subsequent timeouts within RTO recovery. The mutant clears
ssthresh on a repeated timeout. ACK processing is outside this slice.

## Run from the repository root

Use Git, stable Rust and Python 3.10+ on 64-bit Linux. The first command installs the pinned Python dependencies. The next two run BFS and Z3 at identical bounds. The last command deliberately triggers a violation and should exit with status 1 after replay.

```sh
python3 -m pip install -r integration/adaptive-smt/extraction/requirements.txt
python3 integration/adaptive-smt/extraction/run.py reno 2048 6 --mode bfs
python3 integration/adaptive-smt/extraction/run.py reno 2048 6 --mode smt
python3 integration/adaptive-smt/extraction/run.py reno 12 3 --mode smt --mutant
```

Omit the mode to try automatic scheduling. The numeric arguments give the number of possible inputs per step and the maximum depth.

The [native harness](../../extraction/native.rs) compiles selected methods over reduced structs. The [extractor](../../extraction/lower.py) translates those method bodies for the [symbolic driver](../../extraction/run.py). See [scope and validation](../../extraction/) for the modeling assumptions and [timings](../../extraction/README.md#timings) for the input sweep.
