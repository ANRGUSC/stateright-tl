# Benchmark data

These files preserve the original runs. The scripts write fresh results under the repository's `target/` directory. Run from the repository root after following the linked setup instructions.

| Study | Raw observations | How to reproduce and interpret |
|---|---|---|
| Adaptive scheduling on five small models and Malachite | [adaptive.csv](adaptive.csv) | [Shared engine](../README.md#run-the-shared-engine) and [adaptive.py](adaptive.py) |
| Raft and TCP Reno input sweeps | [extracted.csv](extracted.csv) | [Extraction setup and results](../extraction/) and [extracted.py](extracted.py) |
| Four-validator tally | [results.txt](malachite/results.txt) | [Tally validation](../examples/malachite/) |
| Solver reuse and depth sweeps | [size](malachite/scale-results.csv), [depth](malachite/depth-results.csv), [validation](malachite/scale-validation.txt) | [Scaling study](../examples/malachite/SCALING.md) |
| Tally instruction profiling | [scale-profile.csv](malachite/scale-profile.csv) | [Profiling method and limitations](../examples/malachite/SCALING.md) |

Use the same study and bounds for comparisons. The adaptive runs count child CPU time across both workers. The tally scaling study measures each method separately.
