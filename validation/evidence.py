"""Independent lasso check over serialized data. Does not assume the Rust model is faithful."""

import json
from pathlib import Path


def check(g, record, omit):
    assert (
        record["schema"] == "stateright.trace/1" and g["schema"] == "stateright.graph/1"
    )
    assert record["mode"] == g["mode"]
    trace = record["trace"]
    current = trace["start"]
    assert current in g["initial"] and trace["cycle"]
    for key in ("prefix", "cycle"):
        entry = current
        for i, k in trace[key]:
            assert i == current and 0 <= k < len(g["edges"][i])
            current = g["edges"][i][k]["to"]
    assert current == entry
    for j, pair in enumerate(g["fairness"]):
        enabled = [pair["enabled"][s] for s, k in trace["cycle"]]
        taken = any(pair["taken"][s][k] for s, k in trace["cycle"])
        obligation = any(enabled) if pair["strong"] else all(enabled)
        assert (obligation and not taken) == (j == omit)
    steps = trace["prefix"] + trace["cycle"]

    def shift(xs):
        return xs[1:] + [xs[len(trace["prefix"])]]

    results = []
    for op, *args in g["formula"]:
        if op == "atom":
            values = [args[1][i][k] for i, k in steps]
        elif op == "const":
            values = [args[0]] * len(steps)
        elif op == "not":
            values = [not v for v in results[args[0]]]
        elif op == "X":
            values = shift(results[args[0]])
        else:
            l, r = [results[a] for a in args]
            if op == "or":
                values = [x or y for x, y in zip(l, r)]
            elif op == "and":
                values = [x and y for x, y in zip(l, r)]
            else:
                assert op in ("U", "R")
                values = [op == "R"] * len(steps)
                while True:
                    before = values
                    values = [
                        (y or (x and z)) if op == "U" else (y and (x or z))
                        for x, y, z in zip(l, r, shift(before))
                    ]
                    if values == before:
                        break
        results.append(values)
    assert not results[g["root"]][0]


if __name__ == "__main__":
    graph = json.loads(Path("target/wireless-graph.json").read_text())
    for index in (2, 4):
        check(
            graph, json.loads(Path(f"target/wireless-{index}.json").read_text()), index
        )
    print(
        "Both lassos close, refute the conjunction and break exactly the removed assumption."
    )
