"""Named finite control graphs. Labels name executed events, not enabled offers."""

from compare import case, compare, module, tlc, rust, basic, fairness, Path, OPS
import json


def protocols():
    # Each state encodes protocol control only, no packet payloads.
    return [
        case(
            "retransmission",
            [(0, 0, 1), (1, 1, 0), (1, 2, 2), (2, 3, 3)],
            [3],
            fair=[(False, 0), (True, 2), (False, 3)],
        ),
        # 0,2 send alternate bits. 1,3 wait for the corresponding ACK.
        case(
            "alternating-bit",
            [(0, 0, 1), (1, 1, 0), (1, 2, 2), (2, 0, 3), (3, 1, 2), (3, 2, 0)],
            [2],
            op="GF",
            fair=[(False, 0), (True, 2)],
        ),
        # initial, prepared, committed, aborted, blocked coordinator
        case(
            "two-phase-commit",
            [(0, 0, 1), (0, 1, 3), (1, 2, 2), (1, 3, 4), (4, 4, 4)],
            [2, 3],
            fair=[(False, 0), (False, 2)],
        ),
        # bit mask of processes in critical section
        case(
            "mutual-exclusion",
            [(0, 1, 1), (0, 2, 2), (1, 0, 0), (2, 0, 0)],
            [0, 1, 2],
            op="G",
        ),
        case(
            "leader-election",
            [(0, 1, 1), (0, 2, 2), (1, 3, 2), (2, 3, 1)],
            [1],
            op="FG",
            fair=[(False, 3)],
        ),
        # infection mask, source is node 0
        case(
            "flooding",
            [(1, 1, 3), (1, 2, 5), (3, 2, 7), (5, 1, 7)],
            [7],
            [1],
            fair=[(False, 1), (False, 2)],
        ),
        # disconnected, connected, route installed
        case(
            "routing",
            [(0, 0, 1), (1, 1, 0), (1, 2, 2), (2, 1, 0)],
            [2],
            op="GF",
            fair=[(False, 0), (True, 2)],
        ),
        case(
            "producer-consumer",
            [(0, 0, 1), (1, 0, 2), (2, 1, 1), (1, 1, 0)],
            [2],
            q=[0],
            op="lead",
            fair=[(False, 1)],
        ),
        case("scheduling", [(0, 0, 0), (0, 1, 1), (1, 0, 0)], [1], op="GF"),
    ]


def special():
    return [
        case(
            "terminal-join",
            [(0, 0, 1), (1, 0, 3), (0, 0, 2), (2, 0, 3)],
            [1],
            terminal=True,
        ),
        case("terminal-hit", [(0, 0, 1), (2, 0, 2)], [1], terminal=True),
        case(
            "long-tail",
            [(i, 1, i + 1) for i in range(50)] + [(50, 1, 48)],
            [51],
            terminal=True,
        ),
        case(
            "nested-scc",
            [(0, 0, 1), (1, 0, 0), (1, 1, 2), (2, 1, 2), (2, 0, 3), (3, 0, 1)],
            [3],
            terminal=True,
        ),
        case(
            "stutter-with-action",
            [(0, 1, 0)],
            [1],
            op="action",
            label=1,
            fair=[(False, 1)],
        ),
        case(
            "separate-sccs",
            [(0, 0, 1), (0, 0, 2), (1, 1, 1), (2, 2, 2)],
            [1],
            terminal=True,
        ),
        case("terminal-deadlock", [], [1], terminal=True),
    ] + [
        case(
            "operator-" + op,
            [(0, 0, 1), (1, 1, 2), (2, 2, 0)],
            [0, 1],
            q=[2],
            fair=[(False, k) for k in range(3)],
            op=op,
            label=1,
        )
        for op in OPS
    ]


if __name__ == "__main__":
    import sys

    cases = protocols() + special()
    if "--export" in sys.argv:
        for c in cases:
            folder = Path("target/tla") / c["name"]
            folder.mkdir(exist_ok=True, parents=True)
            (folder / "Check.tla").write_text(module(c))
            (folder / "Check.cfg").write_text(
                "SPECIFICATION Spec\nPROPERTY Goal\nCHECK_DEADLOCK FALSE\n"
            )
            (folder / "case.json").write_text(json.dumps(c) + "\n")
    compare(cases)
    # Separate feasibility query. TLC vacuously establishes F(empty).
    vac = case("no-fair-path", [(0, 0, 0)], [], impossible=True)
    assert tlc(vac) and list(rust([vac])) == ["NoFairBehavior"]
    print("Inconsistent fairness detected")
