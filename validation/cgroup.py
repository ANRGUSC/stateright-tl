"""Use a fresh, delegated cgroup v2 leaf. Never reconfigure the parent."""

import os, tempfile, sys, json
from pathlib import Path
from guard import run


def bounded(parent, argv, mib, seconds):
    parent = Path(parent)
    if (
        not (parent / "cgroup.controllers").is_file()
        or "memory" not in (parent / "cgroup.subtree_control").read_text().split()
    ):
        raise ValueError("requires a delegated cgroup v2 parent with memory enabled")
    leaf = Path(tempfile.mkdtemp(prefix="stateright-", dir=parent))

    def enter():
        (leaf / "cgroup.procs").write_text("0")

    try:
        budget = mib * 1024 * 1024
        if budget <= 0:
            raise ValueError("nonpositive budget")
        for file, value in (
            ("memory.max", budget),
            ("memory.swap.max", 0),
            ("memory.oom.group", 1),
        ):
            control = leaf / file
            if not control.is_file():
                raise ValueError("missing " + file)
            control.write_text(str(value))
            if int(control.read_text()) != value:
                raise ValueError("unconfirmed " + file)
        result = run(argv, mib, seconds, enter)
        events = {
            key: int(n)
            for key, n in (
                line.split()
                for line in (leaf / "memory.events").read_text().splitlines()
            )
        }
        if events["oom"] or events["oom_kill"]:
            return {"Inconclusive": "Memory"}
        if (leaf / "cgroup.procs").read_text().strip():
            return {"Inconclusive": "leftover child processes"}
        return result
    finally:
        try:
            if (leaf / "cgroup.procs").read_text().strip():
                (leaf / "cgroup.kill").write_text("1")
        finally:
            leaf.rmdir()


if __name__ == "__main__":
    try:
        result = bounded(
            sys.argv[1], sys.argv[4:], int(sys.argv[2]), float(sys.argv[3])
        )
    except Exception as e:
        result = {"Inconclusive": str(e)}
    print(json.dumps(result))
    if isinstance(result, dict) and "Inconclusive" in result.get("verdict", result):
        sys.exit(2)
