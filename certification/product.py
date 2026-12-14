"""Generate a rank and missing recurrence witness for a small product."""

from pathlib import Path
import json, sys, tempfile, subprocess
from check import nat, here


def bits(xs, n):
    if len(xs) != n or any(type(x) != bool for x in xs):
        raise ValueError("acceptance bit vector")
    return xs


def emit(data):
    if data["schema"] != "stateright.product/1":
        raise ValueError("product schema")
    n = len(data["strong"])
    if any(bits(data["strong"], n)):
        raise ValueError("strong fairness needs Streett decomposition")
    rows = []
    for row in data["rows"]:
        enabled = bits(row["enabled"], n)
        edges = []
        for e in row["edges"]:
            take = bits(e["taken"], n)
            hits = [j for j in range(n) if not enabled[j] or take[j]]
            edges.append((nat(e["to"]), hits))
        rows.append(edges)
    # Independent transitive closure for small proof fixtures. A proper
    # descendant SCC has a strictly smaller forward reachability set.
    reach = [{i} | {t for t, _ in r} for i, r in enumerate(rows)]
    for k in range(len(rows)):
        for s in reach:
            if k in s:
                s.update(reach[k])
    classes = sorted(set(map(frozenset, reach)), key=lambda c: (len(c), min(c)))
    rank = [classes.index(s) for s in reach]
    missing = []
    for c in range(len(classes)):
        candidates = set(range(n))
        cyclic = False
        for i, r in enumerate(rows):
            if rank[i] == c:
                for t, hits in r:
                    if rank[t] == c:
                        cyclic = True
                        candidates.difference_update(hits)
        if cyclic and not candidates:
            raise ValueError("accepting component")
        missing.append(min(candidates, default=0))
    source = "\n".join(
        (here / f).read_text() for f in ("Certificate.lean", "Acceptance.lean")
    )
    return source + f"""
open Certificate
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
def graph : Product := ⟨{n},{rows}⟩
def ranks : List Nat := {rank}
def missing : List Nat := {missing}
def rank (s : Nat) := ranks[s]?.getD 0
def miss (s : Nat) := missing[s]?.getD 0
theorem certificate : rejects graph rank miss := by decide +kernel
theorem emptyLanguage (x labels) : ¬ Accepting graph x labels :=
  noAccept certificate x labels
#print axioms emptyLanguage
"""


if __name__ == "__main__":
    source = emit(json.loads(Path(sys.argv[1]).read_text()))
    if len(sys.argv) > 2:
        Path(sys.argv[2]).write_text(source)
    with tempfile.TemporaryDirectory() as d:
        p = Path(d, "Product.lean")
        p.write_text(source)
        subprocess.run(["lean", str(p)], check=True)
        p.write_text(
            source.replace("rank (s : Nat) := ranks[s]?.getD 0", "rank (_ : Nat) := 0")
        )
        result = subprocess.run(["lean", str(p)], text=True, stdout=subprocess.PIPE)
        if not result.returncode or "false" not in result.stdout.lower():
            raise AssertionError(result.stdout)
        print("rejected constant rank")
