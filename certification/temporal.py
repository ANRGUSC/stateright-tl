"""Generate an independently checked truth-vector proof for a graph/1 instance."""

from pathlib import Path
import itertools, json, sys, subprocess, tempfile
from check import here, nat
from product import bits


def boolean(b):
    if type(b) is not bool:
        raise ValueError("expected Boolean")
    return str(b).lower()


def vector(xs):
    return "[" + ",".join(map(boolean, xs)) + "]"


def vertex(v):
    return f"({v[0]},{vector(v[1])})"


def vertices(vs):
    return "[" + ",".join(map(vertex, vs)) + "]"


def layers(domain, edges, count):
    # Each layer removes transient vertices and requests without a matching
    # internal response. Use transitive closure for small independent fixtures.
    d = list(domain)
    while d:
        active = set(d)
        reach = {s: {s} | {t for t, _, _ in edges[s] if t in active} for s in d}
        for k in d:
            for s in d:
                if k in reach[s]:
                    reach[s].update(reach[k])
        groups = sorted(
            set(map(frozenset, reach.values())), key=lambda c: (len(c), min(c))
        )
        rank = {s: groups.index(reach[s]) for s in d}
        keep = []
        missing = []
        for k in range(len(groups)):
            inner = [
                (s, req, resp)
                for s in d
                if rank[s] == k
                for t, req, resp in edges[s]
                if rank.get(t) == k
            ]
            requests = set().union(*(req for _, req, _ in inner))
            responses = set().union(*(resp for _, _, resp in inner))
            if inner and not requests - responses:
                raise ValueError("reachable accepting component")
            miss = min(requests - responses, default=0)
            missing.append(miss)
            keep.extend(sorted({s for s, req, _ in inner if miss not in req}))
        if len(keep) >= len(d):
            raise ValueError("no progress")
        yield rank, missing, keep
        d = keep


def emit(g):
    if g["schema"] != "stateright.graph/1":
        raise ValueError("schema")
    forms = []
    for i, node in enumerate(g["formula"]):
        op = node[0]
        if op == "const":
            term = ("const", boolean(node[1]))
        elif op == "atom":
            term = ("atom", i)
        else:
            args = [forms[nat(j)] for j in node[1:]]
            op = {
                "not": "neg",
                "and": "both",
                "X": "next",
                "U": "until",
                "R": "release",
                "or": "or",
            }[op]
            if len(args) != (1 if op in ("next", "neg") else 2):
                raise ValueError("arity")
            if op in ("release", "or"):
                term = (
                    "neg",
                    (
                        "until" if op == "release" else "both",
                        ("neg", args[0]),
                        ("neg", args[1]),
                    ),
                )
            else:
                term = (op, *args)
        forms.append(term)
    goal = forms[nat(g["root"])]
    slots = [goal]
    for f in forms:
        if f[0] == "next" and f[1] not in slots:
            slots.append(f[1])
        if f[0] == "until" and f not in slots:
            slots.append(f)
        if f[0] == "neg" and f[1][0] == "until" and f[1] not in slots:
            slots.append(f[1])
    if len(slots) > 10:
        raise ValueError("pilot vector limit")

    def lean(f):
        if f[0] in ("atom", "const"):
            return f"(.{f[0]} {f[1]})"
        return "(." + f[0] + " " + " ".join(lean(a) for a in f[1:]) + ")"

    def delta(f, a, b):
        op = f[0]
        if op == "atom":
            return f[1] in a
        if op == "const":
            return f[1] == "true"
        if op == "neg":
            return not delta(f[1], a, b)
        if op == "both":
            return delta(f[1], a, b) and delta(f[2], a, b)
        if op == "next":
            return b[slots.index(f[1])]
        return delta(f[2], a, b) or (delta(f[1], a, b) and b[slots.index(f)])

    fs = g["fairness"]
    n = len(fs)
    size = len(g["states"])
    roots = list(map(nat, g["initial"]))
    if not roots or max(roots) >= size or len(g["edges"]) != size:
        raise ValueError("bad model")
    rows = []
    py = []
    for i, row in enumerate(g["edges"]):
        if not row:
            raise ValueError("missing completion")
        line = []
        succ = []
        for k, e in enumerate(row):
            to = nat(e["to"])
            if to >= size:
                raise ValueError("target")
            atoms = [
                j
                for j, node in enumerate(g["formula"])
                if node[0] == "atom" and bits(node[2][i], len(row))[k]
            ]
            req = []
            resp = []
            for j, f in enumerate(fs):
                en = bits(f["enabled"], size)[i]
                take = bits(f["taken"][i], len(row))[k]
                strong = f["strong"]
                boolean(strong)
                if en or not strong:
                    req.append(j)
                if take or (not strong and not en):
                    resp.append(j)
            line.append(f"⟨{to},{atoms},⟨{req},{resp}⟩⟩")
            succ.append((to, atoms, req, resp))
        rows.append("[" + ",".join(line) + "]")
        py.append(succ)
    vectors = list(itertools.product([False, True], repeat=len(slots)))
    domain = list(dict.fromkeys((s, b) for s in roots for b in vectors if not b[0]))
    seen = set(domain)
    edges = {}
    for v in domain:
        if len(domain) > 4096:
            raise ValueError("pilot domain limit")
        s, now = v
        edges[v] = []
        for t, a, req, resp in py[s]:
            for future in vectors:
                if tuple(delta(f, a, future) for f in slots) != now:
                    continue
                dest = (t, future)
                if dest not in seen:
                    domain.append(dest)
                    seen.add(dest)
                done = [
                    j + n
                    for j, f in enumerate(slots)
                    if f[0] != "until" or not now[j] or delta(f[2], a, future)
                ]
                edges[v].append(
                    (dest, req + list(range(n, n + len(slots))), resp + done)
                )
    source = [
        (here / f).read_text()
        for f in ("Certificate.lean", "Streett.lean", "Temporal.lean", "Feasible.lean")
    ]
    source.append(f"""
namespace Instance
open Certificate.Streett Certificate.Temporal
set_option maxHeartbeats 100000000
set_option maxRecDepth 16384
def table : List (List Step) := [{",".join(rows)}]
def b : Board := ⟨{roots},{n},fun i => table[i]?.getD []⟩
def goal : F := {lean(goal)}
def fs : List F := [{",".join(map(lean,slots))}]
def d : List V := {vertices(domain)}
""")
    path = g["fair_path"]
    start = nat(path["start"])
    hops = [(nat(s), nat(k)) for s, k in path["prefix"] + path["cycle"]]
    entry = len(path["prefix"])
    if entry >= len(hops) or hops[0][0] != start:
        raise ValueError("invalid trace")
    # Decrease until the next response or until entering a permanently quiet cycle.
    ranks = []
    for j in range(n):
        targets = [i for i, (s, k) in enumerate(hops) if j in py[s][k][3]]
        recurring = [i for i in targets if i >= entry]
        ranks.append(
            [
                min(
                    [k - i for k in targets if k >= i]
                    + [len(hops) + k - entry - i for k in recurring],
                    default=max(0, entry - i),
                )
                for i in range(len(hops))
            ]
            if recurring
            else [max(0, entry - i) for i in range(len(hops))]
        )
    source.append(f"""
def distances : List (List Nat) := {ranks}
def tour : Walk := ⟨{hops},{entry},fun j i => ((distances[j]?.getD [])[i]?).getD 0⟩
theorem nonvacuous : ∃ s w, Run b s w ∧ Fair b.count (fun i => (w i).label) :=
  ⟨_,_,feasible (t:=tour) (b:=b) (by decide +kernel)⟩
#print axioms nonvacuous
""")
    steps = []
    for i, (rank, missing, keep) in enumerate(layers(domain, edges, n + len(slots))):
        pairs = ",".join(f"({vertex(v)},{k})" for v, k in rank.items())
        source.append(f"""
def map{i} : List (V × Nat) := [{pairs}]
def absent{i} : List Nat := {missing}
def r{i} : Round := ⟨fun s => (map{i}.lookup s).getD 0,fun j => absent{i}[j]?.getD 0,{vertices(keep)}⟩
""")
        steps.append(f"r{i}")
    source.append(f"""
def rounds : List Round := [{",".join(steps)}]
theorem verified (s w) (h : Run b s w)
    (fair : Fair b.count (fun i => (w i).label)) : Holds w 0 goal :=
  universal (fs:=fs) (d:=d) (rs:=rounds)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) s w h fair
#print axioms verified
end Instance
""")
    print(
        len(slots),
        "slots",
        len(domain),
        "product states",
        len(steps),
        "rounds",
        flush=True,
    )
    return "\n".join(source)


if __name__ == "__main__":
    source = emit(json.loads(Path(sys.argv[1]).read_text()))
    with tempfile.TemporaryDirectory() as d:
        path = Path(sys.argv[2]) if len(sys.argv) > 2 else Path(d, "TemporalProof.lean")
        path.write_text(source)
        subprocess.run(["lean", str(path)], check=True, timeout=300)
