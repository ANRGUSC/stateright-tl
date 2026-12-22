"""Build, test, benchmark and tabulate the unbounded experiment.

    python run.py [--quick] [--no-build] [--malachite CHECKOUT]

Writes proofs.csv (verdicts, invariants), counts.csv (Callgrind), results.csv (raw
timings) and the tables in README.md. --quick skips the long scaling cells and
writes only to target/unbounded.
"""
import argparse
import csv
import fcntl
from pathlib import Path
import random
import subprocess
import sys
import time

import z3

import build as b
from prove import Prover, candidates, prove
from systems import EXTRACTED, FULL, SMALL, System, exact, lit, spec

sys.path.insert(0, str(b.HERE.parent))
from measure import LOCK, Case, instructions, medians, quiet_once

METHODS = ("kind", "simple", "houdini", "spacer")
# name, sizes of the exhaustive history tree, N for the proof table, one shallow mutant scope
MODELS = [("ack", (3, 4), 8), ("allocation", (3, 3), 8), ("queue", (3, 4), 8), ("monitor", (3, 3), 8),
          ("lock", (4, 4), 8), ("malachite", (4, 4), 8), ("raft", (7, 4), 2**11 - 1), ("reno", (7, 4), 2**11 - 1)]


def write_csv(path, rows):
    with open(path, "w", newline="") as f:
        w = csv.DictWriter(f, rows[0])
        w.writeheader()
        w.writerows(rows)


# Encodings against native Rust
def evaluate(y, state, inputs):
    """(legal, fail, next state) of the encoding at one concrete point."""
    sub = [(v, lit(v, x)) for v, x in zip([*y.vars, *y.inputs], [*state, *inputs])]
    vals = [z3.simplify(z3.substitute(e, *sub)) for e in (y.legal, y.fail, *y.next)]
    as_int = [int(z3.is_true(v)) if z3.is_bool(v) else v.as_long() for v in vals]
    return as_int[0], as_int[1], as_int[2:]


def edge_check(y, before, action, after, bad):
    """One native edge. raft/reno report `bad` on the edge, the rest on states."""
    legal, fail, nxt = evaluate(y, before, y.input_values(action))
    assert legal and nxt == after, (y.name, before, action, after, nxt)
    if y.name not in EXTRACTED:
        _, fail, _ = evaluate(y, after, [0] * len(y.inputs))
    assert fail == bad, (y.name, before, action, bad)


def differential(name, scope):
    """Every history to a small depth, then long native walks at larger N."""
    n, depth = scope
    count = 0
    for mutant in (False, True):
        y = System(name, n, mutant)
        text = subprocess.check_output(y.native("free-tree", depth), text=True)
        tree = {}
        for line in text.splitlines():
            path, fields = line.split("|")
            *fields, bad = map(int, fields.split())
            tree[tuple(map(int, path.split()))] = fields, bool(bad)
        size = 2 * n if name == "malachite" else n + 1
        if name in EXTRACTED or name == "malachite":
            assert len(tree) == sum(size**d for d in range(depth + 1))
        if name != "malachite":     # the published depth-tagged binary must agree
            old = b.ROOT / "target/adaptive/release" / ("native-slices" if name in EXTRACTED else "adaptive-demo")
            args = [name, str(n + 1 if name in EXTRACTED else n), str(depth), str(int(mutant))]
            published = subprocess.check_output([old, "tree", *args], text=True)
            assert sorted(published.splitlines()) == sorted(text.splitlines())
        cache = {}
        for path, (fields, bad) in tree.items():
            if path:
                before = tree[path[:-1]][0]
                key = tuple(before), path[-1]
                if key not in cache:
                    edge_check(y, before, path[-1], fields, bad)
                    cache[key] = True
                count += 1
            if name == "malachite":     # depth-free oracle against the history oracle
                first = {}
                for a in path:
                    first.setdefault(a // 2, a % 2)
                assert fields[3:] == [sum(1 << i for i, v in first.items() if v == w) for w in (0, 1)]
    for big in {"queue": [16], "monitor": [16], "malachite": [13, 32, 64], "raft": [4095],
                "reno": [4095]}.get(name, [16, 32]):
        y = System(name, big)
        before = None
        for action, fields, bad in y.samples(15, 40 if name not in EXTRACTED else 6):
            if action is None:
                assert evaluate(y, fields, [0] * len(y.inputs))[2] is not None
                assert z3.is_true(z3.simplify(z3.substitute(y.init, *zip(y.vars, map(lit, y.vars, fields)))))
            else:
                edge_check(y, before, action, fields, bad)
                count += 1
            before = fields
    return count


def differential_u64(count):
    """raft/reno from arbitrary, boundary-heavy u64 states, in both build modes."""
    rng = random.Random(1)
    edges = [0, 1, 2, 3, 1024, 2048, 2**32, 2**54, 2**55, 2**62, 2**63 - 1, 2**63, FULL // 3, FULL // 3 + 1,
             FULL - 1, FULL]

    def u64():
        return rng.choice(edges) if rng.random() < .6 else rng.getrandbits(rng.choice([4, 12, 40, 64]))
    panics = 0
    for name in ("raft", "reno-raw"):
        y = System(name, FULL)
        rows = [[rng.getrandbits(1) if z3.is_bool(v) else u64() for v in [*y.vars, *y.inputs]]
                for _ in range(count)]
        base = name.split("-")[0]
        k = len(y.vars)
        for row, checked, wrapped in zip(rows, exact(base, rows, True), exact(base, rows, False), strict=True):
            sub = [(v, lit(v, x)) for v, x in zip([*y.vars, *y.inputs], row)]
            overflow = z3.is_true(z3.simplify(z3.substitute(y.overflow, *sub)))
            _, fail, nxt = evaluate(y, row[:k], row[k:])
            assert (checked is None) == overflow, row
            assert nxt == wrapped[:k], row
            assert bool(fail) == (overflow or not spec(base, row[:k], row[k:], wrapped)), row
            assert checked is None or checked == wrapped
            panics += overflow
    assert panics > 20
    return 2 * count


def replay(y, inputs, states):
    """Native states must match the model's at every step. Returns the bad flags."""
    actions = [y.action(i) for i in inputs]
    if y.name not in EXTRACTED:
        actions = actions[:-1]      # the property is on states, not edges
    rows = y.lines(subprocess.check_output(y.native("trace", *actions), text=True))
    assert [r[1] for r in rows][:len(states)] == states
    return [r[2] for r in rows]


def overflow_witness(y):
    """Overflow at the first domain where the proof breaks, run natively. For the
    extracted methods, ask for one whose wrapped result also breaks the property."""
    goal = z3.And(y.legal, y.overflow, y.bad if y.name != "reno" else True)
    inputs, states = Prover(y, 30).reach(goal, 3)
    base = y.name.split("-")[0]
    row = [*states[-1], *inputs[-1]]
    if y.name == "reno":
        return row, "the harness computes (a/2)*1024 itself, outside the extracted method", None
    [checked], [wrapped] = exact(base, [row], True), exact(base, [row], False)
    assert checked is None and not spec(base, states[-1], inputs[-1], wrapped)
    return row, "PANIC", wrapped


def isolated(y, method, seconds):
    """Run in its own process: Z3 4.15.4's Spacer sometimes dies with SIGSEGV."""
    cmd = [sys.executable, b.HERE / "prove.py", method, y.name, str(y.param), "--certify", "--seconds", str(seconds)]
    r = subprocess.run(cmd + ["--mutant"] * y.mutant, capture_output=True, text=True)
    if r.returncode < 0:
        return dict(verdict="CRASH")
    assert r.returncode == 0, r.stderr
    verdict, _, rest = r.stdout.strip().partition(" ")
    return dict(verdict=verdict, certified="certified=True" in rest)


def tests(quick):
    for name, scope, n in MODELS:
        print(f"  {name}: {differential(name, scope)} native edges match", flush=True)
    print(f"  raft/reno: {differential_u64(400 if quick else 3000)} arbitrary u64 calls match in both build modes")
    for name, _, n in MODELS:
        y = System(name, n)
        for what, goal in y.covers.items():     # not vacuous
            hit = Prover(y, 30).reach(goal, 12)
            assert hit, (name, what)
            assert not any(replay(y, *hit)[:-1 if name in EXTRACTED else None])
        # No certificate, and no method, may accept the mutant.
        m = System(name, n, True)
        cex = Prover(m, 30).reach(m.fail, 12)
        flags = replay(m, *cex)
        assert flags[-1] and not any(flags[:-1])
        limit = 3 if quick else 10
        verdicts = {e: prove(m, e, limit, kmax=12)["verdict"] for e in METHODS if e != "spacer"}
        verdicts["spacer"] = isolated(m, "spacer", limit)["verdict"]
        assert "PROVED" not in verdicts.values(), (name, verdicts)
        good = Prover(y, 30).houdini(candidates(y))
        assert Prover(y, 30).certify(good, 2)
        assert not Prover(m, 30).certify(good, 2)
        print(f"  {name} mutant: refuted by inputs {[m.action(i) for i in cex[0]]}, replayed; "
              + " ".join(f"{k}={v}" for k, v in verdicts.items()), flush=True)


# Proof table with invariants, and the exact overflow boundary
def short(n):
    if n < 2**12 + 1:
        return str(n)
    for base, text in ((FULL + 1, "2^64"), (2**55, "2^55"), (FULL // 3, "floor((2^64-1)/3)"), (FULL // 3 + 1, "floor((2^64-1)/3)+1")):
        if 0 <= base - n < 3:
            return text if base == n else f"{text}-{base - n}"
    return str(n)


BOUNDARY = [("raft", FULL - 1), ("reno", 2**55 - 1), ("reno-raw", FULL), ("reno-config", FULL // 3)]


def proofs(path, methods):
    rows = []
    for name, n in [(m, k) for m, _, k in MODELS] + BOUNDARY:
        y = System(name, n)
        for method in methods:
            if method == "spacer":
                r = isolated(y, method, 20)
                assert r["verdict"] != "REFUTED" and r.get("certified", True) or r["verdict"] == "UNKNOWN"
                rows.append(dict(model=name, param=n, method=method, verdict=r["verdict"], k="",
                                 certified=r.get("certified", ""), invariants=""))
                continue
            r = prove(y, method, 20)
            k, inv = r.get("k"), r.get("invariants") or []
            text, ok = r.get("detail", ""), ""
            if r["verdict"] == "PROVED":
                p = Prover(y, 60)
                ok = p.certify(inv, k, method == "simple")
                assert ok, (name, method)
                if method == "houdini":
                    inv = Prover(y, 60).minimize(inv, k)
                    assert Prover(y, 60).certify(inv, k)
                text = "; ".join(c.text for c in inv)
            assert r["verdict"] != "REFUTED"
            rows.append(dict(model=name, param=n, method=method, verdict=r["verdict"], certified=ok,
                             k="" if k is None else k, invariants=text))
            print(f"  {name} {short(n)} {method}: {r['verdict']} k={k} {text[:150]}", flush=True)
    for name, n in BOUNDARY:
        if n < FULL:
            row, checked, wrapped = overflow_witness(System(name, n + 1))
            rows.append(dict(model=name, param=n + 1, method="overflow", verdict="REFUTED", certified=True, k="",
                             invariants=f"state+input {row}: checked build {checked}; wrapping build {wrapped}"))
    write_csv(path, rows)


# Timing
def smt(name, n, method, seconds=30):
    return Case(f"{name}|{n}", method, [sys.executable, b.HERE / "prove.py", method, name, n, "--seconds", seconds],
                r"^PROVED", seconds + 5)


def bfs(name, n):
    cmd = System(name, n).native("bfs") if name not in SMALL else [b.ENGINE, "bfs", name, n, 1, 0]
    # exceeding 4 GB counts as infeasible, like exceeding 30 s
    return Case(f"{name}|{n}", "bfs", ["bash", "-c", 'ulimit -v 4000000; exec "$@"', "_", *cmd], r"^PASS", 30)


def bench(quick, path):
    masks = (8, 12, 16) if quick else (8, 12, 14, 16, 24, 32)
    packed = (8, 10) if quick else (6, 8, 10, 12, 16)
    sizes = dict(ack=masks, allocation=masks, lock=masks, queue=packed, monitor=packed,
                 malachite=(8, 12, 16) if quick else (8, 12, 14, 16, 32, 64),
                 raft=[2**k - 1 for k in ((8, 12) if quick else (8, 10, 11, 12, 13, 14, 15, 32, 55))] + [FULL - 1],
                 reno=[2**k - 1 for k in ((8, 12, 55) if quick else (8, 10, 11, 12, 13, 14, 15, 32, 55))])
    sizes["reno-raw"], sizes["reno-config"] = [FULL], [FULL // 3]
    reps, rows = 1 if quick else 3, []

    def timed(cases, stop=False):
        """measure.measure with one lock hold. With `stop`, cases are increasing
        sizes: end at the first failure, and run cells over 8 s only once."""
        with open(LOCK, "w") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            if stop:
                keep = []
                for c in cases:
                    rows.append(dict(quiet_once(c), rep=0))
                    if not rows[-1]["ok"]:
                        break
                    if rows[-1]["wall_ms"] < 8000:
                        keep.append(c)
                cases = keep
            for rep in range(int(stop), reps if cases else 0):
                k = rep % len(cases)
                rows.extend(dict(quiet_once(c), rep=rep) for c in cases[k:] + cases[:k])

    for name, ns in sizes.items():
        if name not in ("reno-raw", "reno-config"):
            cap = 2**12 if name in EXTRACTED else 12 if name == "allocation" else FULL
            timed([bfs(name, n) for n in ns if not quick or n <= cap], stop=True)
        cases = [smt(name, n, "houdini") for n in ns]
        if name in EXTRACTED:
            cases += [smt(name, n, e) for n in ns if n >= 2**32 or n < 2**11 for e in ("simple", "spacer")]
        elif not quick:
            cases += [smt(name, 8, e, 10) for e in ("kind", "simple", "spacer")]
        timed(cases)
        print(f"  measured {name}", flush=True)
    write_csv(path, rows)


def counts(path):
    """Callgrind instructions. CPU contention does not change these."""
    rows = []
    for c in [bfs("raft", 2**k - 1) for k in (8, 10, 11)] + [smt("raft", n, "houdini") for n in (255, FULL - 1)] \
            + [bfs("reno", 2**k - 1) for k in (8, 10, 11)] + [smt("reno", n, "houdini") for n in (255, 2**55 - 1)]:
        if c.method == "bfs":
            c.cmd = c.cmd[4:]       # count the checker, not bash
        name, n = c.case.split("|")
        rows.append(dict(model=name, param=n, method=c.method, instructions=instructions(c)))
        assert rows[-1]["instructions"], c
    write_csv(path, rows)


def table(proof_path, result_path, count_path):
    proof = list(csv.DictReader(open(proof_path)))
    out = ["| Model | N or largest input | " + " | ".join(METHODS) + " |", "|---" * 6 + "|"]
    by = {(r["model"], r["param"], r["method"]): r for r in proof}
    for name, n in dict.fromkeys((r["model"], r["param"]) for r in proof if r["method"] != "overflow"):
        cells = []
        for e in METHODS:
            r = by.get((name, n, e))
            if r is None:
                cells.append("-")
                continue
            cells.append((f"proved, k={r['k']}" if e != "spacer" else "proved") if r["verdict"] == "PROVED"
                         else r["verdict"].lower())
        out.append(f"| {name} | {short(int(n))} | " + " | ".join(cells) + " |")
    out += ["", "| Model | Invariants kept by Houdini, after deletion |", "|---|---|"]
    for r in proof:
        if r["method"] == "houdini" and (r["invariants"] or r["model"] == "raft"):
            text = r["invariants"].split("; ") if r["invariants"] else ["none needed"]
            shown = "; ".join(f"`{t}`" for t in text[:6]) + (f"; ... ({len(text)} in total)" if len(text) > 6 else "")
            out.append(f"| {r['model']} ({short(int(r['param']))}) | {shown.replace('|', chr(92) + '|')} |")
    out += ["", "| First failing domain | Native replay |", "|---|---|"]
    out += [f"| {r['model']} {short(int(r['param']))} | {r['invariants']} |" for r in proof if r["method"] == "overflow"]
    if not result_path.exists():
        return "\n".join(out + ["", "No timings yet: run `run.py`."])
    raw = list(csv.DictReader(open(result_path)))
    timed = [dict(r, ok=int(r["ok"]), wall_ms=float(r["wall_ms"] or 0)) for r in raw]
    med = medians(timed)
    last = {(r["case"], r["method"]): r["output"] for r in raw}
    reps = 1 + max(int(r["rep"]) for r in raw)
    dirty = sum(float(r["foreign_cpu_s"]) > .1 * float(r["wall_ms"]) / 1000 for r in raw)
    out += ["", f"Median wall ms, whole process, {reps} run(s) per cell (1 for BFS cells over 8 s). Another process used "
            f"more than 10% of a core in {dirty} of {len(raw)} runs. A dash was not run.", "",
            "| Model | N or largest input | BFS to fixpoint | BFS states | auto proof | k-ind | simple path | Spacer |",
            "|---|---:|---:|---:|---:|---:|---:|---:|"]
    for case in dict.fromkeys(r["case"] for r in sorted(raw, key=lambda r: int(r["case"].split("|")[1]))):
        name, n = case.split("|")
        cells = []
        for e in ("bfs", "houdini", "kind", "simple", "spacer"):
            v = med.get((case, e))
            text = last.get((case, e), "")
            why = ("over 30 s" if text == "TIMEOUT" else "crash" if e != "bfs" and not text
                   else "over 4 GB" if "memory allocation" in text else "unknown" if text.startswith("UNKNOWN")
                   else "FAILED")       # a wrong verdict or an error, not a resource limit
            cells.append("-" if v is None else why if v[0] is None else
                         f"{v[0]:,.0f}" + f" [{v[1]}/{v[2]}]" * (v[1] < v[2]))
            if e == "bfs":
                cells.append(text.split("states=")[1].split()[0] if "states=" in text else "-")
        out.append((name, f"| {name} | {short(int(n))} | " + " | ".join(cells) + " |"))
    head = [x for x in out if isinstance(x, str)]
    order = list(dict.fromkeys(r["case"].split("|")[0] for r in raw))
    out = head + [t for _, t in sorted((x for x in out if not isinstance(x, str)), key=lambda x: order.index(x[0]))]
    if count_path.exists():
        out += ["", "| Callgrind guest instructions | Largest input | Method | Millions |", "|---|---:|---|---:|"]
        out += [f"| {r['model']} | {short(int(r['param']))} | {r['method']} | {int(r['instructions'])/1e6:,.0f} |"
                for r in csv.DictReader(open(count_path))]
    return "\n".join(out)


def check_table():
    """A wrong verdict must not read like a resource limit, nor a partial success like a full one."""
    fields = ["case", "method", "rep", "ok", "wall_ms", "foreign_cpu_s", "output"]
    path = b.OUT / "check.csv"
    for runs, want in ((["FAIL [1]"], "FAILED"), (["memory allocation of 9 bytes failed"], "over 4 GB"),
                       (["TIMEOUT"], "over 30 s"), (["TIMEOUT", "PASS states=3"], "5 [1/2]")):
        write_csv(path, [dict(zip(fields, ("raft|7", "bfs", i, int(o.startswith("PASS")), 5, 0, o)))
                         for i, o in enumerate(runs)])
        text = table(b.HERE / "proofs.csv", path, b.OUT / "missing")
        assert f"| raft | 7 | {want} |" in text, text


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--quick", action="store_true")
    p.add_argument("--no-build", action="store_true")
    p.add_argument("--table", action="store_true", help="only render the tables from the committed CSVs")
    p.add_argument("--counts", action="store_true", help="only refresh proofs.csv and counts.csv, no timings")
    p.add_argument("--malachite", type=Path, default=b.ROOT.parent / "malachite")
    a = p.parse_args()
    folder = b.OUT if a.quick else b.HERE
    paths = [folder / f"{name}.csv" for name in ("proofs", "results", "counts")]
    if not a.table:
        if not a.no_build:
            b.build(a.malachite)
        start = time.time()
        print("Tests", flush=True)
        check_table()
        tests(a.quick)
        print(f"Proofs ({time.time() - start:.0f} s so far)", flush=True)
        proofs(paths[0], ("houdini",) if a.quick else METHODS)
        if not a.quick:
            counts(paths[2])
        if not a.counts:
            print(f"Benchmarks ({time.time() - start:.0f} s so far)", flush=True)
            bench(a.quick, paths[1])
        print(f"Done in {time.time() - start:.0f} s\n", flush=True)
        if a.counts:
            return
    text = table(*paths)
    print(text)
    if not a.quick:     # refresh the README between its markers
        readme = b.HERE / "README.md"
        head, rest = readme.read_text().split("<!-- table -->")
        readme.write_text(head + "<!-- table -->\n" + text + "\n<!-- end -->" + rest.split("<!-- end -->")[1])


if __name__ == "__main__":
    main()
