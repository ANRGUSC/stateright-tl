"""Compositional proof: a certified contract for one follower, then explicit search over the cluster.

    compose.py smt F       contract and commit lemma proved by Z3 for all 64-bit indexes up to 2^64-2
    compose.py native F N  the same two facts by native enumeration, for indexes up to N
Option: --mutant=NAME. Output as in smt.py. README.md states the claims and why they compose.

A class of a follower is ((state, paused, inflight, active), matched >= committed).
"""
import ast
import sys

from model import confirm, native

LAST, COMMITTED, ACK, APPEND = 100, 101, 1, 8


def explore(f, init, states, edges):
    """Every abstract cluster: a sorted tuple of classes. Returns (count, None or a bad cluster)."""
    need = (f + 1) // 2  # followers that make a majority together with the leader
    step = {}
    for a, commits, b in edges:
        step.setdefault(a, []).append((commits, b))

    def good(s):
        return sum(b for _, b in s) >= need and f + 1 - sum(c[0] == 2 for c, _ in s) > (f + 1) // 2

    def commit(s):
        """committed grew: any follower may fall behind it, but the lemma keeps a majority."""
        out = {()}
        for c, b in s:
            out = {t + ((c, v),) for t in out for v in {b, False} if (c, v) in states}
        return {t for t in out if sum(b for _, b in t) >= need}
    todo = [()]
    for _ in range(f):
        todo = {tuple(sorted(t + (c,))) for t in todo for c in init}
    seen, todo, commits = set(todo), list(todo), {}
    while todo:
        s = todo.pop()
        if not good(s):
            return len(seen), s
        nxt = {(s, True)}  # the leader appends
        for i, a in enumerate(s):
            if i == 0 or s[i-1] != a:
                nxt |= {(tuple(sorted(s[:i] + (b,) + s[i+1:])), c) for c, b in step.get(a, ())}
        for t, may_commit in nxt:
            if may_commit and t not in commits:
                commits[t] = {tuple(sorted(u)) for u in commit(t)}
            for u in {t} | (commits[t] if may_commit else set()):
                if u not in seen:
                    seen.add(u)
                    todo.append(u)
    return len(seen), None


def lift(f, trace):
    """A cluster trace from one follower's trace [(_, last, have), event...]. The other followers
    store everything, and acknowledge an index when the environment needs it committed."""
    (_, last, have), *events = trace
    out = [last, have] + [last] * (f - 1)
    stored = last
    for kind, x, y in events:
        if kind == LAST:
            out.append(f"{f},{APPEND},{x},0")
        elif kind == COMMITTED:
            for i in range(1, (f + 1) // 2 + 1):
                out += [f"{i},0,{x},0"] * (x > stored) + [f"{i},{ACK},{x},0"]
            stored = max(stored, x)
        else:
            out.append(f"0,{kind},{x},{y}")
    return " ".join(map(str, out))


def lemma_trace(f, last, matched):
    """Give the followers the matched indexes that break the commit lemma, then append."""
    acks = [f"{i},{ACK},{m},0" for i, m in enumerate(matched[:f]) if m]
    return " ".join(map(str, [last, *matched[:f], *acks, f"{f},{APPEND},{last+1},0"]))


def by_enumeration(f, bound, mutant):
    out, *facts = native(mutant, "local", bound).splitlines()
    if out.startswith("FAIL"):
        return None, lift(f, ast.literal_eval(out[5:]))
    lemma = native(mutant, "lemma", f, bound).split()
    if lemma[0] == "FAIL":
        last, _, *matched = map(int, lemma[1:])
        return None, lemma_trace(f, last, matched)
    return [ast.literal_eval(x.replace("true", "True").replace("false", "False")) for x in facts], None


def by_proof(f, mutant):
    import contract  # needs z3
    facts, trace = contract.follower(mutant)
    if trace:
        return None, lift(f, trace)
    if facts:
        broken = contract.commit_lemma(f, mutant)
        if isinstance(broken, str):
            return broken, None
        if broken:
            return None, lemma_trace(f, *broken)
    return facts, None


def main(mode, f, *rest):
    rest = [str(r) for r in rest]
    mutant = next((r.split("=")[1] for r in rest if r.startswith("--mutant=")), "none")
    f = int(f)
    facts, trace = by_enumeration(f, int(rest[0]), mutant) if mode == "native" else by_proof(f, mutant)
    if trace:
        return confirm(mutant, f, trace)
    if isinstance(facts, str) or facts is None:
        return facts or "UNKNOWN the contract is not proved and no short violation of it was found"
    init, states, edges = facts
    n, bad = explore(f, init, states, edges)
    if bad:
        return f"UNKNOWN the contract allows the abstract cluster {bad}, which may be unreachable"
    scope = f" for indexes<={rest[0]}" if mode == "native" else ""
    return f"PASS unbounded{scope} abstract_states={n} classes={len(states)} class_edges={len(edges)}"


if __name__ == "__main__":
    out = main(*sys.argv[1:])
    if "smt" in sys.modules:
        q = sys.modules["smt"].Query
        out += f" queries={q.count} solver_ms={q.seconds*1e3:.0f}"
    print(out)
