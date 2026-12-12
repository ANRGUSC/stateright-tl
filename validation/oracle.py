"""Independent exponential subset oracle for the shared template family in TLC mode."""

from itertools import product, combinations
from compare import generated, rust, case, OPS


def subsets(xs):
    xs = list(xs)
    for i in range(1, len(xs) + 1):
        for part in combinations(xs, i):
            yield set(part)


def oracle(c):
    edges = c["edges"]
    start = set(c["init"])
    p, q = set(c["p"]), set(c.get("q", []))
    op = c.get("op", "F")
    states = start | {v for x, _, y in edges for v in [x, y]}

    def reach(initial, allowed, es=edges):
        marked = initial & allowed
        while True:
            more = {y for x, k, y in es if x in marked and y in allowed}
            if more <= marked:
                return marked
            marked |= more

    all_reached = reach(start, states)
    # Any prefix can extend fairly by visiting every edge of some bottom SCC.
    if op == "G":
        return all_reached <= p
    if op in ("U", "W", "R"):
        # Look for the first position where continuing to wait is impossible.
        wait = p - q if op != "R" else q - p
        bad = states - p - q if op != "R" else states - q
        if reach(start, wait | bad) & bad:
            return False
        if op != "U":
            return True
        op, p = "F", q
    # Reachable recurrent supports of a violating suffix.
    allowed = all_reached
    if op == "F":
        allowed = reach(start, states - p)
    if op == "GF":
        allowed -= p
    if op == "choice":
        allowed -= p | q
    if op == "lead":
        allowed = reach(all_reached & p, states - q)
    if op == "response":
        allowed = reach(all_reached & p, states)
    for part in subsets(allowed):
        if op == "FG" and part <= p:
            continue
        if op == "nested" and (not part & p or part <= q):
            continue
        if op == "response" and part <= q:
            continue
        inside = [
            (x, k, y)
            for x, k, y in edges
            if x in part and y in part and (op != "action" or k != c["label"])
        ]
        # A singleton always has a silent self-loop.
        if any(reach({v}, part, inside) != part for v in part):
            continue
        for sf, label in c.get("fair", []):
            enabled = {x for x, k, y in edges if k == label}
            needed = bool(part & enabled) if sf else part <= enabled
            if needed and not any(k == label for x, k, y in inside):
                break
        else:
            return False
    return True


def tiny():
    states = {0, 1}
    possible = list(product(states, states))
    for mask, init, pbits, kind in product(
        range(16), subsets(states), range(4), range(3)
    ):
        edges = [(x, x, y) for i, (x, y) in enumerate(possible) if (mask >> i) & 1]
        p = [v for v in states if (pbits >> v) & 1]
        for op in OPS:
            yield case(
                "tiny",
                edges,
                p,
                list(init),
                q=[1],
                label=0,
                op=op,
                fair=[] if not kind else [(kind == 2, 0)],
            )


def run(cases):
    for c, v in zip(cases, rust(cases), strict=True):
        if v != oracle(c):
            raise AssertionError((c, v))
    print(len(cases), "subset comparisons agree", flush=True)


if __name__ == "__main__":
    run(list(tiny()))
    run(list(generated(237, 10000)))
