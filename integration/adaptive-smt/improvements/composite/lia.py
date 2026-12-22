"""Exact translation of the lowered bit-vector terms to linear integer arithmetic.

Bit-blasting 64-bit order chains such as a <= b < c <= d is slow, while a simplex solver sees them directly.
A w-bit term becomes an integer in [0, 2^w) and wrapping is explicit, so nothing is assumed about overflow.
Constants keep their names. The caller must assert 0 <= v < 2^w for each. Unknown operators are rejected.
"""
import z3

memo = {}  # id: (bit-vector term, kept alive so that the id stays valid, translation)
BOOL = {z3.Z3_OP_ULEQ: lambda a, b: a <= b, z3.Z3_OP_ULT: lambda a, b: a < b, z3.Z3_OP_UGEQ: lambda a, b: a >= b,
        z3.Z3_OP_UGT: lambda a, b: a > b, z3.Z3_OP_EQ: lambda a, b: a == b, z3.Z3_OP_DISTINCT: z3.Distinct,
        z3.Z3_OP_AND: z3.And, z3.Z3_OP_OR: z3.Or, z3.Z3_OP_NOT: z3.Not, z3.Z3_OP_IMPLIES: z3.Implies,
        z3.Z3_OP_ITE: z3.If}


def translate(root):
    todo = [root]
    while todo:
        e = todo.pop()
        if e.get_id() not in memo:
            missing = [c for c in e.children() if c.get_id() not in memo]
            if missing:
                todo += [e, *missing]
            else:
                memo[e.get_id()] = e, convert(e, [memo[c.get_id()][1] for c in e.children()])
    return memo[root.get_id()][1]


def convert(e, a):
    op = e.decl().kind()
    if z3.is_bool(e):
        if op in BOOL:
            return BOOL[op](*a)
        if not a:
            return e
    elif z3.is_bv_value(e):
        return z3.IntVal(e.as_long())
    elif op == z3.Z3_OP_UNINTERPRETED and not a:
        return z3.Int(e.decl().name())
    elif op == z3.Z3_OP_ITE:
        return z3.If(*a)
    elif op == z3.Z3_OP_ZERO_EXT:
        return a[0]
    elif op == z3.Z3_OP_CONCAT and len(a) == 2 and z3.is_int_value(a[0]):
        return a[0] * (1 << e.arg(1).size()) + a[1]
    elif op == z3.Z3_OP_BADD and len(a) == 2:
        x, size = a[0] + a[1], 1 << e.size()
        return z3.If(x >= size, x - size, x)
    elif op == z3.Z3_OP_BSUB and len(a) == 2:
        return z3.If(a[0] >= a[1], a[0] - a[1], a[0] - a[1] + (1 << e.size()))
    elif op == z3.Z3_OP_EXTRACT and e.params() == [e.arg(0).size() - 1] * 2:
        return z3.If(a[0] >= 1 << e.params()[0], z3.IntVal(1), z3.IntVal(0))
    elif op in (z3.Z3_OP_BUDIV, z3.Z3_OP_BUDIV_I) and z3.is_bv_value(e.arg(1)) and e.arg(1).as_long():
        return a[0] / a[1]
    raise ValueError(f"no integer translation for {e.decl()}")
