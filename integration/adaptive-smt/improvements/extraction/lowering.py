"""Lower a checked subset of Rust methods to Z3 terms. See README.md for the API.

Every value carries its declared Rust type, every operation that can panic adds a
guard, and any syntax without a handler raises Unsupported(construct, line).
The input is assumed to be accepted by rustc: borrow and exhaustiveness rules are
relied on, types are re-checked.
"""
import re
from typing import Any, NamedTuple

import tree_sitter_rust
from tree_sitter import Language, Parser
import z3

INTS = {f"{s}{b}": (b, s == "i") for s in "ui" for b in (8, 16, 32, 64, 128)}
INTS |= {"usize": (64, False), "isize": (64, True)}  # 64-bit targets only
T, F = z3.BoolVal(True), z3.BoolVal(False)


class Unsupported(ValueError):
    def __init__(self, node, why):
        self.why, self.line = why, node.start_point[0] + 1 if node else 0
        super().__init__(f"line {self.line}: {why}" + (f": {' '.join(text(node).split())[:70]}" if node else ""))


class Val(NamedTuple):
    """ty: an INTS key, bool, unit, never, lit (literal without a type yet), opaque,
    ("enum", name), ("struct", name) or ("opt", type)."""
    ty: Any
    v: Any = None


class Fn(NamedTuple):
    owner: Any
    name: str
    node: Any
    trait: str
    cfg: tuple


UNIT, NEVER = Val("unit"), Val("never")


def text(n):
    return n.text.decode()


def field(n, key):
    x = n.child_by_field_name(key)
    if x is None:
        raise Unsupported(n, f"{n.type} without {key}")
    return x


def kids(n):
    return [c for c in n.named_children if c.type not in ("line_comment", "block_comment")]


def conj(a, b):
    return b if z3.is_true(a) else a if z3.is_true(b) else F if z3.is_false(a) or z3.is_false(b) else z3.And(a, b)


def negate(a):
    return F if z3.is_true(a) else T if z3.is_false(a) else z3.Not(a)


class Program:
    """Index of the items in some Rust files. Only items with one definition resolve."""

    def __init__(self, sources, features=(), ignored_macros=()):
        self.features, self.ignored = set(features), set(ignored_macros)
        self.items = {k: {} for k in ("enum", "struct", "type", "const", "fn")}
        self.impls, self.consts, self.removed = {}, {}, {}
        self.used = {}  # ordered set of (kind, key), so the native build gets exactly this
        for src in sources:
            data = src if isinstance(src, bytes) else src.encode()
            root = Parser(Language(tree_sitter_rust.language())).parse(data).root_node
            if root.has_error:
                raise ValueError("Rust parse error")
            self.scan(root, None, "")

    def scan(self, body, owner, trait):
        attrs = []
        for n in kids(body):
            if n.type == "attribute_item":
                attrs.append(text(n))
                continue
            cfg = tuple(a for a in attrs if a.startswith("#[cfg") and not a.startswith("#[cfg_attr"))
            kind = n.type.removesuffix("_item").replace("function", "fn")
            if n.type == "impl_item":
                typ = text(field(n, "type"))
                tr = n.child_by_field_name("trait")
                self.scan(field(n, "body"), typ, text(tr) if tr else "")
            elif kind in self.items:
                name = text(field(n, "name"))
                item = Fn(owner, name, n, trait, cfg) if kind == "fn" else (owner, n, attrs, cfg)
                self.items[kind].setdefault((owner, name), []).append(item)
                if kind == "fn":
                    self.impls.setdefault(owner, []).append(item)
            attrs = []

    def methods(self, owner):
        return self.impls.get(owner, [])

    def has(self, kind, name, owner=None):
        return (owner, name) in self.items[kind]

    def get(self, kind, name, at, owner=None):
        found = self.items[kind].get((owner, name), [])
        at = at or (found[0].node if found and kind == "fn" else None)
        if len(found) != 1:
            raise Unsupported(at, f"{'ambiguous' if found else 'unknown'} {kind} {name}")
        for c in found[0][-1]:
            m = re.fullmatch(r'#\[cfg\(feature = "([^"]+)"\)\]', c)
            if not m or m[1] not in self.features:
                raise Unsupported(at, f"{kind} under {c}")
        self.used[kind, (owner, name)] = found[0]
        return found[0]

    def type(self, n, owner=None):
        """Declared type, or Unsupported."""
        s = text(n)
        if n.type == "reference_type":
            if any(c.type == "mutable_specifier" for c in n.children):
                raise Unsupported(n, "&mut outside a receiver")
            return self.type(field(n, "type"), owner)
        if n.type == "unit_type":
            return "unit"
        if s == "Self" and owner:
            s = owner
        if s in INTS or s == "bool":
            return s
        if n.type == "type_identifier":
            if self.has("type", s):
                return self.type(field(self.get("type", s, n)[1], "type"))
            if self.has("enum", s):
                self.variants(s, n)
                return "enum", s
            if self.has("struct", s):
                self.fields(s, n)
                return "struct", s
        raise Unsupported(n, f"type {s}")

    def variants(self, name, at):
        """Names in order and the #[default] one. Terms hold the position, not the discriminant."""
        _, node, attrs, _ = self.get("enum", name, at)
        names, default, pending = [], None, ""
        for c in kids(field(node, "body")):
            if c.type == "attribute_item":
                pending += text(c)
                continue
            if c.child_by_field_name("body") or "cfg" in pending:
                raise Unsupported(at, f"enum {name} with payload or cfg")
            names.append(text(field(c, "name")))
            if pending == "#[default]":
                default = names[-1]
            pending = ""
        derives = " ".join(attrs)
        return names, default if "Default" in derives else None, "PartialEq" in derives

    def fields(self, name, at):
        """Types of the modelled fields. A field of unsupported type is removed from the struct,
        so the state is a projection, and any code that names the field is rejected."""
        _, node, _, _ = self.get("struct", name, at)
        body = node.child_by_field_name("body")
        if node.child_by_field_name("type_parameters") or body is None or body.type != "field_declaration_list":
            raise Unsupported(at, f"generic, unit or tuple struct {name}")
        out = {}
        for c in kids(body):
            if c.type == "attribute_item":
                raise Unsupported(at, f"attribute on a field of {name}")
            key = text(field(c, "name"))
            try:
                out[key] = self.type(field(c, "type"), name)
            except Unsupported as e:
                self.removed[name, key] = e.why
        return out

    def const(self, name, at, owner=None):
        _, node, _, _ = self.get("const", name, at, owner)
        if (owner, name) not in self.consts:
            low = Lower(self)
            low.owner = owner
            ty = self.type(field(node, "type"), owner)
            v = low.coerce(low.expr(field(node, "value"), ty), ty, node)
            if not z3.is_true(z3.simplify(low.guard())):
                raise Unsupported(node, "constant that may panic")
            self.consts[owner, name] = v
        return self.consts[owner, name]


class Lower:
    """One symbolic execution. `path` is the condition for control to be here. Effects are
    merged with ite(path, new, old). A return moves its path into `returned`."""

    def __init__(self, program):
        self.p, self.path, self.guards = program, T, []
        self.scopes, self.owner, self.stack = [{}], None, []
        self.ret, self.ret_ty, self.returned = NEVER, "unit", F

    # ---- values
    def guard(self):
        return z3.And(*self.guards) if self.guards else T

    def require(self, ok):
        if not z3.is_false(self.path) and not z3.is_true(ok):
            self.guards.append(ok if z3.is_true(self.path) else z3.Implies(self.path, ok))

    def coerce(self, x, ty, at):
        if x.ty == "never" or ty == "opaque":
            return x if x.ty == "never" else Val("opaque")
        if x.ty == "lit" and ty in INTS:
            bits, signed = INTS[ty]
            lo, hi = (-(1 << bits-1), (1 << bits-1)-1) if signed else (0, (1 << bits)-1)
            if not lo <= x.v <= hi:
                raise Unsupported(at, f"literal outside {ty}")
            return Val(ty, z3.BitVecVal(x.v, bits))
        if x.ty != ty or ty == "lit":
            raise Unsupported(at, f"untyped literal" if x.ty == "lit" else f"type mismatch {x.ty} / {ty}")
        return x

    def merge(self, c, a, b, at, want=None):
        if a.ty == "never" or b.ty == "never":
            return b if a.ty == "never" else a
        if a.ty == "lit" or b.ty == "lit":
            ty = b.ty if a.ty == "lit" else a.ty
            ty = want if ty == "lit" else ty
            a, b = self.coerce(a, ty, at), self.coerce(b, ty, at)
        if a.ty != b.ty:
            raise Unsupported(at, f"type mismatch {a.ty} / {b.ty}")
        if a is b or z3.is_true(c) or a.ty in ("unit", "opaque"):
            return a
        if z3.is_false(c):
            return b
        if a.ty[0] == "struct":
            return Val(a.ty, {k: self.merge(c, x, b.v[k], at) for k, x in a.v.items()})
        if a.ty[0] == "opt":
            return Val(a.ty, (z3.If(c, a.v[0], b.v[0]), z3.If(c, a.v[1], b.v[1])))
        return a if a.v.eq(b.v) else Val(a.ty, z3.If(c, a.v, b.v))

    def rejoin(self, saved):
        self.path = conj(saved, negate(self.returned))

    # ---- places
    def place(self, n):
        """(scope, variable, field names), or None when n is not a plain place."""
        path = []
        while n.type in ("field_expression", "parenthesized_expression") or (
                n.type == "unary_expression" and n.children[0].type == "*"):
            if n.type == "field_expression":
                path.insert(0, text(field(n, "field")))
                n = field(n, "value")
            else:
                n = kids(n)[0]
        if n.type in ("self", "identifier"):
            for s in reversed(self.scopes):
                if text(n) in s:
                    return s, text(n), path
        return None

    def store(self, place, new, at, guarded=True):
        scope, name, path = place

        def put(old, path):
            if path:
                return Val(old.ty, old.v | {path[0]: put(self.select(old, path[0], at), path[1:])})
            if not guarded:
                return new
            x = self.coerce(new, new.ty if old.ty == "uninit" and new.ty != "lit" else old.ty, at)
            return x if old.ty == "uninit" or x.ty == "never" else self.merge(self.path, x, old, at)
        scope[name] = put(scope[name], path)

    def select(self, x, key, at):
        if x.ty[0] != "struct" or key not in x.v:
            raise Unsupported(at, f"field of unsupported {self.p.removed.get((x.ty[1], key), x.ty)}")
        return x.v[key]

    # ---- expressions
    def expr(self, n, want=None):
        h = getattr(self, "x_" + n.type, None)
        if h is None:
            raise Unsupported(n, n.type)
        return h(n, want)

    def bool(self, n):
        x = self.expr(n)
        if x.ty != "bool":
            raise Unsupported(n, f"{x.ty} as a condition")
        return x.v

    def x_boolean_literal(self, n, want):
        return Val("bool", z3.BoolVal(text(n) == "true"))

    def x_integer_literal(self, n, want):
        m = re.fullmatch(r"(0x[0-9a-fA-F_]+?|0o[0-7_]+|0b[01_]+|[0-9][0-9_]*)([ui](?:8|16|32|64|128|size))?", text(n))
        if not m:
            raise Unsupported(n, "integer literal")
        s = m[1].replace("_", "")
        x = Val("lit", int(s, {"0x": 16, "0o": 8, "0b": 2}.get(s[:2], 10)))
        return self.coerce(x, m[2], n) if m[2] else x

    x_negative_literal = lambda self, n, want: self.neg(self.expr(kids(n)[0]), n)
    x_unit_expression = lambda self, n, want: UNIT
    x_parenthesized_expression = lambda self, n, want: self.expr(kids(n)[0], want)
    x_else_clause = x_parenthesized_expression

    def x_identifier(self, n, want):
        place = self.place(n)
        if place:
            x = place[0][place[1]]
            if x.ty == "uninit":
                raise Unsupported(n, "uninitialized variable")
            return x
        if self.p.has("const", text(n)):
            return self.p.const(text(n), n)
        raise Unsupported(n, "unknown name")

    x_self = x_identifier

    def x_field_expression(self, n, want):
        return self.select(self.expr(field(n, "value")), text(field(n, "field")), n)

    def resolve(self, owner, n):
        """Self or a type alias at the head of a path."""
        if owner == "Self":
            return self.owner
        if self.p.has("type", owner):
            ty = self.p.type(field(self.p.get("type", owner, n)[1], "type"))
            return ty if isinstance(ty, str) else ty[1]
        return owner

    def x_scoped_identifier(self, n, want):
        owner, name = text(field(n, "path")), text(field(n, "name"))
        owner = self.resolve(owner, n)
        if owner in INTS and name in ("MAX", "MIN", "BITS"):
            bits, signed = INTS[owner]
            if name == "BITS":
                return self.coerce(Val("lit", bits), "u32", n)
            v = (1 << bits - signed) - 1 if name == "MAX" else -(1 << bits-1) if signed else 0
            return self.coerce(Val("lit", v), owner, n)
        if self.p.has("enum", owner):
            names = self.p.variants(owner, n)[0]
            if name in names:
                return Val(("enum", owner), z3.BitVecVal(names.index(name), 8))
        if self.p.has("const", name, owner):
            return self.p.const(name, n, owner)
        raise Unsupported(n, "unknown path")

    def x_reference_expression(self, n, want):
        if any(c.type == "mutable_specifier" for c in n.children):
            raise Unsupported(n, "&mut borrow")
        return self.expr(field(n, "value"), want)

    def neg(self, x, n):
        if x.ty == "lit":
            return Val("lit", -x.v)
        if x.ty not in INTS or not INTS[x.ty][1]:
            raise Unsupported(n, f"negation of {x.ty}")
        self.require(x.v != (1 << INTS[x.ty][0]-1))
        return Val(x.ty, -x.v)

    def x_unary_expression(self, n, want):
        op, x = n.children[0].type, self.expr(kids(n)[0], want)
        if op == "-":
            return self.neg(x, n)
        if op == "*":  # shared references are values here
            return x
        x = self.coerce(x, want if x.ty == "lit" else x.ty, n)
        if x.ty == "bool":
            return Val("bool", negate(x.v))
        if x.ty in INTS:
            return Val(x.ty, ~x.v)
        raise Unsupported(n, f"! on {x.ty}")

    def x_binary_expression(self, n, want):
        l, op, r = field(n, "left"), text(field(n, "operator")), field(n, "right")
        if op in ("&&", "||"):
            a, saved = self.bool(l), self.path
            self.path = conj(saved, a if op == "&&" else negate(a))
            b = self.bool(r)
            self.rejoin(saved)
            return Val("bool", z3.And(a, b) if op == "&&" else z3.Or(a, b))
        if op in ("==", "!=", "<", "<=", ">", ">=", "<<", ">>"):
            shift = op in ("<<", ">>")
            return self.binary(op, self.expr(l, want if shift else None), self.expr(r), n, want)
        return self.binary(op, self.expr(l, want), self.expr(r, want), n, want)

    def binary(self, op, a, b, n, want=None):
        if op in ("<<", ">>"):
            a = self.coerce(a, want if a.ty == "lit" else a.ty, n)
            if a.ty not in INTS or b.ty not in INTS and b.ty != "lit":
                raise Unsupported(n, f"{op} on {a.ty}, {b.ty}")
            bits, signed = INTS[a.ty]
            if b.ty == "lit":
                self.require(z3.BoolVal(0 <= b.v < bits))
                y = z3.BitVecVal(b.v, bits)
            else:  # a negative signed count is a huge unsigned one, so this rejects it too
                self.require(z3.ULT(b.v, bits))
                y = self.resize(b, bits)
            return Val(a.ty, a.v << y if op == "<<" else a.v >> y if signed else z3.LShR(a.v, y))
        ty = b.ty if a.ty == "lit" else a.ty
        ty = want if ty == "lit" else ty
        a, b = self.coerce(a, ty, n), self.coerce(b, ty, n)
        if "never" in (a.ty, b.ty):
            raise Unsupported(n, "diverging operand")
        x, y = a.v, b.v
        if op in ("==", "!="):
            if ty != "bool" and ty not in INTS and not (ty[0] == "enum" and self.p.variants(ty[1], n)[2]):
                raise Unsupported(n, f"{op} on {ty}")
            return Val("bool", x == y if op == "==" else x != y)
        if ty == "bool" and op in ("&", "|", "^"):
            return Val("bool", {"&": z3.And, "|": z3.Or, "^": z3.Xor}[op](x, y))
        if ty not in INTS:
            raise Unsupported(n, f"operator {op} on {ty}")
        bits, s = INTS[ty]
        if op in ("<", "<=", ">", ">="):
            f = {"<": (z3.ULT, x < y), "<=": (z3.ULE, x <= y), ">": (z3.UGT, x > y), ">=": (z3.UGE, x >= y)}[op]
            return Val("bool", f[1] if s else f[0](x, y))
        if op in ("&", "|", "^"):
            return Val(ty, x & y if op == "&" else x | y if op == "|" else x ^ y)
        ok, v = self.arith(op, x, y, bits, s, n)
        self.require(ok)
        return Val(ty, v)

    @staticmethod
    def arith(op, x, y, bits, s, n):
        """(does not panic, wrapped result)"""
        if op == "+":
            ok = z3.BVAddNoOverflow(x, y, s)
            return z3.And(ok, z3.BVAddNoUnderflow(x, y)) if s else ok, x + y
        if op == "-":
            return z3.And(z3.BVSubNoOverflow(x, y), z3.BVSubNoUnderflow(x, y, True)) if s else z3.UGE(x, y), x - y
        if op == "*":
            ok = z3.BVMulNoOverflow(x, y, s)
            return z3.And(ok, z3.BVMulNoUnderflow(x, y)) if s else ok, x * y
        if op in ("/", "%"):
            if s:
                ok = z3.And(y != 0, z3.Not(z3.And(x == (1 << bits-1), y == -1)))
                return ok, x / y if op == "/" else z3.SRem(x, y)
            return y != 0, z3.UDiv(x, y) if op == "/" else z3.URem(x, y)
        raise Unsupported(n, f"operator {op}")

    def resize(self, x, bits):
        have, signed = INTS[x.ty]
        if bits <= have:
            return z3.Extract(bits-1, 0, x.v) if bits < have else x.v
        return z3.SignExt(bits-have, x.v) if signed else z3.ZeroExt(bits-have, x.v)

    def x_type_cast_expression(self, n, want):
        t = field(n, "type")
        ty = want if text(t) == "_" else self.p.type(t, self.owner)
        x = self.expr(field(n, "value"))
        if ty not in INTS or not (x.ty in INTS or x.ty in ("lit", "bool")):
            raise Unsupported(n, f"cast from {x.ty} to {ty}")
        if x.ty == "lit":
            return self.coerce(x, ty, n)
        bits = INTS[ty][0]
        if x.ty == "bool":
            return Val(ty, z3.If(x.v, z3.BitVecVal(1, bits), z3.BitVecVal(0, bits)))
        return Val(ty, self.resize(x, bits))

    # ---- statements
    def x_block(self, n, want):
        if any(c.type == "label" for c in n.children):
            raise Unsupported(n, "labeled block")
        self.scopes.append({})
        value, dead, items = UNIT, False, kids(n)
        for i, c in enumerate(items):
            if c.type == "empty_statement":
                continue
            if c.type == "let_declaration":
                x = self.let(c)
            else:
                # A trailing if/match is wrapped in expression_statement but has no semicolon.
                stmt = c.type == "expression_statement"
                tail = i == len(items)-1 and not (stmt and c.children[-1].type == ";")
                x = self.expr(kids(c)[0] if stmt else c, want if tail else None)
                if tail:
                    value = x
            dead |= x.ty == "never"
        self.scopes.pop()
        return NEVER if dead else value

    def let(self, n):
        pat, t = field(n, "pattern"), n.child_by_field_name("type")
        ty = self.p.type(t, self.owner) if t else None
        value, other = n.child_by_field_name("value"), n.child_by_field_name("alternative")
        if value is None:
            if pat.type != "identifier":
                raise Unsupported(n, "deferred pattern")
            self.scopes[-1][text(pat)] = Val("uninit")
            return UNIT
        x = self.expr(value, ty)
        x = self.coerce(x, ty or x.ty, n)
        cond, names = self.pattern(pat, x)
        if other:
            saved, self.path = self.path, conj(self.path, negate(cond))
            if self.block_diverges(other):
                raise Unsupported(n, "let-else that falls through")
            self.rejoin(conj(saved, cond))
        elif not z3.is_true(cond):
            raise Unsupported(n, "refutable let")
        self.scopes[-1].update(names)
        return x if x.ty == "never" else UNIT

    def block_diverges(self, n):
        return self.expr(n).ty != "never"

    def x_assignment_expression(self, n, want):
        left = field(n, "left")
        if left.type == "_" or text(left) == "_":
            raise Unsupported(n, "wildcard assignment")
        place = self.place(left)
        if place is None:
            raise Unsupported(n, "assignment target")
        old = place[0][place[1]]
        for k in place[2]:
            old = self.select(old, k, n)
        x = self.expr(field(n, "right"), old.ty)
        self.store(place, x, n)
        return UNIT

    def x_compound_assignment_expr(self, n, want):
        left, place = field(n, "left"), self.place(field(n, "left"))
        if place is None:
            raise Unsupported(n, "assignment target")
        y = self.expr(field(n, "right"))  # primitives evaluate the right side first
        x = self.expr(left)
        self.store(place, self.binary(text(field(n, "operator"))[:-1], x, y, n), n)
        return UNIT

    def x_return_expression(self, n, want):
        x = self.coerce(self.expr(kids(n)[0], self.ret_ty) if kids(n) else UNIT, self.ret_ty, n)
        if x.ty != "never":
            self.ret = self.merge(self.path, x, self.ret, n)
            self.returned = self.path if z3.is_false(self.returned) else z3.Or(self.returned, self.path)
            self.path = F
        return NEVER

    def x_macro_invocation(self, n, want):
        name = text(field(n, "macro"))
        if name in ("panic", "unreachable", "unimplemented", "todo"):
            self.require(F)
            self.path = F
            return NEVER
        if name in self.p.ignored:
            tokens = [c for c in n.children if c.type == "token_tree"][0].children[1:-1]
            if all(c.type in ("string_literal", "identifier", "self", ".", ",") for c in tokens):
                return UNIT
            raise Unsupported(n, f"macro {name}! with a computed argument")
        raise Unsupported(n, f"macro {name}!")

    def x_let_condition(self, n, want):
        cond, names = self.pattern(field(n, "pattern"), self.expr(field(n, "value")))
        self.scopes[-1].update(names)
        return Val("bool", cond)

    def x_if_expression(self, n, want):
        self.scopes.append({})
        c = field(n, "condition")
        if any(d.type == "let_condition" for d in descend(c)) and c.type != "let_condition":
            raise Unsupported(c, "let chain")
        cond = self.bool(c)
        saved = self.path
        self.path = conj(saved, cond)
        a = self.expr(field(n, "consequence"), want)
        self.scopes.pop()
        self.rejoin(conj(saved, negate(cond)))
        other = n.child_by_field_name("alternative")
        b = self.expr(other, want) if other else UNIT
        self.rejoin(saved)
        return self.merge(cond, a, b, n, want)

    def x_match_expression(self, n, want):
        x, saved = self.expr(field(n, "value")), self.path
        x = self.coerce(x, x.ty, n)
        rest, results = T, []
        for arm in kids(field(n, "body")):
            if arm.type != "match_arm":
                raise Unsupported(arm, arm.type)
            if any(c.type == "attribute_item" for c in arm.children):
                raise Unsupported(arm, "attribute on a match arm")
            pat = field(arm, "pattern")
            test = pat.child_by_field_name("condition")
            cond, names = self.pattern(pat.children[0], x)
            self.scopes.append(names)
            self.rejoin(conj(saved, conj(rest, cond)))
            if test:
                g = self.bool(test)
                cond, self.path = conj(cond, g), conj(self.path, g)
            results.append((cond, self.expr(field(arm, "value"), want)))
            self.scopes.pop()
            rest = conj(rest, negate(cond))
        self.rejoin(saved)
        value = results[-1][1]
        for cond, v in reversed(results[:-1]):
            value = self.merge(cond, v, value, n, want)
        return value

    def pattern(self, n, x):
        """(matches, bindings)"""
        s = text(n)
        if s == "_":
            return T, {}
        if s == "None" and x.ty[0] == "opt":
            return negate(x.v[0]), {}
        if n.type == "identifier" and not s[0].isupper():
            if self.p.has("const", s):
                raise Unsupported(n, "lower-case constant pattern")
            return T, {s: self.coerce(x, x.ty, n)}
        if n.type == "identifier" and not self.p.has("const", s):
            raise Unsupported(n, "unknown name in a pattern")  # rustc would bind it
        if n.type in ("identifier", "scoped_identifier", "integer_literal", "negative_literal", "boolean_literal"):
            return self.binary("==", x, self.expr(n), n).v, {}
        if n.type == "or_pattern":
            parts = [self.pattern(c, x) for c in kids(n) or n.children[::2]]
            if any(b for _, b in parts) or len(parts) != 2:
                raise Unsupported(n, "or-pattern with bindings")
            return z3.Or(parts[0][0], parts[1][0]), {}
        if n.type == "range_pattern" and len(n.children) == 3 and n.children[1].type == "..=":
            lo, hi = (self.expr(n.children[i]) for i in (0, 2))
            return z3.And(self.binary(">=", x, lo, n).v, self.binary("<=", x, hi, n).v), {}
        if n.type == "tuple_struct_pattern" and text(field(n, "type")) == "Some" and x.ty[0] == "opt":
            cond, names = self.pattern(kids(n)[1] if len(kids(n)) == 2 else n.children[2], Val(x.ty[1], x.v[1]))
            return conj(x.v[0], cond), names
        raise Unsupported(n, f"pattern {n.type}")

    def x_struct_expression(self, n, want):
        name = text(field(n, "name"))
        name = self.resolve(name, n)
        if not self.p.has("struct", name):
            raise Unsupported(n, f"unknown struct {name}")
        types, out = self.p.fields(name, n), {}
        for c in kids(field(n, "body")):
            if c.type == "base_field_initializer":
                base = self.expr(kids(c)[0])
                if base.ty != ("struct", name):
                    raise Unsupported(c, "struct base")
                out = base.v | out
                continue
            if c.type not in ("field_initializer", "shorthand_field_initializer") or len(
                    [k for k in kids(c) if k.type == "attribute_item"]):
                raise Unsupported(c, c.type)
            short = c.type == "shorthand_field_initializer"
            key = text(kids(c)[0]) if short else text(field(c, "field"))
            if key not in types:
                raise Unsupported(c, f"field of unsupported {self.p.removed[name, key]}")
            ty = types[key]
            out[key] = self.coerce(self.expr(kids(c)[0] if short else field(c, "value"), ty), ty, c)
        if out.keys() != types.keys():
            raise Unsupported(n, "incomplete struct")
        return Val(("struct", name), {k: out[k] for k in types})

    # ---- calls
    def x_call_expression(self, n, want):
        f, args = field(n, "function"), kids(field(n, "arguments"))
        if f.type == "field_expression":
            return self.method(n, field(f, "value"), text(field(f, "field")), args)
        if f.type == "identifier":
            return self.invoke(self.p.get("fn", text(f), n), args, None, n)
        if f.type != "scoped_identifier":
            raise Unsupported(n, f"call through {f.type}")
        owner, name = text(field(f, "path")), text(field(f, "name"))
        owner = self.resolve(owner, n)
        if owner in ("cmp", "std::cmp", "core::cmp") and name in ("min", "max") and len(args) == 2:
            return self.int_method(name, self.expr(args[0], want), [self.expr(args[1], want)], n, want)
        if owner in INTS and name in ("from", "try_from") and len(args) == 1:
            x = self.expr(args[0])
            if x.ty not in INTS or INTS[x.ty][1] or INTS[owner][1]:
                raise Unsupported(n, f"{owner}::{name} from {x.ty}")
            v, wide = Val(owner, self.resize(x, INTS[owner][0])), INTS[owner][0] >= INTS[x.ty][0]
            if name == "from":
                if not wide:
                    raise Unsupported(n, "narrowing from")
                return v
            return Val(("opt", owner), (T if wide else z3.ULE(x.v, (1 << INTS[owner][0])-1), v.v))
        if self.p.has("enum", owner) and name == "default" and not args:
            names, default, _ = self.p.variants(owner, n)
            if default:
                return Val(("enum", owner), z3.BitVecVal(names.index(default), 8))
        if self.p.has("fn", name, owner):
            fn = self.p.get("fn", name, n, owner)
            if any(c.type == "self_parameter" for c in kids(field(fn.node, "parameters"))):
                raise Unsupported(n, "receiver passed as an argument")
            return self.invoke(fn, args, None, n)
        raise Unsupported(n, f"call to {text(f)}")

    def method(self, n, recv, name, args):
        x = self.expr(recv)
        if x.ty[0] in ("struct", "enum"):
            # Do not evaluate a computed receiver twice.
            return self.invoke(self.p.get("fn", name, n, x.ty[1]), args, recv if self.place(recv) else x, n)
        if x.ty[0] == "opt":
            valid, v = x.v
            if name in ("is_some", "is_none") and not args:
                return Val("bool", valid if name == "is_some" else negate(valid))
            if name in ("unwrap", "expect"):
                if any(a.type != "string_literal" for a in args):
                    raise Unsupported(n, "computed expect message")
                self.require(valid)
                return Val(x.ty[1], v)
            if name == "unwrap_or":
                return self.merge(valid, Val(x.ty[1], v), self.expr(args[0], x.ty[1]), n)
        if x.ty == "lit" or x.ty in INTS:
            return self.int_method(name, x, [self.expr(a, None if x.ty == "lit" else x.ty) for a in args], n)
        raise Unsupported(n, f"method {name} on {x.ty}")

    def int_method(self, name, x, args, n, want=None):
        types = {a.ty for a in [x, *args]} - {"lit"}
        ty = types.pop() if types else want
        if ty not in INTS or types:
            raise Unsupported(n, f"method {name} on {ty}")
        x, args = self.coerce(x, ty, n), [self.coerce(a, ty, n) for a in args]
        a, (bits, s) = x.v, INTS[ty]

        def le(p, q):
            return p <= q if s else z3.ULE(p, q)
        if len(args) == 0 and name == "unsigned_abs" and s:
            return Val("u" + ty[1:], z3.If(a < 0, -a, a))
        if len(args) == 2 and name == "clamp":
            lo, hi = args[0].v, args[1].v
            self.require(le(lo, hi))
            return Val(ty, z3.If(le(lo, a), z3.If(le(a, hi), a, hi), lo))
        if len(args) == 1:
            b = args[0].v
            if name in ("min", "max"):
                return Val(ty, z3.If(le(a, b), *((a, b) if name == "min" else (b, a))))
            if name == "abs_diff" and not s:
                return Val(ty, z3.If(le(a, b), b - a, a - b))
            if name == "div_ceil" and not s:
                self.require(b != 0)
                return Val(ty, z3.If(z3.URem(a, b) != 0, z3.UDiv(a, b) + 1, z3.UDiv(a, b)))
            kind, _, op = name.partition("_")
            op = {"add": "+", "sub": "-", "mul": "*", "div": "/", "rem": "%"}.get(op)
            if op and kind in ("checked", "wrapping", "saturating"):
                ok, v = self.arith(op, a, b, bits, s, n)
                if kind == "checked":
                    return Val(("opt", ty), (ok, v))
                if kind == "wrapping" and op in "+-*":
                    return Val(ty, v)
                if kind == "saturating" and op in "+-*" and not s:
                    return Val(ty, z3.If(ok, v, z3.BitVecVal(0 if op == "-" else -1, bits)))
        raise Unsupported(n, f"method {name}/{len(args)} on {ty}")

    def invoke(self, fn, args, recv, at):
        """Call a source function. args are nodes, or Vals from Component.call."""
        node = fn.node
        if fn in self.stack:
            raise Unsupported(at, "recursion")
        if node.child_by_field_name("type_parameters") or any(c.type == "where_clause" for c in node.children):
            raise Unsupported(node, "generic function")
        if any(m.type != "const" for c in node.children if c.type == "function_modifiers" for m in c.children):
            raise Unsupported(node, "function modifier")
        params, scope, mutable = kids(field(node, "parameters")), {}, False
        if params and params[0].type == "self_parameter":
            me = params.pop(0)
            marks = [c.type for c in me.children]
            if ":" in marks:
                raise Unsupported(me, "typed receiver")
            mutable = "&" in marks and "mutable_specifier" in marks
        elif recv is not None:
            raise Unsupported(at, "associated function called as a method")
        if len(params) != len(args):
            raise Unsupported(at, "argument count")
        place = None
        if recv is not None:  # before the arguments: a by-value receiver is copied first
            place = None if isinstance(recv, Val) else self.place(recv)
            scope["self"] = recv if isinstance(recv, Val) else self.expr(recv)
        for p, a in zip(params, args):
            if p.type != "parameter" or field(p, "pattern").type not in ("identifier", "_"):
                raise Unsupported(p, "parameter pattern")
            try:
                ty = self.p.type(field(p, "type"), fn.owner)
            except Unsupported:
                ty = "opaque"
            if ty == "opaque" and not isinstance(a, Val) and all(
                    d.type in ("unit_expression", "reference_expression", "identifier") for d in descend(a)):
                x = Val("opaque")
            else:
                x = a if isinstance(a, Val) else self.expr(a, ty)
            scope[text(field(p, "pattern"))] = self.coerce(x, ty, p)
        ret = node.child_by_field_name("return_type")
        ret_ty = self.p.type(ret, fn.owner) if ret else "unit"

        saved = (self.path, self.scopes, self.owner, self.ret, self.ret_ty, self.returned)
        self.scopes, self.owner, self.ret, self.ret_ty, self.returned = [scope], fn.owner, NEVER, ret_ty, F
        self.stack.append(fn)
        tail = self.coerce(self.expr(field(node, "body"), ret_ty), ret_ty, node)
        value = self.merge(self.returned, self.ret, tail, node)
        self.stack.pop()
        self.path, self.scopes, self.owner, self.ret, self.ret_ty, self.returned = saved
        self.self_after = scope.get("self") if mutable else recv
        if place and mutable:  # the callee already guarded its writes with our path
            self.store(place, scope["self"], at, guarded=False)
        return value


def descend(n):
    yield n
    for c in n.named_children:
        yield from descend(c)


class Component:
    """Methods of one struct, over flat states {"matched": term, "ins.count": term, ...}."""

    def __init__(self, program, name):
        self.p, self.name = program, name
        self.ty = program.type(Parser(Language(tree_sitter_rust.language())).parse(
            f"type X = {name};".encode()).root_node.children[0].child_by_field_name("type"))

    def flat(self, x, prefix=""):
        if x.ty[0] == "struct":
            return {k: t for f, y in x.v.items() for k, t in self.flat(y, f"{prefix}{f}.").items()}
        return {} if x.ty in ("opaque", "unit", "never") else {prefix[:-1]: x.v}

    def build(self, ty, leaf, prefix=""):
        """A value of type ty whose scalars are leaf(dotted name, type)."""
        if ty[0] == "struct":
            return Val(ty, {f: self.build(t, leaf, f"{prefix}{f}.") for f, t in self.p.fields(ty[1], None).items()})
        return Val(ty) if ty in ("opaque", "unit") else Val(ty, leaf(prefix[:-1], ty))

    def scalars(self, ty=None):
        out = {}
        self.build(ty or self.ty, lambda k, t: out.setdefault(k, t))
        return out

    def params(self, method):
        """[(name, type)] where the type of an ignored parameter is opaque."""
        out = []
        for p in kids(field(self.p.get("fn", method, None, self.name).node, "parameters")):
            if p.type == "parameter":
                try:
                    ty = self.p.type(field(p, "type"), self.name)
                except Unsupported:
                    ty = "opaque"
                out.append((text(field(p, "pattern")), ty))
        return out

    def fresh(self, prefix):
        """(symbolic state, constraint that enums hold a variant)"""
        types = self.scalars()
        state = {k: term(f"{prefix}.{k}", t) for k, t in types.items()}
        return state, z3.And(T, *(self.in_domain(state[k], t) for k, t in types.items()))

    def in_domain(self, x, ty):
        return z3.ULT(x, len(self.p.variants(ty[1], None)[0])) if ty[0] == "enum" else T

    def call(self, method, state, args=()):
        """(new state, return, guard). state is None for associated functions. The other
        two results are meaningful only where guard holds: elsewhere the debug build panics.
        A struct argument or return is a flat dict, None stands for an ignored argument."""
        low, fn = Lower(self.p), self.p.get("fn", method, None, self.name)
        vals = [Val("opaque") if a is None or ty == "opaque" else
                self.build(ty, lambda k, t, a=a: const(a[k] if k else a, t))
                for a, (_, ty) in zip(args, self.params(method), strict=True)]
        me = None if state is None else self.build(self.ty, lambda k, t: const(state[k], t))
        ret = low.invoke(fn, vals, me, fn.node)
        after = {} if me is None else self.flat(low.self_after)
        ret = self.flat(ret) if ret.ty[0] == "struct" else ret.v
        return ({k: z3.simplify(v) for k, v in after.items()},
                {k: z3.simplify(v) for k, v in ret.items()} if isinstance(ret, dict) else
                None if ret is None else z3.simplify(ret), z3.simplify(low.guard()))


def bits(ty):
    return 8 if ty[0] == "enum" else INTS[ty][0]


def term(name, ty):
    return z3.Bool(name) if ty == "bool" else z3.BitVec(name, bits(ty))


def const(x, ty):
    """Python int/bool or term to a term of the declared width."""
    if not z3.is_expr(x):
        return z3.BoolVal(bool(x)) if ty == "bool" else z3.BitVecVal(int(x), bits(ty))
    if (ty == "bool") != z3.is_bool(x) or ty != "bool" and x.size() != bits(ty):
        raise ValueError(f"term {x} is not a {ty}")
    return x
