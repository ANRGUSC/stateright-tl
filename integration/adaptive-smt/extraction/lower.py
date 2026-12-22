"""Load pinned Rust source and lower its selected method ASTs to Z3 terms."""
from hashlib import sha256
from pathlib import Path
import subprocess
import tree_sitter_rust
from tree_sitter import Language, Parser

# repo, commit, path, file digest, impl type, roots
PINS = {
    "raft": ("tikv/raft-rs", "b7a2521ac2fb5a68fab382eb62145f29ae1f4163",
             "src/tracker/progress.rs",
             "5b56fd9bd3ae6f36a3d0d1027f8c5e47993f85ffb17fff9834e18a9568f491b3",
             "Progress", ("maybe_update",)),
    "reno": ("smoltcp-rs/smoltcp", "9061cfcd2806fba9c4e8352140ebc61fbe14ae24",
             "src/socket/tcp/congestion/reno.rs",
             "5be17386cc63326b1bcc5357b53737b10a6b25b7538ccda17a5a1919a020f50c",
             "Reno", ("on_loss", "on_rto")),
}


def fetch(folder):
    folder.mkdir(parents=True, exist_ok=True)
    for name, (repo, rev, path, digest, _, _) in PINS.items():
        dest = folder / (name + ".rs")
        if not dest.exists():
            cache = folder / name
            if not (cache / ".git").exists():
                subprocess.run(["git", "init", "-q", cache], check=True)
            subprocess.run(["git", "-C", cache, "fetch", "-q", "--depth=1",
                            f"https://github.com/{repo}.git", rev], check=True)
            data = subprocess.check_output(["git", "-C", cache, "show", rev + ":" + path])
            if sha256(data).hexdigest() != digest:
                raise ValueError("source digest mismatch")
            dest.write_bytes(data)
        methods(folder, name)


def field(node, key):
    item = node.child_by_field_name(key)
    if item is None:
        raise ValueError(f"missing {key} in {node.type}")
    return item


def text(node):
    return node.text.decode()


def methods(folder, name):
    _, _, _, digest, typ, roots = PINS[name]
    data = (folder / (name + ".rs")).read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError("unsupported source revision")
    root = Parser(Language(tree_sitter_rust.language())).parse(data).root_node
    if root.has_error:
        raise ValueError("Rust parse error")
    available = {}
    for impl in root.named_children:
        if impl.type == "impl_item" and text(field(impl, "type")) == typ:
            for fn in field(impl, "body").named_children:
                if fn.type == "function_item":
                    available.setdefault(text(field(fn, "name")), []).append(fn)
    selected = {}

    def visit(fn_name):
        if fn_name in selected:
            return
        fn, = available[fn_name]
        selected[fn_name] = fn
        stack = [field(fn, "body")]
        while stack:
            child = stack.pop()
            if child.type == "call_expression":
                fun = field(child, "function")
                if fun.type == "field_expression" and field(fun, "value").type == "self":
                    visit(text(field(fun, "field")))
            stack.extend(child.named_children)
    for fn_name in roots:
        visit(fn_name)
    return selected


class Lower:
    """Symbolically execute the pinned unsigned methods. Reject unsupported syntax."""
    def __init__(self, functions, state):
        import z3
        self.z = z3
        self.functions = functions
        self.state = state.copy()
        self.locals = {}
        self.guards = []
        self.active = z3.BoolVal(True)

    def call(self, name, *args):
        fn = self.functions[name]
        params = field(fn, "parameters").named_children
        if params[0].type != "self_parameter":
            raise ValueError("expected receiver")
        old = self.locals
        self.locals = dict(zip([text(field(p, "pattern")) for p in params[1:]], args, strict=True))
        result = self.block(field(fn, "body"))
        self.locals = old
        return result

    def block(self, block):
        result = None
        for node in block.named_children:
            if node.type in ("line_comment", "empty_statement"):
                continue
            if node.type == "expression_statement":
                node, = node.named_children
            if node.type == "let_declaration":
                key = text(field(node, "pattern"))
                self.locals[key] = self.expr(field(node, "value"))
            elif node.type == "assignment_expression":
                key = self.key(field(node, "left"))
                self.state[key] = self.z.If(self.active, self.expr(field(node, "right")), self.state[key])
            elif node.type == "if_expression":
                if node.child_by_field_name("alternative") is not None:
                    raise ValueError("unsupported else")
                saved, env = self.active, self.locals.copy()
                self.active = self.z.And(saved, self.expr(field(node, "condition")))
                self.block(field(node, "consequence"))
                self.active, self.locals = saved, env
            else:
                result = self.expr(node)
        return result

    def key(self, n):
        if n.type != "field_expression" or field(n, "value").type != "self":
            raise ValueError("expected self field")
        return text(field(n, "field"))

    def expr(self, n):
        z = self.z
        if n.type == "identifier":
            return self.locals[text(n)]
        if n.type == "boolean_literal":
            return z.BoolVal(text(n) == "true")
        if n.type == "integer_literal":
            return z.BitVecVal(int(text(n)), 64)
        if n.type == "field_expression":
            return self.state[self.key(n)]
        if n.type == "parenthesized_expression":
            return self.expr(n.named_children[0])
        if n.type == "unary_expression" and n.children[0].type == "!":
            return z.Not(self.expr(n.named_children[0]))
        if n.type == "binary_expression":
            a, op, b = n.children
            x, y = self.expr(a), self.expr(b)
            op = text(op)
            if op == "<":
                return z.ULT(x, y)
            if op in ("+", "*", ">>"):
                if op == ">>":
                    ok, value = z.ULT(y, 64), z.LShR(x, y)
                elif op == "+":
                    ok, value = z.BVAddNoOverflow(x, y, False), x+y
                else:
                    ok, value = z.BVMulNoOverflow(x, y, False), x*y
                self.guards.append(z.Implies(self.active, ok))
                return value
        if n.type == "call_expression":
            fun = field(n, "function")
            receiver, method = field(fun, "value"), text(field(fun, "field"))
            args = [self.expr(a) for a in field(n, "arguments").named_children]
            if receiver.type == "self":
                return self.call(method, *args)
            x = self.expr(receiver)
            y, = args
            if method == "min":
                return z.If(z.ULT(x, y), x, y)
            if method == "max":
                return z.If(z.UGT(x, y), x, y)
            if method == "saturating_add":
                return z.If(z.ULT(x+y, x), z.BitVecVal(-1, 64), x+y)
        raise ValueError(f"unsupported expression {text(n)}")
