"""Write native Rust around the exact text of every extracted method, and build it."""
import os
import subprocess

from components import HERE, MUTANTS, SPECS, TARGET, attempt, coverage, program, source, types
from lowering import Component, Unsupported, field, kids, text, INTS

BIN = TARGET / "release/extraction-native"


# Every sequence of up to 8 operations, for capacities 0 to 3: the stub used under Progress
# must agree with the real Inflights on count, capacity, full() and panics.
STUB_CHECK = """#[allow(unused, clippy::all)]
mod real { %s
pub fn view(x: &Inflights) -> (usize, usize, bool) { (x.count, x.cap, x.full()) } }
fn check_stub() -> usize {
    fn go(a: &real::Inflights, b: &raft::Inflights, next: u64, left: u32) -> usize {
        assert_eq!(real::view(a), (b.count, b.cap, b.full()));
        if left == 0 { return 1; }
        (0..3).map(|op| {
            let (mut a, mut b) = (a.clone(), *b);
            let run = |f: &mut dyn FnMut()| catch_unwind(AssertUnwindSafe(f)).is_ok();
            let (x, y) = match op {
                0 => (run(&mut || a.add(next)), run(&mut || b.add(next))),
                1 => (run(&mut || a.free_first_one()), run(&mut || b.free_first_one())),
                _ => (run(&mut || a.reset()), run(&mut || b.reset())),
            };
            assert_eq!(x, y);
            1 + if x { go(&a, &b, next + 1, left - 1) } else { 0 }
        }).sum()
    }
    (0..4).map(|cap| go(&real::Inflights::new(cap), &raft::Inflights::new(cap), 1, 8)).sum()
}"""


def rust(ty):
    return ty if isinstance(ty, str) and ty != "unit" else "()" if ty == "unit" else ty[1]


def module(name, p, types, events):
    """Only what the lowering touched while handling the extracted methods is emitted."""
    done = [(owner, m) for (owner, m, _), e in coverage(p, types).items() if e is None]
    p.used.clear()
    p.consts.clear()
    for owner, m in done:
        attempt(p, owner, p.get("fn", m, None, owner))
    out = [f"macro_rules! {m} {{ ($($t:tt)*) => {{}}; }}" for m in sorted(p.ignored)]
    impls, stubs = {}, set()
    for (kind, (owner, key)), item in p.used.items():
        if kind == "fn":
            impls.setdefault(owner, []).append(text(item.node))
            for q in kids(field(item.node, "parameters")):
                if q.type == "parameter":
                    try:
                        p.type(field(q, "type"), owner)
                    except Unsupported:
                        stubs |= {text(field(q, "type")).lstrip("&").strip()}
        elif kind == "const":
            impls.setdefault(owner, []).append(text(item[1]))
        elif kind == "struct":
            fields = p.fields(key, None)
            derive = "Clone, Copy, Debug, Hash, PartialEq, Eq"
            out.append(f"#[derive({derive})]\npub struct {key} {{ {', '.join(f'pub {f}: {rust(t)}' for f, t in fields.items())} }}")
            out.append(f"impl Io for {key} {{ fn load(t: &mut Tokens) -> Self {{ Self {{ "
                       f"{', '.join(f'{f}: Io::load(t)' for f in fields)} }} }}\n"
                       f"fn dump(&self, out: &mut String) {{ {' '.join(f'self.{f}.dump(out);' for f in fields)} }} }}")
        elif kind == "enum":
            names, default, _ = p.variants(key, None)
            out.append(f"#[derive(Clone, Copy, Debug, Hash, PartialEq, Eq{', Default' if default else ''})]\n{text(item[1])}")
            out.append(f"impl Io for {key} {{ fn load(t: &mut Tokens) -> Self {{ [{', '.join(f'{key}::{v}' for v in names)}]"
                       "[t.next().unwrap().parse::<usize>().unwrap()] }\n"
                       "fn dump(&self, out: &mut String) { *out += match self { "
                       + " ".join(f'{key}::{v} => " {i}",' for i, v in enumerate(names)) + " } } }")
        else:
            out.append(text(item[1]))
    out += [f"type {s} = ();" for s in sorted(stubs)]
    for owner, bodies in impls.items():
        out.append("\n".join(bodies) if owner is None else f"impl {owner} {{\n" + "\n".join(bodies) + "\n}")
    arms = []
    for owner, m in done:
        fn, c = p.get("fn", m, None, owner), Component(p, owner)
        params = [q for q in kids(field(fn.node, "parameters")) if q.type == "parameter"]
        loads, args = "", []
        for i, (q, (_, ty)) in enumerate(zip(params, c.params(m), strict=True)):
            loads += f"let a{i} = {'()' if ty == 'opaque' else f'<{rust(ty)} as Io>::load(t)'}; "
            args.append(("&" if field(q, "type").type == "reference_type" else "") + f"a{i}")
        me = any(k.type == "self_parameter" for k in kids(field(fn.node, "parameters")))
        arms.append(f'"{owner}::{m}" => {{ let s = {f"{owner}::load(t)" if me else "()"}; {loads}'
                    f'attempt(s, |{"s" if me else "_"}| {"s." if me else owner + "::"}{m}({", ".join(args)})) }}')
    out.append("pub fn call(t: &mut Tokens) -> String { match t.next().unwrap() {\n" + "".join(a + ",\n" for a in arms) +
               "_ => panic!(\"unknown method\") } }")
    if events:
        out.append(f"impl System for Sys {{ const EVENTS: &'static [u32] = &{[n for _, n in events]};\n"
                   "fn init() -> Self { Sys::init() } fn safe(&self) -> bool { Sys::safe(self) }\n"
                   "fn step(&mut self, k: u8, x: u64, y: u64) -> bool { Sys::step(self, k, x, y) } }")
    return f"#[allow(unused, private_interfaces, clippy::all)]\nmod {name} {{\nuse super::*;\nuse std::cmp;\n" + "\n".join(out) + "\n}\n", done


def build(synthetic):
    """synthetic is a Program over tests/synthetic.rs. Returns {module: extracted (type, method)}."""
    modules, methods = [], {}
    for name, (*_, events) in SPECS.items():
        for mutant in (False, True) if name in MUTANTS else (False,):
            key = name + "_mutant" * mutant
            body, methods[key] = module(key, program(name, mutant), types(name), events)
            modules.append(body)
    body, methods["synthetic"] = module("synthetic", synthetic, ["S", "P"], [])
    modules.append(body)
    stateful = [k for k in methods if k.removesuffix("_mutant") in MUTANTS]
    modules.append(STUB_CHECK % (source("raft-rs/src/tracker/inflights.rs").decode(),))
    modules.append("fn call(t: &mut Tokens) -> String { match t.next().unwrap() {\n" +
                   "".join(f'"{k}" => {k}::call(t),\n' for k in methods) + '_ => panic!("unknown module") } }')
    for f, sig, args in (("bfs", "n: u64, d: usize", "n, d"), ("replay", "a: &[String]", "a")):
        modules.append(f"fn run_{f}(name: &str, {sig}) -> String {{ match name {{\n" + "".join(
            f'"{k}" => {f}::<{k}::Sys>({args}),\n' for k in stateful) + '_ => panic!("unknown system") } }')
    TARGET.mkdir(parents=True, exist_ok=True)
    path = TARGET / "extracted.rs"
    code = "\n".join(modules)
    if not path.exists() or path.read_text() != code:
        path.write_text(code)
    subprocess.run(["cargo", "build", "-q", "-j2", "--release", "--locked", "--target-dir", TARGET],
                   cwd=HERE / "native", env=dict(os.environ, EXTRACTED=str(path)), check=True)
    return methods
