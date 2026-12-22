"""Generate depth-free copies of the existing native models and build them.

Every textual patch must match exactly once, so an upstream edit fails loudly.
"""
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SMT = HERE.parents[1]
for p in ("engine", "extraction"):
    sys.path.insert(0, str(SMT / p))
import hybrid

ROOT = hybrid.ROOT
OUT = ROOT / "target/unbounded"
GEN = OUT / "gen"
METHODS = ROOT / "target/adaptive/upstream/methods.rs"
ENGINE, SLICES = OUT / "release/engine-free", OUT / "release/slices-free"
EXACT, EXACT_CHECKED = OUT / "release/exact", OUT / "checked/exact"
TALLY = OUT / "tally/target/release/tally-free"
TALLY_SIZES = (4, 6, 8, 10, 12, 13, 14, 16, 24, 32, 48, 64)


def load(path):
    """Import by path: several files in this repository are called run.py."""
    spec = importlib.util.spec_from_file_location(path.parent.name + "_run", path)
    sys.path.append(str(path.parent))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def patched(source, edits):
    s = source.read_text()
    for old, new, count in edits:
        if s.count(old) != count:
            raise ValueError(f"{source.name}: expected {count} x {old!r}, found {s.count(old)}")
        s = s.replace(old, new)
    return s + "\n" + (HERE / "sample.rs").read_text()


def write(name, text):
    GEN.mkdir(parents=True, exist_ok=True)
    path = GEN / name
    if not path.exists() or path.read_text() != text:
        path.write_text(text)
    return path


def commands(args, show, model="m"):
    """Handle the shared depth-free commands before the original dispatch."""
    return f'''
    let row = {show};
    match {args}[1].as_str() {{
        "bfs" => return free::bfs({model}),
        "sample" => {{
            let (w, l) = ({args}[6].parse().unwrap(), {args}[7].parse().unwrap());
            return free::sample(&{model}, w, l, row);
        }}
        "free-tree" => return free::tree(&{model}, {args}[6].parse().unwrap(), row),
        "trace" => return free::trace(&{model}, &{args}[6..], row),
        _ => {{}}
    }}
'''


TALLY_MAIN = """
fn free_run<const V: usize>(args: &[String]) {
    let m = Tally::<V> { wrong: args[5] == "1", depth: 1 };
    // Fields: validator mask, both weights, and the oracle's first-vote masks.
%s
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    match args[3].parse::<usize>().unwrap() {
%s
        _ => panic!("validator count not compiled in"),
    }
}
"""


def build(malachite=None):
    hybrid.build()      # the originals, used for comparison
    load(SMT / "extraction/run.py").build()
    write("engine.rs", patched(SMT / "engine/main.rs", [
        ("d: s.d + 1,", "d: 0,", 1),
        # Masks fit in 32 bits. The two queues pack two bits per slot: at most 16.
        ("    assert!((1..=16).contains(&n));", "    assert!((1..=32).contains(&n));", 1),
        ("    assert!((1..=16).contains(&m.n) && m.depth <= 32);",
         "    assert!(m.n <= 16 || !matches!(m.kind, Kind::Queue | Kind::Monitor));"
         + commands("a", """|m: &Case, s: &State, a: &str| {
        let [x, y, z] = s.data;
        println!("{a}|{} {x} {y} {z} {}", s.phase, m.bad(s.phase, s.data))
    }"""), 1)]))
    write("slices.rs", patched(SMT / "extraction/native.rs", [
        ("        t.depth += 1;\n", "", 1),
        ("    assert!((1..=4096).contains(&m.size) && (1..=16).contains(&m.depth));",
         "    assert!(m.size > 0 && m.depth == 1);"
         + commands("args", "|_: &Case, s: &State, a: &str| show(s, a)"), 1)]))
    env = dict(os.environ, EXTRACTED_METHODS=str(METHODS))
    for flags in (["--release"], ["--profile", "checked", "--bin", "exact"]):
        subprocess.run(["cargo", "build", "-j2", "--locked", *flags, "--target-dir", OUT],
                       cwd=HERE, env=env, check=True)
    if malachite:
        build_tally(Path(malachite))


def build_tally(checkout):
    source = SMT / "examples/malachite/tally.rs"
    show = """|m: &Tally<V>, s: &State<V>, a: &str| {
        let seen: u64 = s.tally.validator_addresses.iter().map(|a| 1 << a.0).sum();
        let first = [1, 2].map(|v| (0..V).map(|i| u64::from(s.first[i] == v) << i).sum::<u64>());
        let [x, y] = weights(s);
        println!("{a}|{seen} {x} {y} {} {} {}", first[0], first[1], u8::from(!safe(s, m.wrong)))
    }"""
    arms = "\n".join(f"        {n} => free_run::<{n}>(&args)," for n in TALLY_SIZES)
    write("tally.rs", patched(source, [
        ('#[path = "../../../malachite/context.rs"]',
         f"#[path = {json.dumps(str(SMT.parent / 'malachite/context.rs'))}]", 1),
        ("        self.depth.hash(h);\n", "", 1),
        ("    next.depth += 1;\n", "", 1),
        ("fn main() {", "#[allow(dead_code)]\nfn depth_main() {", 1),
    ]) + TALLY_MAIN % (commands("args", show), arms))
    crates = load(SMT.parent / "malachite/run.py").pinned(checkout) / "code/crates"
    folder = OUT / "tally"
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "Cargo.toml").write_text(f"""[workspace]
[package]
name = "malachite-tally-smt"
version = "0.1.0"
edition = "2021"
[[bin]]
name = "tally-free"
path = {json.dumps(str(GEN / "tally.rs"))}
[dependencies]
stateright = {{path = {json.dumps(str(ROOT))}}}
malachitebft-core-types = {{package = "arc-malachitebft-core-types", path = {json.dumps(str(crates / "core-types"))}}}
malachitebft-core-votekeeper = {{package = "arc-malachitebft-core-votekeeper", path = {json.dumps(str(crates / "core-votekeeper"))}}}
""")
    shutil.copyfile(source.parent / "dependencies.lock", folder / "Cargo.lock")
    subprocess.run(["cargo", "build", "-j2", "--release", "--locked", "--target-dir",
                    folder / "target"], cwd=folder, check=True)


if __name__ == "__main__":
    build(*sys.argv[1:2])
