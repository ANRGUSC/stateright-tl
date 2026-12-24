"""Run from repository root via run.sh. Only modify a disposable source copy."""
from pathlib import Path
import csv
import os
import subprocess as sp
import sys

tmp = Path(sys.argv[1]).resolve()
results = Path("results").resolve()
root = tmp / "rust"
root.mkdir()
sp.run(["git", "archive", "--format=tar", "-o", tmp/"src.tar", "HEAD"], check=True)
sp.run(["tar", "xf", tmp/"src.tar", "-C", root], check=True)
os.chdir(root)
export = Path("integration/lasso/export.rs").read_text()
graph = tmp/"graph"
os.environ["GRAPH"] = str(graph)
lean = tmp/"Lasso/.lake/build/bin/compareGraphs"
table = results/"results.csv"
table.write_text("model,states,property,fairness,rust,lasso,rust_ns,lasso_ns\n")
bad = []

def measure(name, engine, command):
    log = results/f"{name}.{engine}.log"
    with log.open("w") as out:
        status = sp.run(["/usr/bin/time", "-f", "%M", "-o", results/f"{name}.{engine}.KiB",
                         "timeout", "900", *command], stdout=out).returncode
    rows = {}
    for line in log.read_text().splitlines():
        if line.startswith("CASE,"):
            _, n, i, j, v, ns = line.split(",")
            key = int(i), int(j)
            assert key not in rows and v in ("V", "X")
            rows[key] = (n, v, int(ns))
    if status or len(rows) != 27:
        bad.append((name, engine, status, len(rows)))
    return rows

def compare(name, command):
    graph.unlink(missing_ok=True)
    a = measure(name, "rust", command)
    if not graph.exists() or not a:
        return
    b = measure(name, "lasso", [lean, graph])
    print(name, "peak KiB", [(results/f"{name}.{e}.KiB").read_text().strip() for e in ("rust","lasso")])
    with table.open("a") as f:
        for i in range(9):
            for j in range(3):
                n, x, t = a.get((i,j), ("?", "?", ""))
                m, y, u = b.get((i,j), ("?", "?", ""))
                if n != m or x != y or x == "?":
                    bad.append((name,i,j,n,m,x,y))
                row = [name,n,i,j,x,y,t,u]
                csv.writer(f).writerow(row)
                print("PAIR", *row, flush=True)

for name, ctor, tags in [
    ("heartbeat", "Pair { partitions: flag }",
     "|s| s.up, |s| s.missed == 0, |_, a| matches!(a, Tick::Heartbeat)"),
    ("leader", "Proposers { defer: flag }",
     "|s| s.decided, |s| s.settled, |_, a| matches!(a, Step::Accept(_))")]:
    path = Path(f"examples/{name}.rs")
    src = path.read_text().replace("fn main() {", "fn original_main() {")
    path.write_text(src + "\n" + export + """
fn main() {
    let flag = std::env::args().nth(1).unwrap() == "1";
    let m = """ + ctor + """;
    let g = Graph::explore(&m, Mode::Tlc, Limits::default()).unwrap();
    compare_graph(&g, """ + tags + """);
}
""")
    sp.run(["cargo","build","--release","--features","temporal","--example",name],check=True)
    for flag in ["0","1"]:
        compare(name+flag, ["target/release/examples/"+name,flag])

mal = tmp/"malachite"
sp.run(["git","init","-q",mal],check=True)
sp.run(["git","fetch","--depth=1","https://github.com/circlefin/malachite.git",
        "0a7347f3a73202336459626563dfef1bdf9546d1"],cwd=mal,check=True)
sp.run(["git","checkout","-q","FETCH_HEAD"],cwd=mal,check=True)
path = Path("integration/malachite/check.rs")
src = path.read_text().replace("fn main() {", "fn original_main() {")
path.write_text(src + "\n" + export + """
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let m = Arc::new(Tendermint::new(config(&args)));
    let g = explore(&m, &args).unwrap();
    let model = m.clone();
    compare_graph(&g, props::some_decided, props::all_decided,
        move |s, a| !model.adversarial(s, a));
}
""")
sys.path.insert(0,str(path.parent.resolve()))
import run
binary = run.build(run.pinned(mal))
for name, params in [("small","rounds=1 adversary=2"), ("large","rounds=5 adversary=4")]:
    opts = "faulty=0001 sched=turn early=0 nil=0 anyround=0 relay=0 rcert=0 limit=5000000"
    compare("malachite-"+name,[binary,*opts.split(),*params.split()])
if bad:
    sys.exit(str(bad))
