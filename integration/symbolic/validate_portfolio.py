"""Linux validation harness. Run from integration/symbolic with SPOCK and MANYAN set."""
import csv, json, os, pathlib, shutil, signal, subprocess as sp, tempfile, time, random
from pathlib import Path
os.environ.pop("Z3",None)
binary=Path("target/release/validation")
# Compile test-only hooks in a disposable sibling crate with the same dependencies.
def build():
    with tempfile.TemporaryDirectory(dir="..") as d:
        root=Path(d)
        for f in ["Cargo.lock","Cargo.toml"]:
            shutil.copy(f,root)
        shutil.copytree("src",root/"src")
        (root/"direct").symlink_to(Path("direct").resolve())
        lib=root/"src/induction.rs"
        lib.write_text(lib.read_text().replace("fn spec(","pub fn spec(").replace("fn prove(","pub fn prove("))
        cli=Path("src/bin/adaptive.rs").read_text()
        cli=cli.replace('"ok" => false','"ok" | "gap" | "late" => false')
        cli=cli.replace('    let opt =',r'''
    let mut p=p;
    if variant=="gap" || variant=="late" {
        let i=p.initial.len();
        p.initial.push(0);
        let fires=if variant=="late"{Eq(Input.into(),Const(n-1).into())}
                  else{Eq(State(i).into(),Const(1).into())};
        p.next.push(Ite(fires.into(),Const(3).into(),
            Ite(State(i).into(),Const(0).into(),Const(2).into()).into()));
        p.bad=Ite(p.bad.into(),Const(1).into(),Eq(State(i).into(),Const(3).into()).into());
    }
    if mode=="proof" {
        let bin=PathBuf::from(env::var_os("SPOCK").unwrap());
        let r=srtl_symbolic::induction::prove(&p,&bin,Duration::from_millis(250));
        println!("{}",serde_json::json!({"status":if r.is_ok(){"proved"}else{"unknown"},"reason":r.err()}));
        return
    }
    if mode=="fixture" {
        let spec=srtl_symbolic::induction::spec(&p).unwrap();
        let mut todo=vec![p.initial.clone()];
        let mut rows=vec![];
        let mut i=0;
        while i<todo.len(){
            for a in 0..n {
                let t=p.step(&todo[i],a);
                if !todo.contains(&t){todo.push(t.clone());}
                rows.push((i,a,t.clone(),p.is_bad(&t)));
            }
            i+=1;
        }
        println!("{}",serde_json::json!([spec,todo,rows]));
        return
    }
    let opt =''')
        (root/"src/bin/validation.rs").write_text(cli)
        sp.run(["cargo","build","--locked","--release","--bin","validation","--target-dir",str(Path("target").resolve())],cwd=root,check=True)

def run(modes,case):
    t=time.perf_counter_ns()
    jobs={}
    result=[]
    try:
        for m in modes:
            jobs[m]=sp.Popen([binary,m,*case],stdout=sp.PIPE,start_new_session=True)
        while jobs:
            if time.perf_counter_ns()-t>6e9: raise TimeoutError(case)
            for m,p in list(jobs.items()):
                if p.poll() is None: continue
                assert p.returncode==0
                r=json.loads(p.stdout.read())
                del jobs[m]
                result.append((m,r))
                if r["status"]!="unknown":return result
            time.sleep(.0001)
        raise RuntimeError(result)
    finally:
        for p in jobs.values():
            try: os.killpg(p.pid,signal.SIGKILL)
            except ProcessLookupError: pass
            p.wait()

def benchmark():
    rng=random.Random(123)
    with open("validation.csv","w") as f:
        w=csv.writer(f)
        w.writerow("model inputs depth variant rep policy winner status reason wall_us".split())
        for model in ["raft","reno"]:
            for n in ["512","2048"]:
                for v in ["ok","gap","late","mutant"]:
                    case=[model,n,"6",v]
                    for rep in range(7):
                        modes=["baseline","portfolio","auto","race"]
                        rng.shuffle(modes)
                        for m in modes:
                            workers=(["proof","baseline"] if rep%2 else ["baseline","proof"]) if m=="race" else [m]
                            t=time.perf_counter_ns()
                            history=run(workers,case)
                            us=(time.perf_counter_ns()-t)//1000
                            winner,r=history[-1]
                            w.writerow([*case,rep,m,winner,r["status"],r.get("reason"),us])
                            f.flush()
                            assert r["status"] in (["violation"] if v in ("late","mutant") else ["bounded","proved"])
                            if v in ("gap","late") and m=="portfolio": assert "failed" in r["reason"],r
if __name__=="__main__":
    build()
    benchmark()
