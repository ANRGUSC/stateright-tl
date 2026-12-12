"""Compare shared labeled transition systems in Rust and real TLC processes."""
import json, os, subprocess, tempfile, pathlib, concurrent.futures, sys
from pathlib import Path

JAR = Path(os.environ.get("TLC_JAR","../tla2tools.jar")).resolve()
BIN = os.environ.get("FINITE","target/debug/examples/finite")
def case(name,edges,p,init=(0,),**kw):
    return dict(name=name,edges=edges,p=p,init=init,**kw)

def basic():
    return [
        case("terminal",[],[]),case("init",[],[0]),
        case("exit",[(0,0,1)],[1]),
        case("cycle",[(0,0,2),(2,1,0),(0,0,1)],[1]),
        case("join",[(0,0,1),(0,1,2),(1,2,3),(2,3,3)],[1]),
        case("roots",[(2,0,2)],[0],(0,2)),
    ]

def tla_set(values):
    return "{"+",".join(map(str,values))+"}"

def fairness():
    es=[(0,0,2),(2,0,0),(0,1,1)]
    return [case("flapping",es,[1],fair=[(strong,1),(False,0)]) for strong in (True,False)]+[
        case("continuous",[(0,0,0),(0,1,1)],[1],fair=[(False,1)]),
        case("disabled",[(0,1,0)],[1],fair=[(True,2)]),
        case("subcycle",es+[(2,3,2)],[1],fair=[(True,1),(False,3)]),
        case("two",[(0,1,2),(2,2,1)],[1],fair=[(False,1),(False,2)])]

def module(c):
    fairness="".join(r" /\ %s_vars(Act(%d))"%("SF" if sf else "WF",label) for sf,label in c.get("fair",[]))
    edges = tla_set("<<%d,%d,%d>>"%tuple(e) for e in c["edges"])
    return rf"""---- MODULE Check ----
VARIABLES x, a, b
vars == <<x,a,b>>
Edges == {edges}
Init == x \in {tla_set(c['init'])} /\ a = 0 /\ b = FALSE
Step(e) == x=e[1] /\ x'=e[3] /\ a'=e[2] /\ b'= ~b
Next == UNCHANGED vars \/ (\E e \in Edges : Step(e))
P == x \in {tla_set(c['p'])}
Act(k) == \E e \in Edges : e[2]=k /\ Step(e)
Spec == Init /\ [][Next]_vars{fairness}
Goal == <>P
====
"""
def tlc(c):
    with tempfile.TemporaryDirectory() as d:
        Path(d,"Check.tla").write_text(module(c))
        Path(d,"Check.cfg").write_text("SPECIFICATION Spec\nPROPERTY Goal\nCHECK_DEADLOCK FALSE\n")
        r=subprocess.run(["java","-XX:TieredStopAtLevel=1","-XX:+UseSerialGC","-Xmx180m","-cp",str(JAR),"tlc2.TLC","-workers","1","-cleanup","Check"],cwd=d,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=60)
        if r.returncode==0 and "Model checking completed. No error has been found" in r.stdout:
            return True
        if "Temporal properties were violated" in r.stdout:
            return False
        raise RuntimeError((c,r.returncode,r.stdout[-1900:]))

def rust(cases):
    lines="".join(json.dumps(c)+"\n" for c in cases)
    proc=subprocess.run([BIN],input=lines,text=True,stdout=subprocess.PIPE,check=True)
    for line in proc.stdout.splitlines():
        v=json.loads(line)
        if v=="Verified":yield True
        elif "Violated" in v:yield False
        else:raise RuntimeError(v)

def compare(cases):
    results=list(rust(cases))
    assert len(results)==len(cases)
    with concurrent.futures.ThreadPoolExecutor(int(os.getenv("JOBS","6"))) as pool:
        for c,v,w in zip(cases,results,pool.map(tlc,cases)):
            if v!=w:raise AssertionError((c,v,w))
    print(len(cases),"agree,",sum(results),"hold",flush=True)
if __name__=="__main__":compare(basic()+fairness())
