"""Generate only numeric Lean data. Kernel reduction discharges all finite checks."""

import json, subprocess, sys, tempfile
from pathlib import Path

here = Path(__file__).resolve().parent


def pack(s):
    digits = [
        s[k] for k in ("votes", "received", "notified", "lost", "commits", "recorded")
    ]
    if any(type(v) != int or not 0 <= v < 4 for v in digits):
        raise ValueError("bad state")
    return sum(v * 4**i for i, v in enumerate(digits))


def nat(i):
    if type(i) != int or i < 0:
        raise ValueError("expected natural number")
    return i


def emit(data):
    if data["schema"] != "stateright.commit/1" or len(data["runs"]) != 2:
        raise ValueError("schema")
    out = [(here / f).read_text() for f in ("Certificate.lean", "Commit.lean")]
    out.append(
        "set_option maxHeartbeats 8000000\nset_option maxRecDepth 8192\nopen Commit"
    )
    for loss, r in enumerate(data["runs"]):
        g = r["graph"]
        if (
            r["loss"] is not bool(loss)
            or g["schema"] != "stateright.graph/1"
            or g["mode"] != "Terminal"
        ):
            raise ValueError("unexpected configuration")
        ids = list(map(pack, g["states"]))
        if len(set(ids)) != len(ids):
            raise ValueError("duplicate states")
        roots = [ids[nat(i)] for i in g["initial"]]
        rows = []
        for s, row in zip(ids, g["edges"], strict=True):
            targets = [ids[nat(e["to"])] for e in row if e["index"] is not None]
            if not targets and (len(row) != 1 or ids[nat(row[0]["to"])] != s):
                raise ValueError("completion")
            if targets and len(targets) != len(row):
                raise ValueError("extra stutter")
            rows.append((s, targets))
        mode = "true" if loss else "false"
        scope = "Loss" if loss else "Reliable"
        out.append(f"""
namespace {scope}
def m := model {mode}
def rows : List (Nat × List Nat) := {rows}
def domain := rows.map Prod.fst
theorem transitionAgreement : matchesRows m {roots} rows := by decide +kernel
theorem inv : invariant m domain := by decide +kernel
theorem agreement {{x}} (h : Run m x) : ∀ i, m.safe (x i) = true := safety inv h
#print axioms agreement""")
        if not loss:
            pairs = [
                (s, nat(v))
                for s, v in zip(ids, r["rank"], strict=True)
                if v is not None
            ]
            out.append(f"""
def ranks : List (Nat × Nat) := {pairs}
def rank (s : Nat) := (ranks.lookup s).getD 0
theorem desc : ranked m (ranks.map Prod.fst) rank := by decide +kernel
theorem decision {{x}} (h : Run m x) (wf : Service m x) :
    ∃ i, m.goal (x i) = true := progress desc h wf
#print axioms decision""")
        else:
            t = r["trace"]
            i = nat(t["start"])
            entry = len(t["prefix"])
            path = []
            for s, k in t["prefix"] + t["cycle"]:
                if nat(s) != i:
                    raise ValueError("disconnected")
                path.append(ids[i])
                i = nat(g["edges"][i][nat(k)]["to"])
            if entry >= len(path) or path[entry] != ids[i]:
                raise ValueError("open cycle")
            out.append(f"""
def trace : Lasso := ⟨{path},{entry}⟩
theorem bad : refutes m trace := by decide +kernel
theorem blocking : ∃ x, Run m x ∧ Service m x ∧ ∀ i, m.goal (x i) = false :=
  counterexample bad
#print axioms blocking""")
        out.append("end " + scope)
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    source = emit(json.loads(Path(sys.argv[1]).read_text()))
    if len(sys.argv) > 2:
        Path(sys.argv[2]).write_text(source)
    with tempfile.TemporaryDirectory() as d:
        f = Path(d, "Check.lean")
        f.write_text(source)
        subprocess.run(["lean", str(f)], check=True)
