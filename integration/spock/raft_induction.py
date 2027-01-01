"""Run with Python 3 and spock-cli 0.22.0 on PATH.
Handwritten abstraction of the adaptive-smt Raft progress example.
Only state invariants, mathematical integers, ACKs 0..2047.
No equivalence claim about Rust or the full transition contract.
"""
import json
from pathlib import Path
import subprocess
import tempfile
import time

BASE = """
struct State { matched: Int, idx: Int, paused: Bool }
impl State {
 action init() -> State { State { matched: 3, idx: 5, paused: true } }
 action next(self) -> State {
  any a in 0..2048 {
   State { matched: if a > self.matched { a } else { self.matched },
           idx: if a + 1 > self.idx { a + 1 } else { self.idx },
           paused: if a > self.matched { false } else { self.paused } }
  }
 }
 fn safe(self) -> Bool { self.idx > self.matched && (self.paused ==> self.matched == 3) }
}
model progress { init = State::init; next = State::next; invariants = [State::safe]; deadlock = false; }
"""
INV = "self.idx > self.matched && (self.paused ==> self.matched == 3)"


def run(path, mode):
    start = time.monotonic()
    result = subprocess.run(["spock", mode, "--no-cache", "--json", str(path)],
                            capture_output=True, text=True, timeout=10)
    report = json.loads(result.stdout)
    print(path.stem, mode, report["outcome"], round(1000*(time.monotonic()-start), 2), "ms")
    assert report["model"] == "progress" and report["unchecked"] == []
    return report, result.returncode


with tempfile.TemporaryDirectory() as directory:
    for name, spec, expected in [
        ("progress", BASE, True),
        ("weak", BASE.replace(INV, "self.matched != 2"), False),
        ("strong", BASE.replace(INV, "self.matched >= 3"), True),
        ("mutant", BASE.replace("{ false }", "{ true }"), False),
    ]:
        path = Path(directory) / (name + ".spock")
        path.write_text(spec)
        r, code = run(path, "prove")
        if expected:
            assert code == 0 and r["passed"] and r["outcome"]["kind"] == "proved"
            assert r["obligations"] == r["proved"] > 0 and not r["unknown"]
        else:
            assert code == 1 and r["outcome"]["kind"] == "failed"
            print("Induction failure only:", r["failures"][0])
        if name == "mutant":
            trace, code = run(path, "check")
            assert code == 1 and trace["outcome"]["kind"] == "invariant"
            print("Reachable violation:", trace["trace"])
