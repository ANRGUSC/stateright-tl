"""Compile and test one deliberate semantic fault at a time in a disposable checkout."""

import os, subprocess, tempfile, shutil
from pathlib import Path

faults = [
    (
        "ignore-loops",
        "basic",
        "let w = self.out[v][k].to;",
        "let w = self.out[v][k].to; if w==v {stack.last_mut().unwrap().1+=1;continue;}",
        "eventually",
    ),
    (
        "skip-visited-join",
        "basic",
        "if p(s) { DONE } else { NEW }",
        "if p(s) || self.parent[self.states.iter().position(|v|std::ptr::eq(v,s)).unwrap()].is_some_and(|(i,_)|p(&self.states[i])) { DONE } else { NEW }",
        "exhaustive_three_state_eventuality",
    ),
    (
        "collapse-histories",
        "product",
        "if let Some(&i) = ids.get(&key)",
        "let key=if let Some(k)=keys.iter().find(|k| k.0==key.0){k.clone()}else{key}; if let Some(&i) = ids.get(&key)",
        "ltl",
    ),
    ("strong-as-weak", "fair", "strong: f.strong,", "strong: false,", "fairness"),
    (
        "miss-subcycle",
        "fair",
        "if !self.fair(&t, fs)",
        "if fs.iter().any(|f| f.strong && !t.cycle.iter().any(|&(s,k)|self.out[s][k].action.as_ref().is_some_and(|a|(f.taken)(&self.states[s],a,&self.states[self.out[s][k].to])))) { return Ok(Verdict::Verified); } if !self.fair(&t, fs)",
        "fairness",
    ),
    (
        "cutoff-pass",
        "mod",
        "Err(reason) => (None, Verdict::Inconclusive(reason))",
        "Err(_) => (None, Verdict::Verified)",
        "partial_graph_does_not_justify_a_pass",
    ),
    (
        "ignore-until-acceptance",
        "product",
        "later.defer[i] = true;",
        "later.defer[i] = false;",
        "ltl",
    ),
    ("accept-open-loop", "replay", "&& entry != i", "&& false && entry != i", "replay"),
]


def run(cwd, name):
    r = subprocess.run(
        [
            "cargo",
            "test",
            "--offline",
            "--features",
            "temporal",
            "--test",
            "temporal",
            "--",
            name,
            "--exact",
        ],
        cwd=cwd,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        timeout=180,
    )
    if r.returncode == 0 and "1 passed" in r.stdout:
        return False
    if (
        r.returncode == 101
        and f"test {name} ... FAILED" in r.stdout
        and "1 failed" in r.stdout
    ):
        return True
    raise RuntimeError(r.stdout[-2000:])


with tempfile.TemporaryDirectory() as d:
    base = Path(d)
    for f in ["Cargo.toml", "Cargo.lock", "README.md"]:
        shutil.copy(f, base)
    for folder in ["src", "tests", "docs", "examples", "ui"]:
        shutil.copytree(folder, base / folder)
    for name in sorted({m[-1] for m in faults}):
        if run(base, name):
            raise RuntimeError("baseline failed")
    for label, file, old, new, name in faults:
        path = base / "src" / "temporal" / (file + ".rs")
        content = path.read_text()
        assert content.count(old) == 1, (file, old)
        path.write_text(content.replace(old, new))
        killed = run(base, name)
        path.write_text(content)
        print(label, name, "killed" if killed else "survived", flush=True)
        if not killed:
            raise AssertionError(label)
