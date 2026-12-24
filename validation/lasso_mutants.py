"""Break the Lasso bridge in one way at a time and require the real-worker tests to notice.

    python3 validation/lasso_mutants.py BUILD_DIR [PART OF A NAME ...]

BUILD_DIR is a directory that `integration/lasso-worker/setup.sh --build` has used. Works on a temporary copy.
The survivors of a run are listed and fail it. A mutant that does not compile fails it too.
"""

import os, shutil, subprocess, sys, tempfile
from pathlib import Path

QUERY = "src/temporal/lasso/query.rs"
WORKER = "src/temporal/lasso/worker.rs"
SESSION = "src/temporal/lasso.rs"
MAIN = "integration/lasso-worker/Main.lean"
# (what goes wrong, file, text found once, replacement)
MUTANTS = [
    ("a stutter takes every class", QUERY, ".is_some_and(|a| (f.taken)(s, a, &g.states[e.to]));\n                any",
     ".is_none_or(|a| (f.taken)(s, a, &g.states[e.to]));\n                any"),
    ("explicit enabledness is ignored", QUERY, "f.enabled.as_ref().map_or(any, |p| p(s))", "any"),
    ("a step atom reads its target", QUERY, "w.push(test(s, e.action.as_ref(), &g.states[e.to]));",
     "w.push(test(&g.states[e.to], e.action.as_ref(), &g.states[e.to]));"),
    ("a step atom never sees stutters", QUERY, "w.push(test(s, e.action.as_ref(), &g.states[e.to]));",
     "w.push(e.action.is_some() && test(s, e.action.as_ref(), &g.states[e.to]));"),
    ("until and release are swapped", QUERY, "pub(super) const UNTIL: u8 = 7;\npub(super) const RELEASE: u8 = 8;",
     "pub(super) const UNTIL: u8 = 8;\npub(super) const RELEASE: u8 = 7;"),
    ("operands are swapped", QUERY, "Node(op, a.map_or(0, |x| x.0), b.map_or(0, |x| x.0))",
     "Node(op, b.or(a).map_or(0, |x| x.0), a.map_or(0, |x| x.0))"),
    ("all atoms share one column", QUERY, "Some(Node(ATOM, self.atoms.get(&key)?.1 as u32, 0))",
     "Some(Node(ATOM, self.atoms.get(&key)?.1 as u32 & !1, 0))"),
    ("formulas are not kept alive", QUERY, "(f.clone(), self.all.len())", "(Formula::constant(true), self.all.len())"),
    ("strength is ignored", WORKER, "f.0.push(class.strong as u8);", "f.0.push(0);"),
    ("only the last class counts", WORKER, "f.u32(2 * j as u32);\n        f.u32(2 * j as u32 + 1);",
     "f.u32(2 * (fs.len() - 1).max(j) as u32);\n        f.u32(2 * (fs.len() - 1).max(j) as u32 + 1);"),
    ("only the first root is explored", MAIN, "roots := roots.toList,", "roots := roots.toList.take 1,"),
    ("feasibility is never asked", SESSION, "if !self.rust.fs.is_empty() && matches!(self.feasible, Feasible::Unknown)",
     "if false && !self.rust.fs.is_empty()"),
    ("parallel steps are not told apart", MAIN, "      if p != first then\n", "      if p != first && false then\n"),
    ("parallel steps are not told apart and nobody checks", MAIN,
     ["      if p != first then\n", "if pattern (first + j) columns != pattern (first + k) columns then"],
     ["      if p != first && false then\n", "if false then"]),
    ("a lifted graph is used for another query", MAIN, "if ids == r.stepIds then pure g", "if true then pure g"),
    ("the closing step is dropped", MAIN, "← hops g columns (cycle ++ [entry])", "← hops g columns cycle"),
    ("the repeated state stays in the cycle", MAIN, "let cycle := loop.tail.map (·.1)", "let cycle := loop.map (·.1)"),
    ("columns are off by one step", MAIN, "return (isStep == 1, ← column", "return (isStep == 0, ← column"),
]


def main(build, *only):
    root = Path(__file__).resolve().parents[1]
    build = Path(build).resolve()
    survivors = []
    mutants = [m for m in MUTANTS if not only or any(part in m[0] for part in only)]
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        skip = shutil.ignore_patterns("target", ".git", ".lake", "sample", "*.pdf")
        shutil.copytree(root, tmp / "src", ignore=skip)
        shutil.copytree(build, tmp / "build", symlinks=True)
        env = dict(os.environ, STATERIGHT_LASSO=str(tmp / "bin/stateright-lasso"), CARGO_TARGET_DIR=str(tmp / "target"))

        def run(*command, check=True):
            r = subprocess.run(command, cwd=tmp / "src", env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if check and r.returncode:
                sys.exit(f"{' '.join(command)}\n{r.stdout[-3000:]}")
            return r

        def killed():
            run("sh", "integration/lasso-worker/setup.sh", "--build", str(tmp / "build"), "--prefix", str(tmp / "bin"))
            run("cargo", "test", "-q", "--features", "temporal-lasso", "--test", "lasso", "--no-run")
            r = run("cargo", "test", "-q", "--features", "temporal-lasso", "--test", "lasso", "--", "--include-ignored", check=False)
            return [l.split()[1] for l in r.stdout.splitlines() if l.startswith("---- ")]

        assert not killed(), "the original does not pass"
        for name, file, old, new in mutants:
            path = tmp / "src" / file
            text = broken = path.read_text()
            for x, y in [(old, new)] if isinstance(old, str) else zip(old, new):
                assert text.count(x) == 1, f"{name}: found {text.count(x)} times"
                broken = broken.replace(x, y)
            path.write_text(broken)
            tests = killed()
            path.write_text(text)
            print(f"{'killed by ' + str(len(tests)) if tests else 'SURVIVED':<12} {name}", flush=True)
            if not tests:
                survivors.append(name)
    if survivors:
        sys.exit(f"{len(survivors)} of {len(mutants)} mutants survived")
    print(f"{len(mutants)} mutants killed")


if __name__ == "__main__":
    main(*sys.argv[1:])
