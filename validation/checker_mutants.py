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
        "kernel",
        "intern(p, g.dst[e], t.leaves[k].next, via, u, lim.nodes)",
        "intern(p, g.dst[e], t.leaves[k].next * 0, via, u, lim.nodes)",
        "ltl",
    ),
    (
        "strong-as-weak",
        "lower",
        "strong: c.strong,",
        "strong: false,",
        "verified:weak_and_strong_fairness_differ",
    ),
    (
        "strong-as-weak-kernel",
        "lower",
        "            strong,\n            enabled,",
        "            strong: strong && false,\n            enabled,",
        "fairness",
    ),
    (
        "miss-subcycle",
        "kernel",
        "                fair[*j].enabled[p.pairs.left[u]]\n            } else {",
        "                true\n            } else {",
        "verified:fairness_controls",
    ),
    (
        "prune-too-little",
        "kernel",
        "                    keep[u] = false;",
        "                    keep[u] = keep[u];",
        "fairness",
    ),
    (
        "enabled-when-any-edge",
        "lower",
        "own.contains(&true)",
        "!own.is_empty()",
        "verified:agrees_with_the_unverified_search",
    ),
    (
        "wrong-operator",
        "lower",
        "kernel::Node::Until(sub(a)?, sub(b)?)",
        "kernel::Node::Release(sub(a)?, sub(b)?)",
        "ltl",
    ),
    (
        "swapped-operands",
        "lower",
        "Expr::Release(a, b) => kernel::Node::Release(sub(a)?, sub(b)?)",
        "Expr::Release(a, b) => kernel::Node::Release(sub(b)?, sub(a)?)",
        "verified:agrees_with_the_unverified_search",
    ),
    (
        "wrong-destination",
        "lower",
        "dst.extend(edges.iter().map(|e| e.to));",
        "dst.extend(edges.iter().map(|_| edges[0].to));",
        "verified:agrees_with_the_unverified_search",
    ),
    (
        "stopped-as-verified",
        "lower",
        "kernel::Outcome::Stopped => Err(watch.reason.unwrap_or(Reason::Product)),",
        "kernel::Outcome::Stopped => Ok(Verdict::Verified),",
        "incomplete",
    ),
    (
        "growing-table-loses-entries",
        "kernel",
        "p.head = vec![0; 2 * p.left.len() + 1];\n    let mut i = 0;",
        "p.head = vec![0; 2 * p.left.len() + 1];\n    let mut i = p.left.len() / 2;",
        "lib:temporal::kernel_tests::growing_tables_keep_their_entries",
    ),
    (
        "kernel-replays-open-loop",
        "kernel",
        "if end == entry {",
        "if end == entry || end != entry {",
        "lib:temporal::kernel_tests::replay_rejects_mutated_traces",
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
        "kernel",
        "later.defer[i] = true;",
        "later.defer[i] = false;",
        "ltl",
    ),
    ("accept-open-loop", "replay", "&& entry != i", "&& false && entry != i", "replay"),
    (
        "explore-past-violation",
        "violations",
        "                } else if !seen[e.to] {",
        "                }\n                if !seen[e.to] {",
        "violations:invariant_groups_match_brute_force",
    ),
    (
        "count-bad-sources",
        "violations",
        "if seen[i] || !source(i) {",
        "if seen[i] || (false && !source(i)) {",
        "violations:invariant_groups_match_brute_force",
    ),
    (
        "forget-consequences",
        "violations",
        "if seen[i] || !source(i) {",
        "if seen[i] || source(i) {",
        "violations:invariant_groups_match_brute_force",
    ),
    (
        "sample-first-component-only",
        "fair",
        "if let Some(w) = parts.search(l, g, classes, ids, &local)? {",
        "if i > 0 { continue; }\n            if let Some(w) = parts.search(l, g, classes, ids, &local)? {",
        "violations:every_component_is_sampled",
    ),
    (
        "absence-from-sampling",
        "violations",
        "match self.check(p, fs) {",
        "match if fs.len() < 9 { Verdict::Verified } else { self.check(p, fs) } {",
        "violations:interruption_is_never_complete",
    ),
    (
        'complete-at-maximum',
        'exclude',
        'return Ok(Coverage::AtLeast);\n            }\n            // Otherwise',
        'return Ok(Coverage::Complete);\n            }\n            // Otherwise',
        'exclude:faults_in_one_component_are_told_apart',
    ),
    (
        'cover-runs-without-step',
        'exclude',
        '                if keys.contains(&None) {\n                    other.weak_until(found)',
        '                if true {\n                    other.weak_until(found)',
        'exclude:no_group_is_missing',
    ),
    (
        'cover-runs-that-change',
        'exclude',
        '                if keys.contains(&None) {\n                    let changes',
        '                if !keys.is_empty() {\n                    let changes',
        'exclude:no_group_is_missing',
    ),
    (
        'settle-on-any-known-kind',
        'exclude',
        'known.contains(&k) && k == one(t)',
        'known.contains(&k) && (k == one(t) || known.contains(&one(t)))',
        'exclude:no_group_is_missing',
    ),
    (
        'partial-pass',
        'partial',
        'Verdict::Verified | Verdict::Unreachable => self.unknown(),',
        'Verdict::Unreachable => self.unknown(),',
        'partial:finds_a_bug_before_the_limit',
    ),
    (
        'forget-missing-steps',
        'partial',
        '                        open = true;\n',
        '                        open = false;\n',
        'partial:findings_carry_over_to_the_whole_model',
    ),
    (
        'fairness-from-missing-steps',
        'partial',
        'fs.iter().any(|f| f.enabled.is_none())',
        'fs.iter().any(|f| f.enabled.is_none() && false)',
        'partial:fairness_is_not_read_off_missing_steps',
    ),
    (
        'edge-as-deadlock',
        'partial',
        'if !self.open[i] && self.graph.terminal(i)',
        'if self.graph.terminal(i)',
        'partial:an_open_state_is_no_deadlock_and_no_loop',
    ),
    (
        'edge-as-stutter',
        'partial',
        'if !open && (g.mode == Mode::Tlc || g.out[i].is_empty()) {',
        'if g.mode == Mode::Tlc || g.out[i].is_empty() {',
        'partial:findings_carry_over_to_the_whole_model',
    ),
]


def run(cwd, name):
    # Tests are in tests/temporal.rs unless a prefix names another place.
    suite, name = (
        name.split(":", 1) if ":" in name.replace("::", "") else ("temporal", name)
    )
    r = subprocess.run(
        [
            "cargo",
            "test",
            "--offline",
            "--features",
            "temporal",
            *(["--lib"] if suite == "lib" else ["--test", suite]),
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
