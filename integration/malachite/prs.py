"""Build Stateright 0.31.0 with its open pull requests merged, in a new detached worktree.

    git clone https://github.com/stateright/stateright.git ../stateright-upstream
    python integration/malachite/prs.py ../stateright-upstream ../stateright-all-prs

Eleven pull requests were open on 13 December 2026. Ten are merged here at pinned heads.

* #94 is the head of a stack that contains #88, #89, #90, #91 and #93.
* #86 and #54 merge onto it cleanly.
* #92 and #75 conflict with the stack. `first_discovery` and `cached_properties` below are
  the resolutions. They are this experiment's edits, not the authors'.
* #45 is a draft from 2023 that rewrites the depth-first checker to count state degrees. It
  conflicts with the 0.31.0 checker itself in 32 places and is left out. It adds statistics
  and changes no property semantics.

The result is checked against a pinned tree hash, so the build is the same everywhere.
"""
from pathlib import Path
import re
import subprocess
import sys

BASE = "ab8c8be9341505e0f71edbe5dd88ed275bd976a4"
STACK = {
    88: "140376f14d4a101702139c45f8fd8d9574464a6d",
    89: "176c3c2cb48039ed707581aa33ddce45af11dcc8",
    90: "2e130f8083615347a94489fcd054806f0057f50a",
    91: "1458dcb46de2663b8408a818fa34cbc37601715b",
    93: "b4b9f4ee12f85dff1d3075c5ae275df14e87c2c2",
    94: "6805536782f94639179e271ea56934424d7a2c3f",
}
MERGED = {
    86: "878d1e8e0da1b4504e0633fb452fd5acd23cb409",
    54: "7e4da5319a2e76e0c11ba42604e4d84f5012d73d",
    92: "f8592040e8aa2630aace24784a679cf1fb4ac1ca",
    75: "c6ada6fde384bb1db05620edd95a190e08a8ef49",
}
EXCLUDED = {45: "6dd8791c5f2df66a1de178538351f2996473c93b"}
TREE = "2b76cdacbf0b93a29cde0fbbd70f779a646a22af"
TESTS = 109  # library tests that pass on the merged tree

CONFLICT = re.compile(r"<<<<<<< HEAD\n(.*?)=======\n(.*?)>>>>>>> [^\n]*\n", re.S)


def git(folder, *args, check=True):
    done = subprocess.run(["git", *args], cwd=folder, capture_output=True, text=True)
    if check and done.returncode:
        raise SystemExit(f"git {' '.join(args)}\n{done.stdout}{done.stderr}")
    return done.stdout.strip()


def rewrite(folder, name, expected, resolve, after=lambda text: text):
    path = folder / name
    text = path.read_text(encoding="utf-8")
    found = len(CONFLICT.findall(text))
    if found != expected:
        raise SystemExit(f"{name}: expected {expected} conflicts, found {found}")
    text = after(CONFLICT.sub(lambda m: resolve(m.group(1), m.group(2)), text))
    assert "<<<<<<<" not in text and ">>>>>>>" not in text
    path.write_text(text, encoding="utf-8", newline="\n")


def first_discovery(folder):
    """#92 keeps the first discovery. #94 made a discovery a (path, loop start) pair.
    Keep the first pair. Keep both sides' tests."""

    def insert(ours, theirs):
        path = re.search(r"\(property\.name, \((\w+)\.clone\(\), None\)\)", ours).group(1)
        comment = theirs.splitlines(keepends=True)[0]
        indent = comment[: len(comment) - len(comment.lstrip())]
        return (
            f"{comment}{indent}discoveries\n{indent}    .entry(property.name)\n"
            f"{indent}    .or_insert_with(|| ({path}.clone(), None));\n"
        )

    def tests(ours, theirs):
        return ours + "    }\n}\n\n#[cfg(test)]\n" + theirs

    def explorer(ours, theirs):
        # #92 shortens the `sometimes` example. #94 changes the two `eventually` examples.
        return theirs.splitlines(keepends=True)[0] + "".join(ours.splitlines(keepends=True)[1:])

    rewrite(folder, "src/checker.rs", 1, tests)
    for name in ["bfs", "dfs", "simulation"]:
        rewrite(folder, f"src/checker/{name}.rs", 2, insert)
    rewrite(folder, "src/checker/explorer.rs", 3, explorer)


def cached_properties(folder):
    """#75 reads `model.properties()` once per checker and passes the slice to each block.
    The stack already shares the properties with its threads. Keep the stack's code and apply
    #75's changes to it: the parameter, no call inside a block, and a stored count."""
    param = "        properties: &[Property<M>],\n"
    call = "        let properties = model.properties();\n\n"
    clone = "            let properties = Arc::clone(&properties);\n"
    count = "        let property_count = properties.len();\n"

    def resolve(ours, theirs):
        if "finish_when" in ours and "property_count" in theirs:
            return ours + count
        if not ours and "EventuallyBits" in theirs:
            return ""  # The stack checks eventually properties in liveness.rs.
        if "is_closed" in ours:
            assert "self.model.properties().len()" in ours
            return ours.replace("self.model.properties().len()", "self.property_count")
        out = ours.replace(call, "")
        if param in theirs:
            lines = out.splitlines(keepends=True)
            at = next(i for i, x in enumerate(lines) if x.lstrip().startswith("discoveries:"))
            lines.insert(at, param)
            out = "".join(lines)
        assert out != ours, f"unhandled conflict:\n{ours}"
        return out

    def once(text):
        # Git kept the clone from both sides.
        second = text.find(clone, text.find(clone) + 1)
        return text if second == -1 else text[:second] + text[second + len(clone):]

    for name, expected in [("bfs", 5), ("dfs", 5), ("on_demand", 1)]:
        rewrite(folder, f"src/checker/{name}.rs", expected, resolve, once)
    # The stack's simulation checker no longer uses the count.
    rewrite(folder, "src/checker/simulation.rs", 3, resolve,
            lambda text: once(text).replace(count, ""))


RESOLVE = {92: first_discovery, 75: cached_properties}


def main():
    clone, target = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
    for number, head in {**STACK, **MERGED, **EXCLUDED}.items():
        git(clone, "fetch", "--quiet", "origin", f"refs/pull/{number}/head")
        found = git(clone, "rev-parse", "FETCH_HEAD")
        if found != head:
            raise SystemExit(f"#{number} has moved: pinned {head}, now {found}")
    for number, head in STACK.items():
        git(clone, "merge-base", "--is-ancestor", head, STACK[94])
        assert git(clone, "merge-base", BASE, head) == BASE, number
    git(clone, "worktree", "add", "--detach", str(target), STACK[94])
    who = ["-c", "user.name=prs.py", "-c", "user.email=prs.py@localhost"]
    for number, head in MERGED.items():
        done = git(target, *who, "merge", "--no-edit", "-m", f"Merge #{number}", head, check=False)
        if number in RESOLVE:
            RESOLVE[number](target)
            git(target, "add", "-A", "src")
            git(target, *who, "commit", "--no-edit")
        elif git(target, "status", "--porcelain", "--untracked-files=no"):
            raise SystemExit(f"#{number} did not merge cleanly\n{done}")
    tree = git(target, "rev-parse", "HEAD^{tree}")
    if tree != TREE:
        raise SystemExit(f"merged tree is {tree}, expected {TREE}")
    print(f"{target} holds tree {tree}")


if __name__ == "__main__":
    main()
