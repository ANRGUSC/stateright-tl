"""One program text, native and in Z3: pinned Progress, the Inflights stub, and cluster.rs."""
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE.parent / "extraction")]
from components import INDEX, RAFT, ROOT, source  # noqa: E402
from generate import module  # noqa: E402
from lowering import Component, Lower, Program, Val, const  # noqa: E402

TARGET = ROOT / "target/composite"
TYPES = ["Progress", "Inflights", "Peer", "Leader"]
MUTANTS = {
    "none": None,
    # Upstream line: drop the lower clamp of next_idx, so a stale rejection rewinds it to matched.
    "follower": ("if self.next_idx < self.matched + 1 {", "if self.next_idx < self.matched {"),
    # Commit rule: one voter short of a majority.
    "commit": ("let rank = self.voters / 2;", "let rank = self.voters / 2 - 1;"),
}
# Not a bug: a contract too weak to rule out an unreachable abstract state. Must give UNKNOWN.
WEAK = ("(self.p.matched < self.p.pending_snapshot\n                    && self.p.pending_snapshot <= committed)",
        "(self.p.matched < self.p.pending_snapshot)")


def program(mutant="none"):
    stub = (HERE.parent / "extraction/harness/raft.rs").read_text().split("struct Sys")[0]
    texts = [source(RAFT + "progress.rs").decode(), source(RAFT + "state.rs").decode(), INDEX.decode(), stub,
             (HERE / "cluster.rs").read_text()]
    edit = WEAK if mutant == "weak" else MUTANTS[mutant]
    if edit:
        old, new = edit
        if sum(t.count(old) for t in texts) != 1:
            raise ValueError("mutation site changed")
        texts = [t.replace(old, new) for t in texts]
    return Program(texts)


class Raw(Component):
    """Component.call without its final z3.simplify, which splits words into bit ranges."""

    def call(self, method, state, args=()):
        low, fn = Lower(self.p), self.p.get("fn", method, None, self.name)
        me = None if state is None else self.build(self.ty, lambda k, t: const(state[k], t))
        vals = [Val(ty, const(a, ty)) for a, (_, ty) in zip(args, self.params(method), strict=True)]
        ret = low.invoke(fn, vals, me, fn.node)
        return ({} if me is None else self.flat(low.self_after),
                self.flat(ret) if ret.ty[0] == "struct" else ret.v, low.guard())


def components(mutant="none"):
    p = program(mutant)
    return Raw(p, "Peer"), Raw(p, "Leader")


def binary(mutant="none"):
    mutant = "none" if mutant == "weak" else mutant
    return TARGET / f"composite-{mutant}"


# The real commit rule, compiled natively only, to test the hand-written one. Import paths change, nothing else.
UPSTREAM = """#[allow(unused, clippy::all)]
mod upstream {
pub type HashSet<T> = std::collections::HashSet<T>;
pub type DefaultHashBuilder = std::collections::hash_map::RandomState;
pub fn majority(total: usize) -> usize { (total / 2) + 1 }
#[derive(Clone, Copy, Default)] pub struct Index { pub index: u64, pub group_id: u64 }
pub trait AckedIndexer { fn acked_index(&self, voter_id: u64) -> Option<Index>; }
pub enum VoteResult { Pending, Lost, Won }
pub mod quorum { %s }
}
"""


def build():
    for mutant in MUTANTS:
        code, done = module("model", program(mutant), TYPES, [])
        assert len(done) == 31, len(done)  # nothing was rejected
        rule = source("raft-rs/src/quorum/majority.rs").decode().replace("crate::", "crate::upstream::")
        path = TARGET / f"{mutant}.rs"
        path.parent.mkdir(parents=True, exist_ok=True)
        code += UPSTREAM % rule
        if not path.exists() or path.read_text() != code or not binary(mutant).exists() or \
                binary(mutant).stat().st_mtime < (HERE / "src/main.rs").stat().st_mtime:
            path.write_text(code)
            subprocess.run(["cargo", "build", "-q", "-j2", "--release", "--locked", "--target-dir", TARGET],
                           cwd=HERE, env=dict(os.environ, EXTRACTED=str(path)), check=True)
            shutil.copy2(TARGET / "release/composite", binary(mutant))


def native(mutant, *args, **kw):
    return subprocess.run([str(a) for a in (binary(mutant), *args)], capture_output=True, text=True, check=True, **kw).stdout


def confirm(mutant, followers, trace):
    """FAIL only if the native code reproduces the violation at the last event of a prefix of the trace."""
    last = native(mutant, "replay", followers, *trace.split()).splitlines()[-1]
    return f"FAIL {trace}" if last.startswith("VIOLATION") else f"UNKNOWN candidate not reproduced natively: {trace}: {last}"


if __name__ == "__main__":
    build()
