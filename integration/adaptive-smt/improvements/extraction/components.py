"""Pinned sources and the components built from them."""
from hashlib import sha256
from pathlib import Path
import subprocess

from lowering import Component, Program, Unsupported, field, kids, term

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
TARGET = ROOT / "target/extraction"

REPOS = {
    "raft-rs": ("tikv/raft-rs", "b7a2521ac2fb5a68fab382eb62145f29ae1f4163"),
    "smoltcp": ("smoltcp-rs/smoltcp", "9061cfcd2806fba9c4e8352140ebc61fbe14ae24"),
    "malachite": ("circlefin/malachite", "0a7347f3a73202336459626563dfef1bdf9546d1"),
}
FILES = {}  # filled from pins.txt: "sha256  repo/path"
for line in (HERE / "pins.txt").read_text().splitlines():
    digest, path = line.split()
    FILES[path] = digest


def source(path):
    dest = TARGET / "upstream" / path
    if not dest.exists():
        repo, inner = path.split("/", 1)
        name, rev = REPOS[repo]
        cache = TARGET / "git" / repo
        if not (cache / ".git").exists():
            subprocess.run(["git", "init", "-q", cache], check=True)
            subprocess.run(["git", "-C", cache, "fetch", "-q", "--depth=1", "--filter=blob:none",
                            f"https://github.com/{name}.git", rev], check=True)
            subprocess.run(["git", "-C", cache, "remote", "add", "origin",
                            f"https://github.com/{name}.git"], check=True)
        data = subprocess.check_output(["git", "-C", cache, "show", f"{rev}:{inner}"])
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    data = dest.read_bytes()
    if sha256(data).hexdigest() != FILES[path]:
        raise ValueError(f"unsupported source revision: {path}")
    return data


RAFT = "raft-rs/src/tracker/"
TCP = "smoltcp/src/socket/tcp"
SMOL = dict(features=["socket-tcp-cubic", "socket-tcp-reno"], ignored_macros=["tcp_trace"])
THRESHOLD = ["malachite/code/crates/core-types/src/threshold.rs",
             "malachite/code/crates/core-types/src/validator_set.rs"]
INDEX = b"pub const INVALID_INDEX: u64 = 0;"  # the only item needed from raft.rs, checked in source

# name: upstream files, harness file, component types, program options, events (name, inputs used)
SPECS = {
    "raft": ([RAFT + "progress.rs", RAFT + "state.rs"], "raft.rs", ["Progress"], {},
             [("append_ok", 1), ("reject", 2), ("request_snapshot", 2), ("send", 1), ("send_snapshot", 1),
              ("heartbeat", 1), ("snapshot_status", 1), ("unreachable", 0), ("new_term", 1)]),
    "reno": ([TCP + "/congestion/reno.rs"], "reno.rs", ["Reno"], SMOL,
             [("ack", 1), ("dup_ack", 0), ("loss", 1), ("rto", 1), ("remote_window", 1)]),
    "rtt": ([TCP + ".rs", "smoltcp/src/time.rs"], "rtt.rs", ["RttEstimator"], SMOL,
            [("sample", 1), ("rto", 0)]),
    "threshold": (THRESHOLD, "threshold.rs", ["ThresholdParam"], {}, []),
    # Held out: the lowering was written for the types above, then run on these unchanged.
    "inflights": ([RAFT + "inflights.rs"], None, ["Inflights"], {}, []),
    "majority": (["raft-rs/src/quorum/majority.rs"], None, ["Configuration"], {}, []),
    "cubic": ([TCP + "/congestion/cubic.rs"], None, ["Cubic"], SMOL, []),
    "time": (["smoltcp/src/time.rs"], None, ["Duration", "Instant"], SMOL, []),
}
HELD_OUT = ("inflights", "majority", "cubic", "time")

# A one-token change to the upstream text for each stateful component.
MUTANTS = {
    # Drop the lower clamp of next_idx, so a stale hint can rewind it below matched.
    "raft": ("if self.next_idx < self.matched + 1 {", "if self.next_idx < self.matched {"),
    # Undo the zero-length ACK fix.
    "reno": ("if len == 0 {", "if len == 1 {"),
    # Forget to restart the retransmission counter.
    "rtt": ("if self.rto_count >= 3 {", "if self.rto_count > 3 {"),
}


def program(name, mutant=False):
    files, harness, _, options, _ = SPECS[name]
    texts = [source(f) for f in files]
    if name == "raft":
        if source("raft-rs/src/raft.rs").count(INDEX) != 1:
            raise ValueError("INVALID_INDEX changed")
        texts.append(INDEX)
    if mutant:
        old, new = (s.encode() for s in MUTANTS[name])
        if texts[0].count(old) != 1:
            raise ValueError("mutation site changed")
        texts[0] = texts[0].replace(old, new)
    if harness:
        texts.append((HERE / "harness" / harness).read_bytes())
    return Program(texts, **options)


def types(name):
    return SPECS[name][2] + (["Sys"] if SPECS[name][1] else [])


def system(name, mutant=False):
    return Component(program(name, mutant), "Sys")


def coverage(p, names):
    """{(type, method, trait): None or the Unsupported that blocks it}. Every method of
    every impl block is attempted with fully symbolic inputs."""
    out = {}
    for name in names:
        for fn in p.methods(name):
            try:
                attempt(p, name, fn)
                out[name, fn.name, fn.trait] = None
            except Unsupported as e:
                out[name, fn.name, fn.trait] = e
    return out


def attempt(p, name, fn):
    c = Component(p, name)
    args = [None if ty == "opaque" else
            {k: term(f"{n}.{k}", t) for k, t in c.scalars(ty).items()} if ty[0] == "struct" else term(n, ty)
            for n, ty in c.params(fn.name)]
    return c.call(fn.name, c.fresh("self")[0] if receiver(fn) else None, args)


def receiver(fn):
    return any(k.type == "self_parameter" for k in kids(field(fn.node, "parameters")))
