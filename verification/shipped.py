"""Fail unless the crate compiles src/temporal/kernel.rs, unconditionally within
the temporal module, and calls it. Takes the repository root."""
import re
import sys
from pathlib import Path

src = Path(sys.argv[1]) / "src"


def code(path):
    # Comments do not count. No string in these files contains //.
    text = re.sub(r"/\*.*?\*/", "", path.read_text(), flags=re.S)
    return re.sub(r"//[^\n]*", "", text)


def need(condition, message):
    if not condition:
        sys.exit("shipped.py: " + message)


for path in src.rglob("*.rs"):
    need(not re.search(r"#!?\s*\[[^\]]*\bpath\s*=", code(path)), f"{path} redirects a module.")
    need(path.name == "kernel.rs" or not re.search(r"include\s*!", code(path)), f"{path} includes code.")

lib, temporal, lower = (code(src / p) for p in ("lib.rs", "temporal/mod.rs", "temporal/lower.rs"))
attributes = r"((?:#!?\[[^\]]*\]\s*)*)"
found = re.findall(attributes + r"([^\n;{}]*)\bmod\s+temporal\b", lib)
need(found == [('#[cfg(feature = "temporal")]\n', "pub ")], "lib.rs must have a plain temporal module.")
found = re.findall(attributes + r"([^\n;{}]*)\bmod\s+kernel\s*(;|\{)", temporal)
need(len(found) == 1 and found[0][1:] == ("", ";"), "temporal/mod.rs must have one plain kernel module.")
need(re.fullmatch(r"(#\[allow\([\w:,\s]*\)\]\s*)?", found[0][0]), "the kernel module may only allow lints.")
need(not (src / "temporal/kernel").exists(), "there must be no other kernel module.")
for name in ("check", "refute", "feasible"):
    need(re.search(rf"\|w\| kernel::{name}\(", lower), f"lower.rs must call kernel::{name}.")

# Check wiring separately from the semantic proofs of the translated functions.
extract = code(src.parent / "verification/extract/src/lib.rs")
for module, (host, calls) in {
    "ctl_step": ("ctl", ["drive", "threshold"]),
    "star_step": ("lower", ["star_step::step", "star_step::run"]),
    "shared_step": ("ctl_star", ["shared_step::agrees"]),
    "roots": ("ctl_star", ["roots::decide"]),
}.items():
    found = re.findall(attributes + rf"([^\n;{{}}]*)\bmod\s+{module}\s*(;|{{)", temporal)
    need(len(found) == 1 and found[0][1:] == ("", ";"), f"Expected one plain {module} module.")
    need(re.fullmatch(r"(#\[allow\([\w:,\s]*\)\]\s*)?", found[0][0]), f"Unexpected attribute on {module}.")
    need(f'#[path = "../../../src/temporal/{module}.rs"]\npub mod {module};' in extract,
         f"Missing extraction of {module}.")
    source = code(src / f"temporal/{host}.rs")
    for call in calls:
        need(re.search(rf"\b{call}\(", source), f"{host}.rs must call {call}.")
