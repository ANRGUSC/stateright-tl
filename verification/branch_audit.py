"""Reject missing theorem audits and nonstandard Lean dependencies."""
import json
import re
import sys
from pathlib import Path

allowed = {"propext", "Classical.choice", "Quot.sound"}
source, log = map(Path, sys.argv[1:])
names = re.findall(r"^#print axioms ([\w.]+)$", source.read_text(), re.M)
text = log.read_text()
if not names or re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b", source.read_text()):
    sys.exit(f"Missing audits or forbidden declaration in {source}")
manifest = json.loads(Path(__file__).with_name("branch_theorems.json").read_text())
required = manifest[source.name]
if names != [n if source.name == "BranchAudit.lean" else n.split(".")[-1] for n in required]:
    sys.exit(f"Changed theorem inventory in {source.name}")
for name in required:
    pat = rf"'{re.escape(name)}' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
    match = re.search(pat, text)
    if not match:
        sys.exit(f"Missing Lean dependency report for {name}")
    extras = {s.strip() for s in (match[1] or "").split(",") if s.strip()} - allowed
    if extras:
        sys.exit(f"Unexpected axioms for {name}: {extras}")
