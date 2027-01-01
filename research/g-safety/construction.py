"""Three construction methods for each of three builds on identical tables."""
import hashlib
import importlib.util
import json
from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SG = ROOT / "sanguine"
sys.path.insert(0, str(SG / "pilot"))
from scale import validate, safe_labels, table_file, parse, run, require, STAGES

PIN = "1b4fc12738170929b78e71de32bb42610ffe1b58"
CASES = tuple(binary+"-"+mode for mode in ("generic","dense","direct") for binary in ("base","both","blood"))


def revision(path):
    subprocess.run(["git","diff","--exit-code","HEAD"], cwd=path, check=True)
    return subprocess.check_output(["git","rev-parse","HEAD"], cwd=path, text=True).strip()


def compare(path, tmp, expected, rotation):
    g = json.loads(path.read_bytes())
    edges = validate(g)[-1]
    labels = safe_labels(g)
    table = table_file(g, tmp)
    digest = hashlib.sha256(table.read_bytes()).hexdigest()
    ag = hashlib.sha256(labels).hexdigest()
    require(digest == expected["input_sha256"] and ag == expected["ag_sha256"],
            "input or oracle changed")
    require(g["native"] == expected["native_path"], "native witness changed")
    order = CASES[rotation:] + CASES[:rotation]
    blocks = {key: [] for key in order}
    for key in order + order[::-1]:
        binary, mode = key.split("-")
        if mode == "generic":
            mode = "safety" if binary == "blood" else "fast"
        output, peak = run(ROOT / "variants" / binary, mode, table)
        blocks[key].append(dict(parse(output, labels), peak_kib=peak))
    medians = {}
    for key, group in blocks.items():
        samples = [row for b in group for row in b["trials_ns"]]
        medians[key] = dict(zip(STAGES, map(median,zip(*samples))))
        medians[key]["peak_kib"] = max(b["peak_kib"] for b in group)
    out = dict(name=path.stem, states=len(labels), edges=edges, input_sha256=digest,
               ag_sha256=ag, native=g["native"], order=order, blocks=blocks, medians=medians)
    print("CONSTRUCTION", json.dumps(out,separators=(',',':')), flush=True)
    return out


def main():
    require(revision(SG) == PIN, "Sanguine revision mismatch")
    report = dict(srtl=revision(ROOT), sanguine=PIN, stages=STAGES, results=[])
    reference = json.loads((SG / "pilot/evidence/scale.json").read_text())
    consensus = ROOT / "integration/symbolic/consensus"
    raft = consensus / "raft"
    subprocess.run(["cargo","build","--release","--locked"], cwd=raft, check=True)
    spec = importlib.util.spec_from_file_location("exports", consensus / "malachite/exports.py")
    exports = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(exports)
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        for i, ref in enumerate(reference):
            path = tmp / (ref['name'] + '.json')
            if i == 0:
                subprocess.run([raft / "target/release/srtl-raft-export", "3", "9",
                                "normal", "1600000", path],check=True)
            else:
                fault = ref['name'].endswith('fault')
                exports.export(tmp, exports.build(fault), 0, 3, 11, fault)
            report["results"].append(compare(path, tmp, ref, i*4))
            (ROOT / "construction.json").write_text(json.dumps(report,indent=2))
    require(len(report["results"]) == 3, "missing table")


if __name__ == "__main__":
    main()
