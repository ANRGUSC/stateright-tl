"""From integration/symbolic, with MANYAN and SPOCK set to native binaries."""
import csv
import json
import os
import subprocess
import sys

for key in ("SPOCK", "MANYAN"):
    assert os.access(os.environ[key], os.X_OK)
os.environ.pop("Z3", None)
w = csv.writer(sys.stdout)
w.writerow("model size depth variant rep mode status route reason us".split())
cases = [(m,n,6) for m in ("raft","reno") for n in (16,256,512,2048,4096)]
cases += [("tally",n,n) for n in (4,6,8)]
for model,n,d in cases:
    for variant in ("ok","mutant"):
        for rep in range(1,6):
            modes = ["baseline","portfolio","auto"]
            if rep % 2 == 0:
                modes.reverse()
            for mode in modes:
                r = json.loads(subprocess.check_output([
                    "target/release/adaptive",mode,model,str(n),str(d),variant]))
                w.writerow([model,n,d,variant,rep,mode]+[r[k] for k in ("status","route","reason","us")])
                sys.stdout.flush()
                assert r["status"] in (["bounded","proved"] if variant=="ok" else ["violation"]),r
