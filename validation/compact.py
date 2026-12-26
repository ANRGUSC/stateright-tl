"""Run from repository root after building the compact release example on Linux."""
import random
import subprocess

rng = random.Random(20261226)
print("round,mask,build_us,checked_us,peak_kib", flush=True)
for trial in range(12):
    order = list(range(18))
    rng.shuffle(order)
    for mask in order:
        row = subprocess.check_output(
            ["target/release/examples/compact", str(mask)], text=True
        ).strip()
        print(f"{trial},{row}", flush=True)
