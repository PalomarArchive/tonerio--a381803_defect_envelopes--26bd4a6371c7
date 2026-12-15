"""Run on an idle checkout. Change one public claim at a time, then restore and recheck."""
from pathlib import Path
import hashlib
import os
import subprocess
import sys

os.chdir(Path(__file__).resolve().parents[1])
args = sys.argv[1:]
if args not in ([], ["--inadvisably-no-sandbox"]):
    raise SystemExit("usage: python3 scripts/test-tampering.py [--inadvisably-no-sandbox]")
cmd = ["lake", "comparator", *args]
source = Path("Challenge.lean")
original = source.read_bytes()
mutations = [
    ("fiber_16799", "(fiber 16799).ncard = 11", "(fiber 16799).ncard = 12"),
    ("fiber_16799", "(fiber 16799).ncard = 11", "(fiber 16799).ncard = 10"),
    ("fiber_720719999", "34 ≤ (fiber 720719999)", "35 ≤ (fiber 720719999)"),
    ("quadratic", "n ≤ 2 * x ^ 2", "n ≤ 1 * x ^ 2"),
    ("second_cubic", "n ≠ 162", "n ≠ 163"),
    ("outer_counts", "(outer 720719999).ncard = 15", "(outer 720719999).ncard = 16"),
]
try:
    for name, old, new in mutations:
        if original.count(old.encode()) != 1:
            raise SystemExit(f"ambiguous mutation {name}")
        mutant = original.replace(old.encode(), new.encode())
        print(name, old, "→", new, hashlib.sha256(mutant).hexdigest(), flush=True)
        source.write_bytes(mutant)
        p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        print(p.stdout, flush=True)
        mismatch = f"theorem statement do not match: 'A381803.{name}'"
        if p.returncode != 1 or mismatch not in p.stdout or "Build completed successfully" not in p.stdout:
            raise SystemExit(f"unexpected comparator result for {name}")
        print("Rejected as expected", name, flush=True)
finally:
    source.write_bytes(original)
print("Restored", hashlib.sha256(source.read_bytes()).hexdigest(), flush=True)
subprocess.run(["lake", "--wfail", "build"], check=True)
subprocess.run(cmd, check=True)
