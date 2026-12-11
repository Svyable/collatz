from pathlib import Path
import csv
import hashlib
import re

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "upstream-m1-survivors.tsv"
LEAN = ROOT / "M1DirectProfile.lean"

def first_one(n):
    for i in range(1001):
        if n == 1:
            return i
        n = n // 2 if n % 2 == 0 else (3*n+1)//2
    raise AssertionError("clock cap")

assert hashlib.sha256(SOURCE.read_bytes()).hexdigest() == (
    "bea5c671c0154fb4787f5cd763d1e98070d34b942a998e33cec14cce2e7090b3"
)
with SOURCE.open(newline="") as f:
    bs = [int(r["b"]) for r in csv.DictReader(f, delimiter="\t")]
rows = [tuple(map(int, row)) for row in re.findall(r"⟨(\d+), (\d+), (\d+)⟩", LEAN.read_text())]
assert len(bs) == len(set(bs)) == len(rows) == 222
assert all(b > 0 and b % 144 == 10 for b in bs)
assert rows == [(b, first_one(b), first_one(9*b-1)) for b in bs]
assert max(l for _, l, _ in rows) == 234
assert max(r for _, _, r in rows) == 281
print("222 exact parent rows, 444 independent first-hit clocks")
