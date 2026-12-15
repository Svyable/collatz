#!/usr/bin/env python3
"""Uniform b0 license/clock attack: exact finite checks.
No Collatz/Residual11/StepOn/discharge claim. Q(B) for
B=3178+4608j reduces (PaidGlue profile_of_covered_and_small) to
CoveredAdj(j) + Q(b0), b0=298+432j, Q(b0)=Profile(2+3j).
Checks: CoveredAdj 222/222; recursion/gate-free form impossible
(k=2+3j mod 32 never 22); direct Q(b0)/Q(B) orbit-join caps;
uniform affine Profile-ray search coverage 0/222."""
import csv, collections, statistics, sys
from pathlib import Path
tsv = Path(sys.argv[1]) if len(sys.argv) > 1 else \
    Path(__file__).resolve().parent.parent / "m1-direct-profile" / "upstream-m1-survivors.tsv"
rows = list(csv.DictReader(open(tsv), delimiter="\t"))
assert len(rows) == 222
js = [int(r["j"]) for r in rows]
assert all(int(r["b"]) == 3178 + 4608 * int(r["j"]) and
           int(r["b0"]) == 298 + 432 * int(r["j"]) for r in rows)
def cov_adj(j):
    return (j % 8 == 7 or j % 16 == 5 or j % 32 in (24, 9) or
            j % 64 in (0, 1) or j % 128 in (112, 4, 17) or
            j % 256 in (16, 100, 246, 241))
assert all(cov_adj(j) for j in js)
print("CoveredAdj(j) 222/222: Q(B) <= Q(b0) is the single license gap")
# uniform (all j, exhaustive mod 256): CoveredAdj => k%32 != 22
kmods = sorted({(2 + 3 * j) % 32 for j in range(256) if cov_adj(j)})
assert 22 not in kmods
print(f"uniform: CoveredAdj(j) => (2+3j)%32 in {kmods}, never 22; "
      "adjacent recursion + gate-free form 22+32t impossible for Q(b0)")
print("222 k%32:", sorted(collections.Counter((2 + 3 * j) % 32 for j in js).items()))
def T(n): return n // 2 if n % 2 == 0 else (3 * n + 1) // 2
def minjoin(x, y, cap=400):
    bx, by, a, b = {x: 0}, {y: 0}, x, y
    for i in range(1, cap + 1):
        a = T(a); bx.setdefault(a, i); b = T(b); by.setdefault(b, i)
        common = set(bx) & set(by)
        if common: return min(max(bx[c], by[c]) for c in common)
    return None
for name, f, expect in [
        ("Q(b0)", lambda j: (298 + 432 * j, 9 * (298 + 432 * j) - 1), (24, 129, 270, 8)),
        ("Q(B)", lambda j: (3178 + 4608 * j, 9 * (3178 + 4608 * j) - 1), (29, 134, 275, 5))]:
    caps = [minjoin(*f(j)) for j in js]
    got = (min(caps), int(statistics.median(caps)), max(caps), sum(c <= 48 for c in caps))
    print(f"{name} direct join cap min/med/max {got[0]}/{got[1]}/{got[2]}, <=48: {got[3]}/222")
    assert got == expect, (name, got)
def orbit(x, cap):
    d = {}
    for i in range(cap + 1):
        d.setdefault(x, i); x = T(x)
    return d
ks = [2 + 3 * j for j in js]
for M, expect_classes in [(32, 0), (128, 0), (256, 1), (1024, 4), (4096, 17)]:
    hits = set()
    for r in range(M):
        cand = None
        for s in range(3):
            k = r + M * (s + 1)
            L, R = orbit(10 + 144 * k, 96), orbit(89 + 1296 * k, 96)
            pairs = {(L[c], R[c]) for c in set(L) & set(R)}
            cand = pairs if cand is None else cand & pairs
            if not cand: break
        if cand: hits.add(r)
    cov = sum(1 for k in ks if k % M in hits)
    print(f"affine Profile rays mod {M} cap<=96: {len(hits)} classes, covers {cov}/222")
    assert len(hits) == expect_classes and cov == 0
print("B0-UNIFORM OK (finite/computational + Lean obstruction; no discharge claim)")
