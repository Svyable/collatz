#!/usr/bin/env python3
"""Profile ray license: exact finite checks. No Collatz/Residual11/
StepOn/discharge claim. A parity-uniform ray on k = r + 2^m t is a
single affine word each side; simulated as (const, coeff) pairs.
Checks: 12 Lean rays (join, clock, odd counts, residues); minimality
of the 10 needed-residue rays; survivor coverage curve m = 11..25."""
import csv, sys
from pathlib import Path
tsv = Path(sys.argv[1]) if len(sys.argv) > 1 else \
    Path(__file__).resolve().parent.parent / "m1-direct-profile" / "upstream-m1-survivors.tsv"
rows = list(csv.DictReader(open(tsv), delimiter="\t"))
assert len(rows) == 222
data = [(int(r["j"]), 2 + 3 * int(r["j"])) for r in rows]
assert all(int(r["b"]) == 3178 + 4608 * int(r["j"]) for r in rows)

def ray(r, m):
    """First equal-clock affine join for class k = r mod 2^m, a <= m+4.
    Returns (a, oL, oR, end) or None. Parity is uniform in t because
    coeff v2 before step i is 4 + m - i >= 1 for i <= m+3."""
    M = 1 << m
    La, Lc, Ra, Rc = 10 + 144 * r, 144 * M, 89 + 1296 * r, 1296 * M
    oL = oR = 0
    for a in range(1, m + 5):
        if La % 2 == 0: La //= 2; Lc //= 2
        else: La = (3 * La + 1) // 2; Lc = 3 * Lc // 2; oL += 1
        if Ra % 2 == 0: Ra //= 2; Rc //= 2
        else: Ra = (3 * Ra + 1) // 2; Rc = 3 * Rc // 2; oR += 1
        if La == Ra and Lc == Rc:
            assert oL == oR + 2  # equal-clock theorem, computationally
            assert 2**a * Lc == 144 * M * 3**oL
            assert 2**a * Rc == 1296 * M * 3**oR
            return a, oL, oR, (La, Lc)
    return None

# (name, r, m, a) -- the 12 rays proved in Rays.lean
RAYS = [("res1",18241,16,20),("res2",479682,19,23),("res4",3332,15,19),
        ("res5",218949,18,22),("res10",546858,20,24),("res14",118414,17,21),
        ("res17",126385,17,21),("res18",731442,23,27),("res21",88789,22,26),
        ("res29",86237,17,21),("survivor18369",55109,20,24),
        ("survivor421110",1263332,25,29)]
for name, r, m, a in RAYS:
    got = ray(r, m)
    assert got is not None and got[0] == a == m + 4, (name, got)
    print(f"ray {name}: k={r}+2^{m}t k%32={r%32} clock a={a} "
          f"odd {got[1]}/{got[2]} end={got[3]}")
# minimality: no ray with that k%32 at any smaller modulus
for name, r, m, a in RAYS[:10]:
    res = r % 32
    for mm in range(5, m):
        assert all(ray(rr, mm) is None for rr in range(res, 1 << mm, 32)), (name, mm)
    print(f"ray {name}: minimal modulus m={m} for k%32={res} (none at m<{m})")
# survivor coverage: class of k=2+3j mod 2^m is a ray
def cov_adj(j):
    return (j % 8 == 7 or j % 16 == 5 or j % 32 in (24, 9) or
            j % 64 in (0, 1) or j % 128 in (112, 4, 17) or
            j % 256 in (16, 100, 246, 241))
expect = {**{m: 0 for m in range(11, 20)}, **{m: 1 for m in range(20, 25)}, 25: 2}
for m in range(11, 26):
    cov = [(j, k) for j, k in data if ray(k % (1 << m), m)]
    print(f"m={m}: ray classes cover {len(cov)}/222 survivor k=2+3j {cov}")
    assert len(cov) == expect[m], (m, cov)
assert cov_adj(18369) and cov_adj(421110)
print("survivors j=18369 (k=55109) and j=421110 (k=1263332): "
      "Profile(k) by ray + CoveredAdj(j); Q(B) comparison follows via "
      "merged profile_of_covered_and_small. No StepOn claim.")
print("PROFILE-RAY CHECK OK")
