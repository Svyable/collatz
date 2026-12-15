#!/usr/bin/env python3
"""Affine license rigidity census. No Collatz/Residual11/StepOn/
discharge claim.

For each of the 222 Residual11 survivors (k = 2+3j), scan the
concrete equal-clock orbit pair (T^a L, T^a R), L=10+144k,
R=89+1296k, up to {1,2}-cycle entry, for the necessary concrete
conditions of every licensed parity-uniform affine defect join
(Rigidity.lean: affine_join_rigid / defect_rigid force equal
clocks and exact odd-count difference; entry_form_wall makes
licensed-form conditions finite):

  ray               x=y, oL=oR+2
  self-similar      y=9x-1, x=10 mod 144, 3^oL<2^a (contraction)
  triple            y=3x+2, x=10 mod 144
  inverse-triple    x=3y+2, y=10 mod 144
  inverse-self-sim  x=9y-1, y=10 mod 144, 3^oR<2^a (contraction)

Verdict: ray 29/222; never-ray 193; of those, exactly 2
(j=182262, 485366) have an inverse-self-similar licensed join
(Lean: Profile(546788)<->Profile(278), Profile(1456100)<->
Profile(520)); the other 191 have no licensed affine defect
join at any clock or modulus. Unequal-clock affine joins are
excluded for all 193 by affine_join_rigid + the ray census.
"""
import csv
import sys
from pathlib import Path


def req(cond, msg):
    if not cond:
        raise SystemExit(f"CHECK FAILED: {msg}")


tsv = Path(sys.argv[1]) if len(sys.argv) > 1 else \
    Path(__file__).resolve().parent.parent / "m1-direct-profile" \
    / "upstream-m1-survivors.tsv"
rows = list(csv.DictReader(open(tsv), delimiter="\t"))
req(len(rows) == 222, "222 survivors")
data = [(int(r["j"]), 2 + 3 * int(r["j"])) for r in rows]


def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def scan(j, k):
    """Licensed-join hits on concrete orbits up to cycle entry."""
    x, y = 10 + 144 * k, 89 + 1296 * k
    oL = oR = a = 0
    hits = {}
    while True:
        if x == y and oL == oR + 2:
            hits.setdefault("ray", a)
        if a >= 1 and y == 9 * x - 1 and x % 144 == 10 and 3 ** oL < 2 ** a:
            hits.setdefault("selfsim", (a, (x - 10) // 144))
        if a >= 1 and y == 3 * x + 2 and x % 144 == 10:
            hits.setdefault("triple", (a, (x - 10) // 144))
        if a >= 1 and x == 3 * y + 2 and y % 144 == 10:
            hits.setdefault("inv-triple", (a, (y - 10) // 144))
        if a >= 1 and x == 9 * y - 1 and y % 144 == 10 and 3 ** oR < 2 ** a:
            hits.setdefault("inv-selfsim", (a, (y - 10) // 144))
        if a >= 1 and y == 9 * x - 1:
            hits.setdefault("selfsim-any", a)  # detection control only
        if x in (1, 2) and y in (1, 2):
            return hits, a
        oL += x & 1
        oR += y & 1
        x, y = T(x), T(y)
        a += 1
        req(a <= 400, f"cycle entry bound j={j}")


results = {j: scan(j, k) for j, k in data}
ray = sorted(j for j, (h, _) in results.items() if "ray" in h)
never = sorted(j for j, (h, _) in results.items() if "ray" not in h)
req(len(ray) == 29, f"ray 29, got {len(ray)}")
req(len(never) == 193, f"never-ray 193, got {len(never)}")
for kind in ("selfsim", "triple", "inv-triple"):
    got = [j for j in never if kind in results[j][0]]
    req(got == [], f"{kind} licensed among never-ray: {got}")
inv = sorted(j for j in never if "inv-selfsim" in results[j][0])
req(inv == [182262, 485366], f"inv-selfsim exactly 2, got {inv}")
req(results[182262][0]["inv-selfsim"] == (68, 278), "182262 clock/k'")
req(results[485366][0]["inv-selfsim"] == (59, 520), "485366 clock/k'")
req(max(a for _, a in results.values()) <= 275, "entry a<=275")
print(f"ray {len(ray)}/222; never-ray {len(never)}/222; "
      f"inv-selfsim licensed {inv}; "
      f"no licensed affine defect join {len(never) - len(inv)}/193")

# Positive controls: known rays; selfsim-any detection (j=741
# re-enters y=9x-1 concretely but never in licensed form).
req(18369 in ray and 421110 in ray, "positive ray controls")
req("selfsim-any" in results[741][0], "positive detection j=741")
# Falsifier: j=741 has no licensed join of any kind.
req(all(k not in results[741][0] for k in
        ("ray", "selfsim", "triple", "inv-triple", "inv-selfsim")),
    "falsifier j=741 unlicensed")
# Boundary: the 3 opposite-cycle diff-2 survivors stay unlicensed.
for j in (54006, 92224, 244470):
    req(j in never and "inv-selfsim" not in results[j][0],
        f"boundary j={j}")

# Independent re-derivation: affine forms over k = r + 2^m t for
# the two reductions; coefficient relation vL = 9 vR, licensed
# form, contraction beta < 2^m, and concrete t=0 values match.
for j, k, m, a_exp, kp_exp in [(182262, 546788, 70, 68, 278),
                               (485366, 1456100, 60, 59, 520)]:
    req(k == 2 + 3 * j, "k=2+3j")
    M = 1 << m
    r = k % M
    La, Lc, Ra, Rc = 10 + 144 * r, 144 * M, 89 + 1296 * r, 1296 * M
    oL = oR = 0
    hit = None
    for a in range(0, m + 15):
        if a >= 1 and La == 9 * Ra - 1 and Lc == 9 * Rc \
                and Ra % 144 == 10 and Rc % 144 == 0 and Rc // 144 < M:
            hit = (a, (Ra - 10) // 144, Rc // 144, oL, oR)
            break
        req(Lc % 2 == 0 and Rc % 2 == 0, "parity-uniform coefficients")
        if La & 1:
            La, Lc, oL = (3 * La + 1) // 2, 3 * Lc // 2, oL + 1
        else:
            La, Lc = La // 2, Lc // 2
        if Ra & 1:
            Ra, Rc, oR = (3 * Ra + 1) // 2, 3 * Rc // 2, oR + 1
        else:
            Ra, Rc = Ra // 2, Rc // 2
    req(hit is not None and hit[0] == a_exp and hit[1] == kp_exp,
        f"affine re-derivation j={j}: {hit}")
    req(hit[3] == hit[4] + 4, f"odd-diff 4 (defect_rigid) j={j}")
    print(f"j={j}: family k={r}+2^{m}t -> k'={hit[1]}+{hit[2]}t "
          f"at clock {hit[0]}, odd {hit[3]}/{hit[4]}")

# Arithmetic control: 3^p 2^b = 3^q 2^a rigidity, brute force.
seen = {}
for p in range(13):
    for b in range(13):
        v = 3 ** p * 2 ** b
        req(seen.setdefault(v, (p, b)) == (p, b), "pow23 uniqueness")
print("pow23 rigidity brute control p,b<=12 OK")
print("ALL CHECKS PASSED")
