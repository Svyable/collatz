#!/usr/bin/env python3
"""Profile ray ceiling: exact finite checks. No Collatz/Residual11/
StepOn/discharge claim. Certifies: (1) exactly 29/222 survivors
meet at equal clock with odd-count difference 2 (the necessary
condition for any parity-uniform Profile ray, Ceiling.lean
ray_necessary); the other 193 enter the {1,2} cycle (a<=275)
with neither residue class mod 2 giving meet+difference-2, so
by no_meet_after_cycle no ray at any modulus/clock licenses
them, ever. (2) x3 composition: step density >> direct, but
both-steps intersection < direct, and every fixed intermediate
form u+432k (u<432, m<=28) covers <=2/222 survivors. (3) The
7 new Lean survivor rays (m<=45) + CoveredAdj."""
import csv, sys
from pathlib import Path

def req(cond, msg):
    if not cond:
        raise SystemExit(f"CHECK FAILED: {msg}")

tsv = Path(sys.argv[1]) if len(sys.argv) > 1 else \
    Path(__file__).resolve().parent.parent / "m1-direct-profile" / "upstream-m1-survivors.tsv"
rows = list(csv.DictReader(open(tsv), delimiter="\t"))
req(len(rows) == 222, "222 survivors")
data = [(int(r["j"]), 2 + 3 * int(r["j"])) for r in rows]

def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

# --- (1) equal-clock meet with difference 2, and cycle certificate
meet29 = []
cert193 = []
for j, k in data:
    x, y = 10 + 144 * k, 89 + 1296 * k
    oL = oR = a = 0
    hit = None
    while not (x in (1, 2) and y in (1, 2)):
        if hit is None and x == y and oL == oR + 2:
            hit = a
        if x & 1: oL += 1
        if y & 1: oR += 1
        x, y = T(x), T(y)
        a += 1
        req(a <= 400, f"cycle entry bound j={j}")
    if hit is not None:
        meet29.append((j, k, hit))
    else:
        # entry hypotheses of no_meet_after_cycle at A=a and A+1
        d0, d1 = oL - oR, (oL + (x & 1)) - (oR + (y & 1))
        req(d0 != 2 or x != y, f"entry class0 j={j}")
        req(d1 != 2 or T(x) != T(y), f"entry class1 j={j}")
        cert193.append((j, k, a, d0, d1))
req(len(meet29) == 29, f"29 meet, got {len(meet29)}")
req(len(cert193) == 193, f"193 certified, got {len(cert193)}")
req(max(c[2] for c in cert193) <= 275, "cycle entry a<=275")
req(max(m[2] for m in meet29) == 122, "last meet a=122")
# positive controls (#94 rays) and falsifier (j=741 never)
req((18369, 55109, 24) in meet29 and (421110, 1263332, 29) in meet29,
    "positive controls 18369/421110")
req(all(j != 741 for j, _, _ in meet29), "falsifier j=741 not ray-licensable")
# boundary: exactly 3 of the 193 have d1 == 2 (opposite cycle points)
bnd = [c for c in cert193 if c[4] == 2]
req([c[0] for c in bnd] == [54006, 92224, 244470] or
    sorted(c[0] for c in bnd) == [54006, 92224, 244470],
    f"boundary d1=2 exceptions {bnd}")
print(f"equal-clock meet + diff2: {len(meet29)}/222 (a<=122); "
      f"cycle-certified never-ray: {len(cert193)}/222 (entry a<=275)")
print("meet29 j:", [m[0] for m in sorted(meet29, key=lambda z: z[2])])

# --- ray simulation (affine forms), as in #94 check.py
def raygen(r, m, La0, Lc0, Ra0, Rc0):
    M = 1 << m
    La, Lc, Ra, Rc = La0 + Lc0 * r, Lc0 * M, Ra0 + Rc0 * r, Rc0 * M
    for a in range(1, m + 5):
        if La & 1: La, Lc = (3 * La + 1) // 2, 3 * Lc // 2
        else: La, Lc = La // 2, Lc // 2
        if Ra & 1: Ra, Rc = (3 * Ra + 1) // 2, 3 * Rc // 2
        else: Ra, Rc = Ra // 2, Rc // 2
        if La == Ra and Lc == Rc:
            return a
    return None

# direct ray coverage curve (extends #94 m<=25 to m<=60)
for m, expect in [(25, 2), (35, 4), (45, 9), (60, 16)]:
    cov = sum(1 for _, k in data if raygen(k % (1 << m), m, 10, 144, 89, 1296))
    req(cov == expect, f"direct coverage m={m}: {cov} != {expect}")
    print(f"direct ray coverage m<={m} (class at m): {cov}/222")

# 7 new Lean rays: minimal modulus and clock, CoveredAdj
def cov_adj(j):
    return (j % 8 == 7 or j % 16 == 5 or j % 32 in (24, 9) or
            j % 64 in (0, 1) or j % 128 in (112, 4, 17) or
            j % 256 in (16, 100, 246, 241))
NEW = [(38656, 115970, 33, 37), (11008, 33026, 35, 39),
       (8438, 25316, 39, 43), (2433, 7301, 40, 44),
       (102756, 308270, 42, 46), (71488, 214466, 44, 48),
       (219664, 658994, 45, 49)]
for j, k, m, a in NEW:
    req(k == 2 + 3 * j and cov_adj(j), f"new ray j={j} CoveredAdj")
    req(raygen(k % (1 << m), m, 10, 144, 89, 1296) == a == m + 4,
        f"new ray j={j} clock")
    req(all(raygen(k % (1 << mm), mm, 10, 144, 89, 1296) is None
            for mm in range(5, m)), f"new ray j={j} minimal m")
    print(f"new Lean ray j={j} k={k}+2^{m}t clock {a} + CoveredAdj")

# --- (2) x3 composition killed
# universal first step (symbolic spot-check; Lean proves all k)
for k in range(2000):
    x, y = 10 + 144 * k, 32 + 432 * k
    for _ in range(3):
        x, y = T(x), T(y)
    req(x == y == 4 + 54 * k, f"triple universal k={k}")
print("triple step universal: T^3(10+144k)=T^3(32+432k)=4+54k (Lean, all k)")
# step vs direct density and intersection at m=18
m = 18
c_step = c_both = c_direct = 0
for r in range(1 << m):
    s1 = raygen(r, m, 10, 144, 29, 432)
    s2 = raygen(r, m, 29, 432, 89, 1296)
    d = raygen(r, m, 10, 144, 89, 1296)
    c_step += bool(s1); c_both += bool(s1 and s2); c_direct += bool(d)
req((c_step, c_both, c_direct) == (28720, 538, 1730),
    f"m=18 census {(c_step, c_both, c_direct)}")
print(f"m=18: x3 step {c_step} classes, both-steps {c_both}, "
      f"direct {c_direct} (intersection < direct: composition loses)")
# every fixed intermediate u+432k, u<432, both steps m<=28: <=2/222
best = 0
for u in range(432):
    s1 = {i for i, (_, k) in enumerate(data)
          if any(raygen(k % (1 << mm), mm, 10, 144, u, 432)
                 for mm in range(5, 29))}
    s2 = {i for i, (_, k) in enumerate(data)
          if any(raygen(k % (1 << mm), mm, u, 432, 89, 1296)
                 for mm in range(5, 29))}
    best = max(best, len(s1 & s2))
req(best == 2, f"free-u best both-steps {best} != 2")
print("free intermediate u<432: best both-steps coverage m<=28 is "
      "2/222 = direct ray (u=32 step1 universal 222/222, step2 2/222)")
print("PROFILE-RAY-CEILING CHECK OK")
