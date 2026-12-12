#!/usr/bin/env python3
"""K81 verification pass (independent of the main run's caches).

1. Ray-witness check: for every recorded HIT B, recompute from the decoded
   rows that the witness ray hits B and its source survives (direct drops()).
2. test4 discrimination check: test4_replay on random B (in S and not in S)
   across [196609, 2^31) — is test4 ever True? (If never True anywhere, the
   all-False on S-parents would be vacuous; if True somewhere, it discriminates.)
3. Large-B S-parents: test4 on S-parents with B >= 196609 (where paid labels
   can exist) — is Residual11 still automatic there?
4. M1 overlap: of the 26 S-hits in global j<2000 on b(j), how many lie in the
   13 certified adjacent progressions (the 269)?
5. Atlas chart identities for the 7 hitting charts (from charts.json).
"""
import importlib.util
import json
import math
import random
from pathlib import Path

M6 = "/home/hatch/workspace/collatz/backward-m6/scripts/backward_m6_residual_closure.py"
SRC = "/home/hatch/workspace/collatz/backward-m10/TriplingMersenneSupport.lean"
RES = Path("/home/hatch/workspace/collatz/backward-k81/research/backward-k81-results.json")
ATLAS = "/home/hatch/workspace/erdos-cook/backward-sweep/atlas-depth10/charts.json"

spec = importlib.util.spec_from_file_location("m6", M6)
m6 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m6)

rows = m6.decode(Path(SRC).read_text())
res = json.loads(RES.read_text())
atlas = json.loads(Path(ATLAS).read_text())

# --- 1. ray-witness check for every HIT
bad = 0
n_hits = 0
for r in res["results"]:
    for h in r.get("residual11_hits", []):
        n_hits += 1
        B, (ri, t, src) = h["B"], h["ray"]
        n, s, b, d = rows[ri]
        ok = (B >= b and (B - b) % d == 0 and (B - b) // d == t
              and n + s * t == src and m6.survives(src))
        if not ok:
            bad += 1
            print("BAD WITNESS", r["set"], r["id"], h)
print(f"1. ray witnesses: {n_hits} hits checked, {bad} bad")

# --- 2/3. test4 discrimination + large-B S-parents
random.seed(81)
M31 = m6.min_y_sweep((2 ** 31 - 1) // 196609, 31)
probes = []
# random B = 10+144k across the range, half in S (via sparse scan), half arbitrary
tested, true_count = 0, 0
true_examples = []
for _ in range(300):
    k = random.randrange(1365, (2 ** 31 - 10) // 144)  # B >= 196609
    B = 10 + 144 * k
    t4, parts = m6.test4_replay(B, M31)
    tested += 1
    if t4:
        true_count += 1
        if len(true_examples) < 5:
            true_examples.append((B, parts))
print(f"2. random B >= 196609 (arbitrary k): test4=True on {true_count}/{tested}; examples {true_examples}")
# large S-parents: sample via sparse_family on a few wide APs
big_s = []
for (base, stride) in [(10, 144), (10, 1296), (3034, 3888)]:
    us = m6.sparse_family(rows, base, stride, 2000)
    big_s += [base + stride * u for u in sorted(us) if base + stride * u >= 196609][:40]
big_s = sorted(set(big_s))
t4big = 0
for B in big_s:
    t4, _ = m6.test4_replay(B, M31)
    if t4:
        t4big += 1
print(f"3. large S-parents B>=196609: {len(big_s)} tested, test4=True on {t4big}")
print(f"   B range of large S-parents: {min(big_s) if big_s else None} .. {max(big_s) if big_s else None}")

# --- 4. M1 overlap
ADJ = [(7, 8), (5, 16), (24, 32), (9, 32), (0, 64), (1, 64), (112, 128),
       (4, 128), (17, 128), (16, 256), (100, 256), (246, 256), (241, 256)]
live_j = set()
for (r, m) in ADJ:
    live_j |= {r + m * t for t in m6.sparse_family(rows, 3178 + 4608 * r, 4608 * m, 2000)}
us = m6.sparse_family(rows, 3178, 4608, 2000)
in13 = [j for j in sorted(us) if j in live_j]
print(f"4. global j<2000 on b(j): {len(us)} S-hits; in the 13 certified progressions: {len(in13)} {in13}")
print(f"   smallest S-hit j: {min(us) if us else None} -> B={3178 + 4608 * min(us) if us else None}")

# --- 5. atlas hitting charts, full identities
print("5. atlas hitting charts:")
for r in res["results"]:
    if r["set"] == "atlas36" and r["verdict"] == "HIT":
        i = int(r["id"].split("#")[1])
        c = atlas[i]
        print(f"   atlas#{i} {r['arm']}: (x0={c['x0']},dx={c['dx']},y0={c['y0']},dy={c['dy']},a={c['a']},b={c['b']}) "
              f"hit B={r['residual11_hits'][0]['B']} ray={r['residual11_hits'][0]['ray']}")
print("   atlas charts with NO hit (both arms modular-miss):",
      [i for i in range(36) if not any(r["set"] == "atlas36" and r["id"] == f"atlas#{i}" and r["verdict"] == "HIT"
                                      for r in res["results"])])
# mix-min arms detail
print("   mix-min HIT arms:")
for r in res["results"]:
    if r["set"] == "m10" and r["id"].startswith("mix-min") and r["verdict"] == "HIT":
        print("   ", r["id"], r["arm"], "hit", r["residual11_hits"])
# pr36 HIT first-hit B distribution (smallest/largest)
pr36hits = [r["residual11_hits"][0]["B"] for r in res["results"]
            if r["set"] == "pr36" and r["verdict"] == "HIT"]
print(f"   pr36 HIT first-hit B: min {min(pr36hits)}, max {max(pr36hits)}, "
      f"count>=196609: {sum(1 for B in pr36hits if B >= 196609)}")
