#!/usr/bin/env python3
"""M5 follow-up: pay the unwitnessed climbing returns, deepen the
growing-preimage search, continue the greedy backward chain.

Reads research/return_map_m5_results.json for the unwitnessed / missing
lists; recomputes the replay table (10 s) for the image set.
Stdlib only, deterministic.
"""
import json
import sys
import time

sys.path.insert(0, "scripts")
from return_map_m5 import (T, S_point, in_S, return_map, backward_preimages,
                           K_MAIN, K_WIT, D_WIT, main_replay)

t00 = time.time()
with open("research/return_map_m5_results.json") as f:
    res = json.load(f)

# ---- (a) R^2-payment for unwitnessed climbing returns ---------------------
# Recompute the climb-witness test, keeping the FULL unwitnessed list.
rows, _ = main_replay()
table = {n: Rn for _, n, _, Rn, _, _, _ in rows}
memo = dict(table)

def R(n):
    if n not in memo:
        _, Rn, _, _ = return_map(n)
        memo[n] = Rn
    return memo[n]

seen = {}
for k in range(K_WIT):
    m = S_point(k)
    x = m
    for _ in range(D_WIT + 1):
        if x >= m and x not in seen:
            seen[x] = m
        x = T(x)
climbing = [n for _, n, _, Rn, _, _, _ in rows if Rn > n and n < S_point(K_WIT)]
unwitnessed = []
for n in climbing:
    x = n
    wit = None
    for _ in range(D_WIT + 1):
        if x >= n and x in seen and seen[x] < n:
            wit = seen[x]
            break
        x = T(x)
    if wit is None:
        unwitnessed.append(n)
print(f"(a) climbing tested={len(climbing)} unwitnessed={len(unwitnessed)}", flush=True)
pay2 = 0
pay2_fail = []
iters_hist = {}
max_iter = 0
for n in unwitnessed:
    r1 = R(n)
    r2 = R(r1) if r1 is not None else None
    if r2 is not None and r2 < n:
        pay2 += 1
    else:
        pay2_fail.append((n, r1, r2))
    # full R-orbit descent iters
    x, it = n, 0
    while it < 60:
        it += 1
        y = R(x)
        if y is None or y < n:
            break
        x = y
    else:
        it = None
    iters_hist[it] = iters_hist.get(it, 0) + 1
    if it is not None:
        max_iter = max(max_iter, it)
print(f"(a) R^2(n) < n for {pay2}/{len(unwitnessed)} unwitnessed; "
      f"failures={pay2_fail}", flush=True)
print(f"(a) R-orbit descent iters over unwitnessed: {dict(sorted(iters_hist.items(), key=lambda kv: (kv[0] is None, kv[0])))} max={max_iter}", flush=True)
# k mod 32 of unwitnessed (full list)
from collections import Counter
print(f"(a) unwitnessed k mod 32: {dict(sorted(Counter((n - 10) // 144 % 32 for n in unwitnessed).items()))}", flush=True)
print(f"(a) unwitnessed k mod 9: {dict(sorted(Counter((n - 10) // 144 % 9 for n in unwitnessed).items()))}", flush=True)

# ---- (b) deeper growing-preimage search for the 51 missing ---------------
missing = res["growing_preimages"]["no_growing_preimage"]
print(f"(b) missing at depth<=12: {len(missing)}", flush=True)
image = {Rn for _, _, _, Rn, _, _, _ in rows}
missing_k = [(y - 10) // 144 for y in missing]
print(f"(b) all missing have 9|k: {all(k % 9 == 0 for k in missing_k)}; "
      f"any 27|k: {any(k % 27 == 0 for k in missing_k)}", flush=True)
img_k_lt_1000 = [k for k in range(1000) if S_point(k) in image]
print(f"(b) image points k<1000: {len(img_k_lt_1000)}; with 9|k: "
      f"{sum(1 for k in img_k_lt_1000 if k % 9 == 0)}; with 27|k: "
      f"{sum(1 for k in img_k_lt_1000 if k % 27 == 0)}", flush=True)
still_missing = []
smaller_only = []
for y in missing:
    grow = [x for x, _ in backward_preimages(y, 18) if x > y]
    small = [x for x, _ in backward_preimages(y, 12) if x < y]
    if grow:
        print(f"(b) {y} (k={(y-10)//144}) GAINS growing preimage at depth<=18: min={min(grow)}", flush=True)
    else:
        still_missing.append(y)
        if small:
            smaller_only.append((y, min(small), len(small)))
print(f"(b) still no growing preimage at depth<=18: {len(still_missing)}: {still_missing}", flush=True)
print(f"(b) of those, with SMALLER preimages (depth<=12): {len(smaller_only)}: {smaller_only[:10]}", flush=True)

# ---- (c) continue the greedy chain from its stopping point ---------------
end = res["backward_chain"]["end"]
links_built = res["backward_chain"]["links_built"]
print(f"(c) chain stopped at {links_built} links, end ~10^{len(str(end))-1}", flush=True)
y = end
extra = []
for _ in range(30):
    found = None
    for d in range(1, 21):
        cands = [x for x, _ in backward_preimages(y, d) if x > y]
        if cands:
            found = (d, min(cands))
            break
    if found is None:
        break
    d, x = found
    extra.append({"from": y, "to": x, "depth": d, "growth": x / y})
    y = x
print(f"(c) extra links at depth<=20: {len(extra)}; "
      f"growths: {[round(e['growth'], 3) for e in extra]}", flush=True)
print(f"total_seconds={round(time.time() - t00, 2)}", flush=True)
