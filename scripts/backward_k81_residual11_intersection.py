#!/usr/bin/env python3
"""K81 — intersect every surviving chart with the pinned Residual11 predicate.

Predicate (pinned, PR #11 / M6 replay, PrincipiaMathOrg/collatz-low-clocks @ 11eed2df):
  Residual11(B) := Residual4(B) and not Class11(B)
  Residual4(B)  := test4((B-10)/144) = false   [B = 10+144k, Profile214 parent]
  Class11(B)    := k = 12374 mod 19683
  test4 replay  := M6's test4_replay (forwardCheck / bank / shortAncestor / pairSearch)

A chart C = (x0,dx,y0,dy) HITS Residual11 iff some value in its x-domain
(or y-domain) is a live Residual11 parent: B = 10+144k, B in S, Residual11(B).
Exact modular pre-filter: domain AP meets (10 mod 144) iff x0 = 10 mod gcd(dx,144).
Survivors get an exact S-scan (sparse_family, LIMIT AP values, B < 2^31) and a
full Residual11 replay (test4 + Class11) on S-hits, ascending, stopping at the
first live hit per arm. test4 is evaluated lazily (bank only where forwardCheck
is False); equivalence with m6.test4_replay is asserted on every cached B.

Window honesty: MISS-WINDOW-EXHAUSTED = the scan reached BMAX (no S-parent
below 2^31 in that class); MISS-WINDOW-TRUNCATED = the LIMIT=2000 cap hit
before BMAX (a hit may exist beyond the window). B-range covered is recorded
per arm.

Chart sets:
  A. 36 depth-10 atlas charts (atlas-depth10/charts.json)
  B. PR #41 spray: 41 leaf AP pairs (rerun of replay.py, leaves recorded)
  C. M10 TSV: 63,773 rows (fwd 54,257 / inv 5,219 / frontier 4,186 / detour 35 /
     control 11 / mix-min 50). NOTE: the 209,908 mixed charts are NOT in the TSV;
     only their 50 minimal-domain representatives are intersected.
  D. M1 arms (56+81j, 4526+6561j) + adjacent-identity parents b(j)=3178+4608j
     (calibration: expect 269 S-hits / 47 paid / 222 survivors, t<2000)
  E. PR #36: 123 Profile214 rows (d,r,t): B(k)=10+144k, k=r+2^d*x.
     (c(k)=89+1296k arm never a Profile214 parent: 89 != 10 mod 144; not tested.)

Usage: python3 scripts/backward_k81_residual11_intersection.py
Inputs are read from the paths below (all local, no network at run time).
"""
import csv
import importlib.util
import json
import math
import re
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
M6 = "/home/hatch/workspace/collatz/backward-m6/scripts/backward_m6_residual_closure.py"
SRC = "/home/hatch/workspace/collatz/backward-m10/TriplingMersenneSupport.lean"
ATLAS = "/home/hatch/workspace/erdos-cook/backward-sweep/atlas-depth10/charts.json"
M10TSV = "/home/hatch/workspace/collatz/backward-m10/repo/research/backward-m10/backward-m10-charts.tsv"
BRIDGES = HERE / "research" / "CollatzBridges-16d9642.lean"
OUT = HERE / "research" / "backward-k81-results.json"

LIMIT = 2000          # AP values scanned per chart arm (window; cf. pin-doc t<2000)
BMAX = 2 ** 31        # stay in the validated test4/bank regime (B < 2^31)
K_LABEL = 196609

spec = importlib.util.spec_from_file_location("m6", M6)
m6 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m6)


def intersect_ap(base, stride):
    """AP (base, stride) ∩ (10 mod 144) -> (B0, S0) or None (exact miss)."""
    g = math.gcd(stride, 144)
    if (base - 10) % g:
        return None
    mod = 144 // g
    u0 = (((10 - base) // g) * pow(stride // g, -1, mod)) % mod if mod > 1 else 0
    B0 = base + stride * u0
    return (B0, stride * 144 // g)


def spray41():
    """Rerun PR #41's replay.py search, recording the 41 leaf AP pairs."""
    def T(x):
        return x // 2 if x % 2 == 0 else (3 * x + 1) // 2
    leaves = []
    for r in range(2, 7):
        u = 3 if r % 2 == 0 else 1
        n, b = 2 ** r * u - 1, 2 ** (r + 2)
        p, ps = (3 ** (r + 1) * u - 1) // 4, 3 ** (r + 1)
        for k in range(1, 6):
            a0, a = (2 * 4 ** k * p - 1) // 3, 2 * 4 ** k * ps // 3
            stack = [(a0, a, n, b, "", 0, 0)]
            while stack:
                x, a, n0, ns, w, j, e = stack.pop()
                if 0 < x < n0 and a < ns and n0 % 3 != 2 and ns % 3 == 0:
                    leaves.append({"r": r, "k": k, "e": e, "word": w,
                                   "x0": n0, "dx": ns, "y0": x, "dy": a})
                    continue
                if x >= 0 and e < 2:
                    stack.append((2 * x, 2 * a, n0, ns, w + "E", j, e + 1))
                if j == 18:
                    continue
                if a % 3 == 0:
                    if x % 3 == 2:
                        stack.append(((2 * x - 1) // 3, 2 * a // 3, n0, ns, w + "O", j + 1, e))
                else:
                    for t in range(3):
                        if (x + a * t) % 3 == 2:
                            stack.append(((2 * (x + a * t) - 1) // 3, 2 * a, n0 + ns * t, 3 * ns, w + "O", j + 1, e))
    assert len(leaves) == 41, len(leaves)
    assert any(L["x0"] == 48614395 and L["y0"] == 42631167 for L in leaves)
    return leaves


def main():
    rows = m6.decode(Path(SRC).read_text())
    print(f"decoded {len(rows)} rays, SHA-256 verified", flush=True)

    # --- calibration: M6 replay of the 13 progressions (expect 269/47/222)
    ADJ = [(7, 8), (5, 16), (24, 32), (9, 32), (0, 64), (1, 64), (112, 128),
           (4, 128), (17, 128), (16, 256), (100, 256), (246, 256), (241, 256)]
    live = {}
    for (r, m) in ADJ:
        live[(r, m)] = sorted(r + m * t for t in
                              m6.sparse_family(rows, 3178 + 4608 * r, 4608 * m, 2000))
    assert sum(len(v) for v in live.values()) == 269
    b0hits = m6.sparse_family(rows, 298, 432, 600000)
    n_paid = sum(1 for js in live.values() for j in js if j in b0hits)
    assert n_paid == 47, n_paid
    print("calibration OK: 269 live / 47 paid / 222 survivors", flush=True)

    # --- collect chart arms: (set, id, arm, base, stride, exceptions_t or None)
    arms = []

    atlas = json.loads(Path(ATLAS).read_text())
    assert len(atlas) == 36
    for i, c in enumerate(atlas):
        exc = {e["t"] for e in c.get("exceptions", [])}
        arms.append(("atlas36", f"atlas#{i}", "x", c["x0"], c["dx"], exc))
        arms.append(("atlas36", f"atlas#{i}", "y", c["y0"], c["dy"], exc))

    for i, L in enumerate(spray41()):
        arms.append(("pr41", f"spray#{i} r{L['r']}k{L['k']}e{L['e']} {L['word']}",
                     "x", L["x0"], L["dx"], None))
        arms.append(("pr41", f"spray#{i} r{L['r']}k{L['k']}e{L['e']} {L['word']}",
                     "y", L["y0"], L["dy"], None))

    m10kinds = Counter()
    with open(M10TSV) as f:
        for row in csv.DictReader(f, delimiter="\t"):
            m10kinds[row["kind"]] += 1
            arms.append(("m10", f"{row['kind']}:{row['word']}", "x",
                         int(row["x0"]), int(row["dx"]), None))
            arms.append(("m10", f"{row['kind']}:{row['word']}", "y",
                         int(row["y0"]), int(row["dy"]), None))

    arms.append(("m1", "arm1 56+81j", "x", 56, 81, None))
    arms.append(("m1", "arm2 4526+6561j", "x", 4526, 6561, None))
    arms.append(("m1", "adjacent-parents b(j)=3178+4608j", "x", 3178, 4608, None))

    bridges = []
    for line in BRIDGES.read_text().splitlines():
        mm = re.search(r"row (\d+) (\d+) (\d+) \(by decide\)", line)
        if mm:
            bridges.append(tuple(int(v) for v in mm.groups()))
    assert len(bridges) == 123, len(bridges)
    for i, (d, r, t) in enumerate(bridges):
        arms.append(("pr36", f"bridge#{i+1} d{d} r{r} t{t}", "x",
                     10 + 144 * r, 144 * (2 ** d), None))

    print(f"total arms to test: {len(arms)}", flush=True)

    # --- modular pre-filter (exact miss) + S-scan survivors
    results = []
    n_s_hits_total = 0
    for (sname, cid, arm, base, stride, exc) in arms:
        hit = intersect_ap(base, stride)
        if hit is None:
            results.append({"set": sname, "id": cid, "arm": arm, "base": base,
                            "stride": stride, "verdict": "MISS-MODULAR",
                            "detail": f"{base} mod gcd({stride},144) != 10"})
            continue
        B0, S0 = hit
        lim = min(LIMIT, max(0, (BMAX - B0) // S0 + 1))
        if lim <= 0:
            results.append({"set": sname, "id": cid, "arm": arm, "base": base,
                            "stride": stride, "verdict": "MISS-WINDOW-EXHAUSTED",
                            "detail": f"AP starts at {B0} >= 2^31"})
            continue
        exhausted = (B0 + S0 * (lim - 1) + S0 >= BMAX)
        us = m6.sparse_family(rows, B0, S0, lim)
        sh = []
        for u in sorted(us):
            B = B0 + S0 * u
            if exc is not None:
                t = (B - base) // stride
                if t in exc:
                    continue
            sh.append(B)
        n_s_hits_total += len(sh)
        results.append({"set": sname, "id": cid, "arm": arm, "base": base,
                        "stride": stride, "verdict": "AP-NONEMPTY",
                        "ap": [B0, S0], "window": lim,
                        "b_range": [B0, B0 + S0 * (lim - 1)],
                        "window_exhausted": exhausted,
                        "s_hits": sh})
    print(f"modular filter done: "
          f"{sum(1 for r in results if r['verdict']=='MISS-MODULAR')} exact modular misses; "
          f"{sum(1 for r in results if r['verdict']=='AP-NONEMPTY')} APs S-scanned; "
          f"{n_s_hits_total} total S-hits", flush=True)

    # --- Residual11 replay: per arm, ascending S-hits, stop at first live hit.
    M31 = m6.min_y_sweep((BMAX - 1) // K_LABEL, 31)
    print("M31 sweep built", flush=True)
    cache = {}

    def residual11(B):
        v = cache.get(B)
        if v is not None:
            return v
        k = (B - 10) // 144
        c11 = (k % 19683 == 12374)
        fcB = m6.forward_check(B, B)
        fcHi = m6.forward_check(B, 9 * B - 1)
        bkB = False if fcB else m6.bank(B, B)
        bkHi = False if fcHi else m6.bank(B, 6 * B - 1)
        improved = (fcB or bkB) and (fcHi or bkHi)
        bnd = B // K_LABEL
        short_hi = M31.get(9 * B - 1, 10 ** 30) <= bnd
        extended = improved or (fcB and short_hi)
        sB = M31.get(B, 10 ** 30) <= bnd
        sHi = M31.get(9 * B - 1, 10 ** 30) <= bnd
        pair = sB and sHi
        t4 = (extended or pair) or (sB and sHi)
        v = {"test4": t4, "class11": c11, "residual11": (not t4) and (not c11),
             "ray": m6.in_sparse(rows, B) if (not t4) and (not c11) else None,
             "parts": {"fcB": fcB, "fcHi": fcHi, "bkB": bkB, "bkHi": bkHi,
                       "improved": improved, "short_hi": short_hi,
                       "extended": extended, "pair": pair}}
        cache[B] = v
        return v

    for r in results:
        if r["verdict"] != "AP-NONEMPTY":
            continue
        first_hit = None
        n_test4_true = 0
        test4_true_examples = []
        for B in r["s_hits"]:
            v = residual11(B)
            if v["residual11"]:
                first_hit = {"B": B, "k": (B - 10) // 144,
                             "ray": list(v["ray"]) if v["ray"] else None}
                break
            if v["test4"]:
                n_test4_true += 1
                if len(test4_true_examples) < 3:
                    test4_true_examples.append(B)
        r["n_s_hits"] = len(r["s_hits"])
        r["smallest_s_hit"] = r["s_hits"][0] if r["s_hits"] else None
        r["residual11_hits"] = [first_hit] if first_hit else []
        r["n_test4_true"] = n_test4_true
        r["test4_true_examples"] = test4_true_examples
        if first_hit:
            r["verdict"] = "HIT"
        elif r["s_hits"]:
            r["verdict"] = "S-ONLY"
        else:
            r["verdict"] = ("MISS-WINDOW-EXHAUSTED" if r["window_exhausted"]
                            else "MISS-WINDOW-TRUNCATED")
        del r["s_hits"]
    print(f"replay done: {len(cache)} distinct B values evaluated", flush=True)

    # --- validation: lazy test4 == m6.test4_replay on every cached B
    for B, v in cache.items():
        t4, _ = m6.test4_replay(B, M31)
        assert t4 == v["test4"], (B, t4, v["test4"])
    print(f"lazy-bank validation OK on {len(cache)} B values", flush=True)

    # --- per-set tallies
    tally = {}
    for r in results:
        t = tally.setdefault(r["set"], Counter())
        t[r["verdict"]] += 1
        if r["verdict"] == "HIT":
            t["n_res11_hits"] += len(r["residual11_hits"])
    for sname, t in sorted(tally.items()):
        print(sname, dict(t), flush=True)

    OUT.write_text(json.dumps({
        "predicate": "Residual11(B) := test4((B-10)/144)=false and k=(B-10)/144 not = 12374 mod 19683; B in S via 18822 decoded rays (SHA-256 verified)",
        "window": f"LIMIT={LIMIT} AP values per arm, B < 2^31",
        "calibration": {"live269": True, "paid47": True},
        "m10_kinds": dict(m10kinds),
        "tally": {k: dict(v) for k, v in tally.items()},
        "cache_size_distinct_B": len(cache),
        "cache_test4_true": sum(1 for v in cache.values() if v["test4"]),
        "cache_class11": sum(1 for v in cache.values() if v["class11"]),
        "cache_residual11": sum(1 for v in cache.values() if v["residual11"]),
        "results": results,
    }, indent=1))
    print(f"wrote {OUT}", flush=True)


if __name__ == "__main__":
    main()
