#!/usr/bin/env python3
"""M16 live-input run: detour-chooser hit rate + obstruction report.

Live inputs (parent brief):
- template (r,u) = (2,12153599): n = 48614395, PR #41 Route 3 chart.
  Expect WIN via k=4, detour OE, 15-odd tail, m = 42631167, depths 4/26.
- control (1,9): n = 17, M11's sporadic return (k=1, m=15, depth 3).
- one-halving frontier: n = 31, 27, 39, 47.
- r = 1 family: n = 2u-1 for u in {5,13,17,29,41,101,201,401}.
- Residual11 survivors: B = 10+144k for k = 0..49 plus
  k in {500, 20502, 562786, 780534} (witness / e-success k's from M11).

Writes detour-chooser-results.json + a human-readable summary to stdout.
"""
import json
import time

from chooser import (EMAX, KMAX, NODE_BUDGET, OMAX, GeneralChooser,
                     OneHalvingChooser, T, residual11_B)

ONE_HALVING_INPUTS = [
    ("template", 2, 12153599),
    ("control-n17", 1, 9),
    ("n31", 5, 1),
    ("n27", 2, 7),
    ("n39", 3, 5),
    ("n47", 4, 3),
    ("r1-u5", 1, 5),
    ("r1-u13", 1, 13),
    ("r1-u17", 1, 17),
    ("r1-u29", 1, 29),
    ("r1-u41", 1, 41),
    ("r1-u101", 1, 101),
    ("r1-u201", 1, 201),
    ("r1-u401", 1, 401),
]
RESIDUAL11_KS = list(range(0, 50)) + [500, 20502, 562786, 780534]


def verify_win_one_halving(res, w):
    """Independent check: T^depth_n(n) == T^depth_m(m) == p, 0 < m < n."""
    x = res["n"]
    for _ in range(w["depth_n"]):
        x = T(x)
    assert x == res["p"], (res["name"], w)
    y = w["m"]
    for _ in range(w["depth_m"]):
        y = T(y)
    assert y == res["p"], (res["name"], w)
    assert 0 < w["m"] < res["n"]
    return True


def verify_win_r11(res, w):
    """Independent check: T^depth_m(m) == B, 0 < m < B."""
    y = w["m"]
    for _ in range(w["depth_m"]):
        y = T(y)
    assert y == res["B"], (res["k"], w)
    assert 0 < w["m"] < res["B"]
    return True


def run_one_halving(name, r, u):
    ch = OneHalvingChooser(r, u)
    out = {"name": name, "r": r, "u": u, "n": ch.n, "h": ch.h, "p": ch.p}
    for mode in ("best_first", "bfs"):
        t0 = time.time()
        wins, stats = ch.search(best_first=(mode == "best_first"))
        out[mode] = {"wins": wins, "stats": stats,
                     "seconds": round(time.time() - t0, 2)}
    return out


def run_residual11(k):
    B = residual11_B(k)
    ch = GeneralChooser(B)
    out = {"k": k, "B": B, "rho": ch.rho}
    for mode in ("best_first", "bfs"):
        t0 = time.time()
        wins, stats = ch.search(best_first=(mode == "best_first"))
        out[mode] = {"wins": wins, "stats": stats,
                     "seconds": round(time.time() - t0, 2)}
    return out


def main():
    results = {"bounds": {"kmax": KMAX, "emax": EMAX, "omax": OMAX,
                          "node_budget": NODE_BUDGET},
               "one_halving": [], "residual11": []}
    for name, r, u in ONE_HALVING_INPUTS:
        res = run_one_halving(name, r, u)
        results["one_halving"].append(res)
        w = res["best_first"]["wins"]
        s = res["best_first"]["stats"]
        if w:
            best = min(w, key=lambda z: z["m"])
            print(f"{name}: n={res['n']} WIN m={best['m']} word={best['word']} "
                  f"depths n={best['depth_n']} m={best['depth_m']} "
                  f"gate={best['gate']} V={best['V']}")
        else:
            print(f"{name}: n={res['n']} MISS expanded={s['expanded']} "
                  f"best_budget={s['best_budget']} best_tail={s['best_tail_len']} "
                  f"closest={s['best_min_x']} via {s['best_min_word']} "
                  f"max_finite_v3C={s['max_finite_v3']} "
                  f"best_detour={s['best_detour_word']} bud={s['best_detour_budget']}")
    for k in RESIDUAL11_KS:
        res = run_residual11(k)
        results["residual11"].append(res)
        w = res["best_first"]["wins"]
        s = res["best_first"]["stats"]
        if w:
            best = min(w, key=lambda z: z["m"])
            print(f"R11 k={k}: B={res['B']} WIN m={best['m']} "
                  f"word={best['word']} depth_m={best['depth_m']} "
                  f"gate={best['gate']} V={best['V']} rho={res['rho']}")
        else:
            print(f"R11 k={k}: B={res['B']} MISS expanded={s['expanded']} "
                  f"best_budget={s['best_budget']} best_tail={s['best_tail_len']} "
                  f"closest={s['best_min_x']} via {s['best_min_word']} "
                  f"max_finite_v3C={s['max_finite_v3']} rho={res['rho']} "
                  f"best_detour={s['best_detour_word']} bud={s['best_detour_budget']}")
    with open("detour-chooser-results.json", "w") as f:
        json.dump(results, f, indent=1, default=str)
    # hit-rate summary
    oh = results["one_halving"]
    r11 = results["residual11"]
    print("\nHIT RATE (best-first):")
    print(f"  one-halving: {sum(1 for x in oh if x['best_first']['wins'])}/{len(oh)}")
    print(f"  residual11: {sum(1 for x in r11 if x['best_first']['wins'])}/{len(r11)}")
    print(f"  bfs agrees on all one-halving: "
          f"{all(bool(x['best_first']['wins']) == bool(x['bfs']['wins']) for x in oh)}")
    print(f"  bfs agrees on all residual11: "
          f"{all(bool(x['best_first']['wins']) == bool(x['bfs']['wins']) for x in r11)}")


if __name__ == "__main__":
    main()
