#!/usr/bin/env python3
"""M16 diagnostics: which misses are bound artifacts vs genuine obstructions?

1. R11 misses re-run with EMAX=6 (vs 2): do M11's e-success k's flip?
2. One-halving frontier misses re-run with KMAX=8, EMAX=4, OMAX=24.
3. Independent T-iteration verification of every reported win.
"""
import chooser
from chooser import GeneralChooser, OneHalvingChooser, residual11_B
from run_live import verify_win_one_halving, verify_win_r11


print("== R11 misses, EMAX=6 ==")
chooser.EMAX = 6
wide_wins = []
for k in [1, 5, 8, 15, 22, 500, 562786]:
    ch = GeneralChooser(residual11_B(k))
    wins, stats = ch.search(best_first=True)
    if wins:
        best = min(wins, key=lambda z: z["m"])
        wide_wins.append((k, best))
        print(f"k={k} B={residual11_B(k)}: WIN m={best['m']} word={best['word']} "
              f"depth_m={best['depth_m']} expanded={stats['expanded']}")
    else:
        print(f"k={k} B={residual11_B(k)}: MISS expanded={stats['expanded']} "
              f"best_budget={stats['best_budget']} closest={stats['best_min_x']}")
print("== verify wide-bound R11 wins ==")
for k, w in wide_wins:
    assert verify_win_r11({"k": k, "B": residual11_B(k)}, w), (k, w)
print(f"{len(wide_wins)} wide-bound R11 wins verified by direct T-iteration")

print("== one-halving frontier, KMAX=8 EMAX=4 OMAX=24 ==")
chooser.KMAX = 8
chooser.EMAX = 4
chooser.OMAX = 24
for name, r, u in [("n31", 5, 1), ("n27", 2, 7), ("n39", 3, 5), ("n47", 4, 3),
                   ("r1-u17", 1, 17), ("r1-u201", 1, 201)]:
    ch = OneHalvingChooser(r, u)
    wins, stats = ch.search(best_first=True)
    print(f"{name}: n={ch.n}: "
          f"{'WIN ' + str(wins[0]) if wins else 'MISS'} expanded={stats['expanded']} "
          f"best_budget={stats['best_budget']} best_tail={stats['best_tail_len']} "
          f"closest={stats['best_min_x']}")

print("== verify all wins from results file ==")
import json
with open("detour-chooser-results.json") as f:
    results = json.load(f)
n_ok = 0
for res in results["one_halving"]:
    for w in res["best_first"]["wins"]:
        assert verify_win_one_halving(res, w)
        n_ok += 1
for res in results["residual11"]:
    for w in res["best_first"]["wins"]:
        assert verify_win_r11(res, w)
        n_ok += 1
print(f"{n_ok} wins independently verified by direct T-iteration")
