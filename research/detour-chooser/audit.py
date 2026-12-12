#!/usr/bin/env python3
"""M16 audit entry point (CI): runs every check once and prints one line.

Mirrors PR #41's audit shape: the workflow diffs this line (plus the Lean
#print axioms lines) against lean-audit.txt.
"""
import chooser
from run_live import (ONE_HALVING_INPUTS, RESIDUAL11_KS, run_one_halving,
                      run_residual11, verify_win_one_halving,
                      verify_win_r11)

rows = len(chooser.check_route1_spray())
cross = chooser.check_gate_cross()
reps = chooser.verify_branch4_chart()
oh_wins = 0
r11_wins = 0
verified = 0
for name, r, u in ONE_HALVING_INPUTS:
    res = run_one_halving(name, r, u)
    for w in res["best_first"]["wins"]:
        assert verify_win_one_halving(res, w)
        verified += 1
    oh_wins += 1 if res["best_first"]["wins"] else 0
for k in RESIDUAL11_KS:
    res = run_residual11(k)
    for w in res["best_first"]["wins"]:
        assert verify_win_r11(res, w)
        verified += 1
    r11_wins += 1 if res["best_first"]["wins"] else 0
print(f"detour-chooser: {rows} route-1 rows; {cross} gate cross-checks; "
      f"{reps} branch-4 replays; {verified} live wins verified; "
      f"{oh_wins}/14 one-halving; {r11_wins}/54 residual11")
