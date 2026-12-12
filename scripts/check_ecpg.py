#!/usr/bin/env python3
"""Checker for the entropy-coupled location-charged paid gate (EC-LCPG).

Mirrors Collatz/EntropyCoupledPaidGate.lean arithmetic:
  charge(x) = loc(x) + ent(x);  Phi(x) = rank(x) + charge(x)
  ECPaid(B, c) iff c > 0 and admitted(c) and Phi(c) < Phi(B)

Positive, falsifier, and boundary controls, plus an exhaustive small
grid verifying the Lean theorems' arithmetic implications.
Explicit guards only (survives python3 -O); no bare assert.
"""
import itertools
import sys


def guard(cond, msg):
    if not cond:
        print(f"FAIL: {msg}")
        sys.exit(1)


def phi(rank, loc, ent):
    return rank + loc + ent


def ec_paid(rankB, chB, rankC, chC, c=1, admitted=True):
    return c > 0 and admitted and phi(rankC, chC, 0) < phi(rankB, chB, 0)


def main():
    # Positive control: rank-equal, strict charge drop pays (new edge).
    guard(ec_paid(5, 2, 5, 0), "rank-eq charge-drop must pay")
    # Positive: old rank payment, charge non-increasing, still pays.
    guard(ec_paid(5, 1, 4, 1), "old paid + flat charge must pay")
    guard(ec_paid(5, 3, 4, 0), "old paid + charge drop must pay")

    # Falsifier 1: Phi-equality unpaid (rank-eq, charge-eq).
    guard(not ec_paid(5, 2, 5, 2), "Phi-equality must not pay")
    # Falsifier 1b: Phi-equality via split (rank drop = charge rise).
    guard(not ec_paid(5, 0, 4, 1), "Phi-equality split must not pay")
    # Falsifier 2: ray-only (constant charge), rank-equal: no payment.
    guard(not ec_paid(7, 4, 7, 4), "ray-only rank-eq must not pay")
    # Falsifier 3: backward edge never pays.
    guard(ec_paid(5, 2, 5, 0) and not ec_paid(5, 0, 5, 2),
          "backward edge must not pay")
    # Falsifier 4: non-admitted / non-positive witness never pays.
    guard(not ec_paid(5, 9, 0, 0, admitted=False), "non-admitted must not pay")
    guard(not ec_paid(5, 9, 0, 0, c=0), "c=0 must not pay")

    # Boundary: cap K, rankC = rankB + K exactly -> barrier (unpaid)
    # even with maximal parent charge and zero witness charge.
    for K in range(0, 8):
        guard(not ec_paid(5, K, 5 + K, 0), f"barrier boundary K={K}")
        # Sharpness: rankC = rankB + K - 1 pays at maximal charge drop.
        if K > 0:
            guard(ec_paid(5, K, 5 + K - 1, 0), f"barrier sharp K={K}")

    # Exhaustive grid: verify theorem implications.
    n = 0
    for rankB, rankC, chB, chC in itertools.product(range(9), repeat=4):
        paid = ec_paid(rankB, chB, rankC, chC)
        back = ec_paid(rankC, chC, rankB, chB)
        if paid:
            guard(not back, "backward_no_buy")
            guard(phi(rankC, chC, 0) < phi(rankB, chB, 0), "crosses_cut")
            if rankC == rankB:
                guard(chC < chB, "charge_drop_of_rank_eq_paid")
            if chB <= chC:
                guard(rankC < rankB, "oldPaid_of_ecPaid_charge_nondrop")
        if phi(rankC, chC, 0) == phi(rankB, chB, 0):
            guard(not paid, "equality_unpaid")
        if chC == chB:  # ray-only reduction
            guard(paid == (rankC < rankB), "ray_only_reduces")
        if rankC < rankB and chC <= chB:
            guard(paid, "ecPaid_of_oldPaid")
        if rankC == rankB and chC < chB:
            guard(paid, "rank_eq_charge_drop_pays")
        for K in range(9):  # barrier under cap
            if chB <= K and rankB + K <= rankC:
                guard(not paid, "barrier_of_cap")
        n += 1
    guard(n == 9 ** 4, "grid size")
    print(f"PASS: positive/falsifier/boundary controls + {n} grid cells")


if __name__ == "__main__":
    main()
