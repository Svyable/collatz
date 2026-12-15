#!/usr/bin/env python3
"""Anchor-minimax finite test (computational, exact integer replay).

Verified here, exact labels:
1. The example 339562 -> 3056057 (= 9*339562 - 1) via paid anchors
   170938 and 11386 (both 10 mod 144; right arms 1538441, 102473),
   joins at 407, 17, 71, every leg clock <= 48 under the shortcut
   map. Minimax accounting: cost = max anchor rank 170938, not the
   sum (see OrbitJoinTelescope.lean `pathRank`).
2. Direct-meeting census under this exact definition: first 50000
   Profile214 pairs (b, 9b-1), b = 10 + 144k, k < 50000, shortcut
   orbits of length <= 48 on each arm intersect: 2846.

NOT reproduced here: the reported counts direct 2989 / <=1 paid
3415 / recursive 3452. Under the definition above direct is 2846,
so the reported census uses a different clock or anchor-license
convention (unspecified in the dispatch); the any-smaller-anchor
component collapse is also not the paid license (an anchor needs
sparse rank + Below at landing) and its naive pair enumeration
OOMs. The 37 recursive wins are therefore reported, not verified,
and are NOT Residual11 discharges either way. Next: pin the census
convention, recursion on the pinned residual, affine rule for a
whole family.
"""

def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

def clock(start, target, cap=200):
    x = start
    for i in range(cap + 1):
        if x == target:
            return i
        x = T(x)
    return None

def orb(n, cap=48):
    s = set()
    for _ in range(cap + 1):
        s.add(n); n = T(n)
    return s

def main():
    legs = [(339562, 407), (170938, 407), (1538441, 17),
            (11386, 17), (102473, 71), (3056057, 71)]
    clocks = [clock(a, t) for a, t in legs]
    print("example clocks", clocks)
    assert all(c is not None and c <= 48 for c in clocks)
    assert 9 * 339562 - 1 == 3056057
    assert 9 * 170938 - 1 == 1538441 and 9 * 11386 - 1 == 102473
    assert 339562 % 144 == 170938 % 144 == 11386 % 144 == 10
    print("example minimax rank", max(170938, 11386),
          "not sum", 170938 + 11386)
    direct = sum(1 for k in range(50000)
                 if orb(10 + 144 * k) & orb(9 * (10 + 144 * k) - 1))
    print("direct (cap48 shortcut, k<50000)", direct)
    assert direct == 2846
    print("ANCHOR-MINIMAX FINITE TEST OK (example + direct census; "
          "reported 2989/3415/3452 not reproduced, convention unpinned)")

if __name__ == "__main__":
    main()
