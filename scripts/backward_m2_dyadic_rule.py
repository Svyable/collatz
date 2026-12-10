#!/usr/bin/env python3
"""Backward M2 (b): verify the dyadic coalescence rule family.

Rule (found in the pattern-pair census, backward_m2_coalescence.py).
For all integers a >= 1, k >= 0, let d = 2^k, s = k+a+2, and
  pi1 = E^k O E^2 O^(a-1),   pi2 = E^(k+2) O^a.
Then c(pi2) - c(pi1) = 3^a * d, so the two patterns send x and x-d to the
same affine form (3^a x + c1)/2^s.  There is a unique residue class
x = c(a,k) mod 2^s on which both patterns are legal, and on that class
  T^s(x) = T^s(x-d) = m(a,k) + 3^a * t,   x = c(a,k) + 2^s * t,
a synchronous (equal-clock) meeting covering the whole class.
Instances: (a,k)=(1,0) is the j=7 mod 8 adjacent bridge (mirror);
(a,k)=(2,0) with the swapped pattern order is the j=5 mod 16 bridge.

This script verifies the rule symbolically (pattern constants) and by
replay over t for a <= AMAX, k <= KMAX.

Status: computational evidence only.  No Lean certification is claimed.
Reproduce: python3 scripts/backward_m2_dyadic_rule.py [--amax 8] [--kmax 8]
"""
import argparse
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from backward_m2_coalescence import legal_sets, legal_x0


def T(x):
    return (3 * x + 1) // 2 if x & 1 else x // 2


def Tit(x, k):
    for _ in range(k):
        x = T(x)
    return x


def pattern_const(mask, s):
    """c(pi) for the length-s pattern mask (bit k = 1 iff step k is O)."""
    a = c = 0
    # f(x) = (3^a x + c)/2^s ; appending O: (a,c)->(a+1,3c+2^s_old)
    for k in range(s):
        if (mask >> k) & 1:
            a, c = a + 1, 3 * c + (1 << k)
    return a, c


def mask_of(s):
    return "".join("O" if (s >> k) & 1 else "E" for k in range(s.bit_length()))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--amax", type=int, default=8)
    ap.add_argument("--kmax", type=int, default=8)
    args = ap.parse_args()
    print(" a  k  d    s  class (x mod 2^s)      meeting point m + 3^a t   replay")
    n_ok = 0
    lsets_cache = {}
    for a in range(1, args.amax + 1):
        for k in range(0, args.kmax + 1):
            d = 1 << k
            s = k + a + 2
            # pi1 = E^k O E^2 O^(a-1): O at k, k+3, ..., k+a+1
            m1 = (1 << k)
            for j in range(3, a + 2):
                m1 |= 1 << (k + j)
            # pi2 = E^(k+2) O^a: O at k+2, ..., k+a+1
            m2 = 0
            for j in range(2, a + 2):
                m2 |= 1 << (k + j)
            a1, c1 = pattern_const(m1, s)
            a2, c2 = pattern_const(m2, s)
            assert (a1, a2) == (a, a), (a, k, a1, a2)
            assert c2 - c1 == 3 ** a * d, (a, k, c1, c2)
            if s not in lsets_cache:
                lsets_cache[s] = legal_sets(s)
            lx = legal_x0(s, m1, m2, d, lsets_cache[s])
            assert len(lx) == 1, (a, k, lx)
            c = next(iter(lx))
            # meeting intercept: (3^a * c + c1) / 2^s must be an integer
            num = 3 ** a * c + c1
            assert num % (1 << s) == 0, (a, k, c, c1, num)
            m = num // (1 << s)
            # replay over t
            ok = True
            for t in range(200):
                x = c + (1 << s) * t
                if not (Tit(x, s) == m + 3 ** a * t == Tit(x - d, s)):
                    ok = False
                    break
            assert ok
            n_ok += 1
            print(f"{a:2d} {k:2d} {d:4d} {s:3d}  x = {c:6d} mod {1<<s:6d}   "
                  f"{m} + {3**a}*t   {'OK' if ok else 'FAIL'}")
    print(f"verified {n_ok} (a,k) instances of the dyadic rule")


if __name__ == "__main__":
    main()
