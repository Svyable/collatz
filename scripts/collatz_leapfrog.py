#!/usr/bin/env python3
"""Exact affine meeting census and signed obstruction for k=22+32*j.

Research tool: no claim of Lean certification or Residual11 membership.
"""
from collections import Counter
import argparse


def step(n):
    return n // 2 if n % 2 == 0 else (3*n + 1) // 2


def affine_step(a, d):
    assert d % 2 == 0, (a, d)
    return (step(a), d // 2 if a % 2 == 0 else 3*d // 2)


def census(depth):
    """Return disjoint (residue, modulus, first depth) meeting cylinders.

    Split only when a coefficient becomes odd, preserving exact affine
    forms on each cylinder. All equal-depth identities <= depth are found.
    Unequal-depth identities on infinite rays are impossible by slope matching.
    """
    hits = []
    def visit(r, m, left, right, t):
        if left == right:
            hits.append((r, m, t))
            return
        if t == depth:
            return
        if left[1] % 2 or right[1] % 2:
            for bit in (0, 1):
                l = (left[0] + bit*left[1], 2*left[1])
                q = (right[0] + bit*right[1], 2*right[1])
                visit(r + bit*m, 2*m, affine_step(*l), affine_step(*q), t+1)
        else:
            visit(r, m, affine_step(*left), affine_step(*right), t+1)
    visit(0, 1, (3178, 4608), (28601, 41472), 0)
    return hits


def signed_trace(n):
    seq = []
    while n not in seq:
        seq.append(n)
        n = step(n)
    return seq, n


def obstruction(depth, multiplier=1):
    """All j=-1 mod 2**(depth+7) avoid meetings through depth.

    Start slopes are divisible by 2**9; the initial difference from
    the signed anchor is divisible by 2**(depth+16). Each T step
    loses at most one factor of 2. Signed anchors are distinct mod 2**16.
    """
    assert depth >= 0 and multiplier >= 1
    j = multiplier * 2**(depth+7) - 1
    b = 3178 + 4608*j
    a, c = b, 9*b-1
    left, right = [], []
    for _ in range(depth+1):
        left.append(a % 65536)
        right.append(c % 65536)
        a, c = step(a), step(c)
    assert set(left).isdisjoint(right)
    return j


def self_test():
    l, lc = signed_trace(-1430)
    r, rc = signed_trace(-12871)
    assert (len(l), lc, len(r), rc) == (20, -25, 26, -10)
    assert set(l).isdisjoint(r)
    assert all(-65536 < x < 0 for x in l+r)
    for d in (0, 1, 8, 20, 64, 128):
        for k in (1, 3, 11):
            obstruction(d, k)
    for depth in range(10, 19):
        hits = census(depth)
        modulus = 2**(depth-9)
        cover = set()
        for r, m, t in hits:
            assert t <= depth and modulus % m == 0
            for j in range(r, modulus, m):
                assert j not in cover
                cover.add(j)
        # Compare two independent representatives per cylinder; equality
        # of two affine functions at distinct inputs determines identity.
        for j in range(modulus):
            x = []
            for v in (j, j+modulus):
                a = 3178+4608*v
                b = 9*a-1
                first = None
                for t in range(depth+1):
                    if a == b:
                        first = t
                        break
                    a, b = step(a), step(b)
                x.append(first)
            assert (j in cover) == (x[0] is not None and x[0] == x[1])
    print('self-test passed')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--depth', type=int, default=22)
    p.add_argument('--self-test', action='store_true')
    args = p.parse_args()
    if args.self_test:
        self_test()
    assert 0 <= args.depth <= 28
    hits = census(args.depth)
    modulus = 2**max(0, args.depth-9)
    covered = sum(modulus//m for _, m, _ in hits)
    print(f'depth={args.depth} rays={len(hits)} covered={covered}/{modulus}')
    print('first-depth counts:', dict(sorted(Counter(t for _, _, t in hits).items())))
    print('obstruction witness j:', obstruction(args.depth))


if __name__ == '__main__':
    main()
