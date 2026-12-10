#!/usr/bin/env python3
"""Enumerate uniform affine meetings on the direct Profile214 family.

An affine pair (a,b) denotes a+b*t, t >= 0. All operations use exact
integers. Stop before the parity of the ray becomes parameter-dependent.
This is a candidate generator, not Lean certification or sparse membership.
"""
import argparse
import json

def trace(a, b):
    values = [(a,b)]
    while b % 2 == 0:
        if a % 2:
            a,b = (3*a+1)//2, 3*b//2
        else:
            a,b = a//2,b//2
        values.append((a,b))
    return values

def meeting(r, m):
    left = trace(10+144*r, 144*m)
    right = trace(89+1296*r, 1296*m)
    positions = {v:j for j,v in enumerate(right)}
    for i,v in enumerate(left):
        if v in positions:
            return dict(residue=r, modulus=m, left_steps=i,
                        right_steps=positions[v], intercept=v[0], slope=v[1])
    return None

def sweep(depth):
    frontier = [0]
    hits = []
    summaries = []
    for d in range(depth+1):
        m = 1 << d
        next_frontier = []
        for r in frontier:
            result = meeting(r,m)
            if result is not None:
                hits.append(result)
            elif d < depth:
                next_frontier.extend((r,r+m))
        covered = sum(m//row["modulus"] for row in hits)
        assert covered <= m
        summaries.append(dict(depth=d, cylinders=len(hits),
                              covered=covered, denominator=m))
        frontier = next_frontier
    return summaries,hits

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth",type=int,default=18)
    parser.add_argument("--rows",action="store_true")
    args = parser.parse_args()
    if not 0 <= args.depth <= 20:
        parser.error("depth must be between 0 and 20")
    summaries,rows = sweep(args.depth)
    expected = {12:(2,3),14:(17,30),16:(123,259),18:(653,1730)}
    for row in summaries:
        if row["depth"] in expected:
            assert (row["cylinders"],row["covered"]) == expected[row["depth"]]
    print(json.dumps(dict(summaries=summaries, **({"rows":rows} if args.rows else {})),indent=2))

if __name__ == "__main__":
    main()
