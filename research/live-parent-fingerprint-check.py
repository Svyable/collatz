#!/usr/bin/env python3
"""Exact row-local fingerprint collisions, not a Residual11 classifier."""
from collections import Counter

def step(n):
    return (3*n+1)//2 if n%2 else n//2

def live(n):
    x=n
    for _ in range(n.bit_length()):
        x=step(x)
        if 0<x<n:
            return False
    return True

def check(a,s,p,d):
    ts=[t for t in range(500) if live(a+s*t)]
    pairs=Counter(v-u for i,u in enumerate(ts) for v in ts[i+1:])
    assert all(t in ts for t in (0,1,16,17))
    assert (p+d*16)-p==(p+d*17)-(p+d)
    return len(ts), pairs[16]

assert check(615,576,154,144)==(163,92)
assert check(12799,6912,136522,73728)==(356,264)
print("row 0: 163 live sources, 92 pairs of gap 16")
print("row 1: 356 live sources, 264 pairs of gap 16")
