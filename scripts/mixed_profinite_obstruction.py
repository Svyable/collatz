#!/usr/bin/env python3
"""Exact finite regressions of the mixed shadow; not the all-clock proof."""
from fractions import Fraction

def inverse_shadow_census(max_a=12, max_b=22):
    states = checks = 0
    for a in range(max_a + 1):
        layer = [(3**a - 2**a, 0)]
        for b in range(max_b + 1):
            den = 2**max(a-b, 0)
            nxt = []
            for n, v in layer:
                states += 1
                if 3**v * 2**a >= 3**a * 2**b:
                    checks += 1
                    assert (b, v, n) == (a, a, 0), (a,b,v,n)
                if b == max_b:
                    continue
                even = n if b < a else 2*n
                odd = n-den//2 if b < a else 2*n-1
                nxt.append((even, v))
                if odd % 3 == 0:
                    nxt.append((odd//3, v+1))
            layer = nxt
    return states, checks

def T(n):
    return (3*n+1)//2 if n % 2 else n//2

def check_finite_cylinder(L, samples=5):
    p,q = 2**L,3**L
    root = q*((-pow(q,-1,p)) % p)
    assert root > 0 and root % p == p-1 and root % q == 0
    nodes = 0
    for t in range(samples):
        n = root + t*p*q
        z = n
        for a in range(L+1):
            cur = {z}
            for b in range(L+1):
                nodes += len(cur)
                assert all(m >= n for m in cur), (L,n,a,b,min(cur))
                nxt = {2*m for m in cur}
                nxt.update((2*m-1)//3 for m in cur if m%3 == 2)
                cur = nxt
            z = T(z)
    return root,nodes

if __name__ == '__main__':
    c = inverse_shadow_census()
    assert c == (53964,13), c
    print('shadow states, slope-eligible states:', c)
    total = 0
    for L in range(1,13):
        n, nodes = check_finite_cylinder(L)
        total += nodes
        print(L,n,nodes)
    print('actual inverse tree nodes checked:',total)
