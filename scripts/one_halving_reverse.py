#!/usr/bin/env python3
"""Exact reversible macro replay; no bounded test is used as a universal proof."""
from fractions import Fraction

def val(n, p):
    assert n > 0
    k = 0
    while n % p == 0:
        k += 1
        n //= p
    return k, n

def forward(x):
    if x % 12 != 7:
        return None
    s, u = val(x+1, 2)
    b = s-1
    h, w = val(3**b*u-1, 2)
    if h < 2 or h % 2:
        return None
    a = h//2
    return a, b, 2*3**a*w+1

def reverse(y):
    if y % 12 != 7:
        return None
    a, w = val((y-1)//2, 3)
    b, u = val(4**a*w+1, 3)
    if not a or not b:
        return None
    x = 2**(b+1)*u-1
    return (a, b, x) if x % 12 == 7 else None

def extend(row, a, b):
    x, y, dx, dy = row
    q = 2**(b+2*a)
    u = (1+4**a)*pow(3**b,-1,2*4**a) % (2*4**a)
    residue = 2**(b+1)*u-1
    assert (residue-y)%4 == 0
    t = ((residue-y)//4)*pow(dy//4,-1,q) % q
    x, y = x+dx*t, y+dy*t
    actual = forward(y)
    assert actual is not None and actual[:2] == (a,b)
    z = actual[2]
    ndx, ndy = dx*q, dy*3**(a+b)
    assert forward(y+dy*q) == (a,b,z+ndy)
    assert reverse(z) == (a,b,y)
    assert reverse(z+ndy) == (a,b,y+dy*q)
    return x,z,ndx,ndy

if __name__ == "__main__":
    fwd = back = 0
    for x in range(7,200000,12):
        f, g = forward(x), reverse(x)
        if f:
            assert reverse(f[2]) == (f[0],f[1],x)
            fwd += 1
        if g:
            assert forward(g[2]) == (g[0],g[1],x)
            back += 1
    assert (fwd,back) == (5554,4165)
    rows = [(7,7,12,12)]
    for depth in range(1,4):
        rows = [extend(row,a,b) for row in rows for a in range(1,5) for b in range(1,5)]
        assert len(rows) == 16**depth
        assert len({(x%dx,dx) for x,y,dx,dy in rows}) == len(rows)
        assert len({(y%dy,dy) for x,y,dx,dy in rows}) == len(rows)
        pf = sum((Fraction(12,dx) for x,y,dx,dy in rows),Fraction())
        pb = sum((Fraction(12,dy) for x,y,dx,dy in rows),Fraction())
        onef = sum(Fraction(1,2**(b+2*a)) for a in range(1,5) for b in range(1,5))
        oneb = sum(Fraction(1,3**(a+b)) for a in range(1,5) for b in range(1,5))
        assert pf == onef**depth and pb == oneb**depth
        mf = sum((Fraction(12*dy,dx*dx) for x,y,dx,dy in rows),Fraction())
        mb = sum((Fraction(12*dx,dy*dy) for x,y,dx,dy in rows),Fraction())
        assert mf == sum(Fraction(3**(a+b),2**(2*b+4*a)) for a in range(1,5) for b in range(1,5))**depth
        assert mb == sum(Fraction(2**(b+2*a),3**(2*(a+b))) for a in range(1,5) for b in range(1,5))**depth
    print("exact inverse replays:",fwd,back,"word cylinders:",len(rows))
