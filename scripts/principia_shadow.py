#!/usr/bin/env python3
"""Finite replay of the explicit witnesses; the universal claim uses Lean."""

def T(x):
    return x//2 if x%2==0 else (3*x+1)//2

def orbit(x, n):
    out = [x]
    for _ in range(n):
        out.append(T(out[-1]))
    return out

def cycle_set(x):
    out = set()
    while x not in out:
        out.add(x)
        x = T(x)
    return out

def replay(seed, left, right, a, b):
    A, B = cycle_set(-a), cycle_set(-b)
    assert A.isdisjoint(B)
    assert all(-8192 < z < 0 for z in A|B)
    for N in range(129):
        k = seed*(64**(N+3)-1)//9
        x,y = left(k),right(k)
        X,Y = orbit(x,N),orbit(y,N)
        assert x>0 and y>0
        assert all((p-q)%8192==0 for p,q in zip(X,orbit(-a,N)))
        assert all((p-q)%8192==0 for p,q in zip(Y,orbit(-b,N)))
        assert set(X).isdisjoint(Y)
    print(f"shadows {-a}, {-b}: 129 explicit horizons checked")

if __name__ == "__main__":
    replay(1,lambda k:10+144*k,lambda k:89+1296*k,6,55)
    replay(7,lambda j:3178+4608*j,lambda j:28601+41472*j,406,3655)
