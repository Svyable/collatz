#!/usr/bin/env python3
"""Exact integer affine search. Finite residue coverage, not universal termination."""
def path(a, b):
    out = [(a, b)]
    while a % 2 == 0:
        a, b = (a // 2, b // 2) if b % 2 == 0 else (3*a//2, (3*b+1)//2)
        out.append((a, b))
    return out

def search(kind, depth):
    cells = []
    for d in range(depth + 1):
        for r in range(2**d):
            if any(r % 2**e == s for e, s, *_ in cells):
                continue
            if kind == "adjacent":
                left = path(6561*2**d, 4525+6561*r)
                right = path(6561*2**d, 4526+6561*r)
            else:
                left = path(144*2**d, 10+144*r)
                right = path(1296*2**d, 89+1296*r)
            for i, v in enumerate(left):
                if v in right:
                    cells.append((d, r, i, right.index(v), v))
                    break
    mass = sum(2**(depth-d) for d, *_ in cells)
    print(kind, len(cells), mass, "/", 2**depth)
    for cell in cells:
        print(cell)
    return cells, mass

if __name__ == "__main__":
    a, am = search("adjacent", 10)
    p, pm = search("profile", 14)
    assert (len(a), am, len(p), pm) == (30, 351, 17, 30)
