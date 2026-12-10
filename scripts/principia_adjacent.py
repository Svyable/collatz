#!/usr/bin/env python3
"""Exact affine parity-prefix search; no sampled convergence assumptions."""

def prefix(a, b):
    states = [(a, b)]
    while b % 2 == 0:
        if a % 2:
            a, b = (3*a+1)//2, 3*b//2
        else:
            a, b = a//2, b//2
        states.append((a, b))
    return states

def search(depth):
    frontier = [0]
    hits = []
    for d in range(1, depth+1):
        remaining = []
        for p in frontier:
            for r in (p, p + 2**(d-1)):
                left = prefix(4525 + 6561*r, 6561*2**d)
                right = prefix(4526 + 6561*r, 6561*2**d)
                pairs = [(i,j,x) for i,x in enumerate(left)
                         for j,y in enumerate(right) if x == y]
                if pairs:
                    i,j,x = min(pairs, key=lambda h: h[0]+h[1])
                    hits.append((r, 2**d, i, j, x))
                else:
                    remaining.append(r)
        frontier = remaining
    return hits, frontier

def main():
    hits, remaining = search(8)
    expected = [(7,8),(5,16),(24,32),(9,32),(0,64),(1,64),
                (112,128),(4,128),(17,128),(16,256),(100,256),
                (246,256),(241,256)]
    assert [(r,m) for r,m,*_ in hits] == expected
    covered = [r for r in range(256)
               if any(r % m == a for a,m in expected)]
    assert len(covered) == 82 and len(remaining) == 174
    assert all(sum(r % m == a for a,m in expected) <= 1
               for r in range(256))
    assert set(covered).isdisjoint(remaining)
    for r,m,i,j,meeting in hits:
        print(f"j={r}+{m}t: steps {i},{j}; meet={meeting[0]}+{meeting[1]}t")
    print("82/256 residue classes covered; 174 unresolved at depth 8")

if __name__ == "__main__":
    main()
