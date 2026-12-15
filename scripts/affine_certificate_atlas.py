#!/usr/bin/env python3
"""Bounded symbolic search, exact integer coefficients, no Collatz proof."""
from collections import deque
import json

M = 1536
OLD = [27, 31, 39, 63, 91, 103, 111, 123, 127, 159, 175, 199, 219, 231, 255, 283, 295, 303, 319, 327, 367, 379]

def advance(z):
    a, b = z
    if b % 2:
        return None
    return ((3*a+1)//2, 3*b//2) if a % 2 else (a//2, b//2)

def search(r):
    z = (r, M)
    i, best = 0, None
    while z is not None:
        q = deque([(z, 0)])
        seen = {z}
        while q:
            (a, b), j = q.popleft()
            if 0 < a < r and b <= M:
                candidate = (i+j, i, j, a, b, *z)
                if best is None or candidate < best:
                    best = candidate
                continue
            if j == 9 or (best is not None and i+j >= best[0]):
                continue
            children = [(2*a, 2*b)]
            if a % 3 == 2 and b % 3 == 0:
                children.append(((2*a-1)//3, 2*b//3))
            for v in children:
                if v not in seen:
                    seen.add(v)
                    q.append((v, j+1))
        z = advance(z)
        i += 1
    return best

def trace(z, n):
    for _ in range(n):
        z = advance(z)
        assert z is not None
    return z

def main():
    roots = [r for r in range(M) if r % 384 in OLD]
    rows = []
    for r in roots:
        x = search(r)
        if x is None:
            continue
        _, i, j, a, b, c, d = x
        assert 0 < a < r and b <= M
        assert trace((r, M), i) == trace((a, b), j) == (c, d)
        rows.append([r, i, j, a, b, c, d])
    expected = [[39,8,0,38,1458,38,1458],[63,8,6,47,1152,182,4374],[123,8,0,118,1458,118,1458],[175,8,0,167,1458,167,1458],[199,8,0,190,1458,190,1458],[219,8,0,209,1458,209,1458],[295,8,0,281,1458,281,1458],[319,8,6,239,1152,911,4374],[367,9,1,349,1458,524,2187],[379,8,0,361,1458,361,1458],[411,9,1,391,1458,587,2187],[475,8,0,452,1458,452,1458],[487,9,1,463,1458,695,2187],[687,8,0,653,1458,653,1458],[711,8,0,676,1458,676,1458],[799,9,1,759,1458,1139,2187],[807,8,0,767,1458,767,1458],[831,8,6,623,1152,2369,4374],[879,9,1,835,1458,1253,2187],[891,8,0,847,1458,847,1458],[895,9,7,671,1152,3827,6561],[943,8,0,896,1458,896,1458],[967,8,0,919,1458,919,1458],[987,8,0,938,1458,938,1458],[999,9,1,949,1458,1424,2187],[1063,8,0,1010,1458,1010,1458],[1087,8,6,815,1152,3098,4374],[1147,8,0,1090,1458,1090,1458],[1243,8,0,1181,1458,1181,1458],[1311,9,1,1245,1458,1868,2187],[1407,9,7,1055,1152,6014,6561],[1435,9,1,1363,1458,2045,2187],[1455,8,0,1382,1458,1382,1458],[1479,8,0,1405,1458,1405,1458]]
    assert rows == expected
    assert len(roots) == 88 and len(rows) == 34
    assert sum(row[2] > 0 for row in rows) == 14
    print(json.dumps({"modulus": M, "initial": len(roots),
                      "excluded": len(rows), "remaining": len(roots)-len(rows),
                      "rows": rows}, indent=2))

if __name__ == "__main__":
    main()
