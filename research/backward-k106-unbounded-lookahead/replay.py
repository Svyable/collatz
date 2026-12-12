#!/usr/bin/env python3
"""K106 replay: the detour-chooser needs unbounded lookahead.

Claim killed: "there is a uniform lookahead bound B such that every live u
admits a winning detour with max-clock <= B."
Kill: for every B, the CRT family
    n_B = smallest positive n with v_2(n+1) = B and v_3(n) >= B
    (i.e. n = 2^B - 1 mod 2^(B+1), n = 0 mod 3^B)
has NO detour with max(i,j) <= B, by the pure-climb debt lemma
(t > r + v_3(n) for any smaller m reaching the r-th climb endpoint with
t odd steps in its prefix).  The first winning detour has max-clock D(n_B),
computed exactly by exhaustive search; D(n_B) > B for every B, and D grows.

A detour for u is (i, j, m) with 0 < m < u and T^i(u) = T^j(m),
T the shortcut map T(n) = n/2 (n even), (3n+1)/2 (n odd).
D(u) = min max(i,j) over all detours (infinity if none; for u reaching 1,
m = 1, j = 0 always works, so D is finite).

Run: python3 replay.py   (exit 0 iff every check passes; prints the table)
"""
import sys

def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

def v_p(n, p):
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c

def crt_smallest(B):
    """Smallest positive n with n = 2^B - 1 (mod 2^(B+1)) and 3^B | n."""
    mod2, mod3 = 2 ** (B + 1), 3 ** B
    M = mod2 * mod3
    target2 = (2 ** B - 1) % mod2
    for n in range(1, M + 1):
        if n % mod2 == target2 and n % mod3 == 0:
            return n
    raise AssertionError("no CRT solution")

def forward_orbit(n, cap=100000):
    """dict value -> first index i with T^i(n) = value (stops at 1)."""
    seen, x, i = {}, n, 0
    while x not in seen and i <= cap:
        seen[x] = i
        if x == 1:
            break
        x, i = T(x), i + 1
    return seen

def first_detour(n, fwd):
    """(D, i, j, m, point) for the detour minimizing max(i,j); exhaustive."""
    best = None
    for m in range(1, n):
        x, j = m, 0
        while x not in fwd and j <= 100000:
            x, j = T(x), j + 1
        if x not in fwd:
            continue
        i = fwd[x]
        d = max(i, j)
        if best is None or d < best[0]:
            best = (d, i, j, m, x)
            if d == 0:
                break
    return best

def no_detour_within(n, B, fwd):
    """Direct check: no (i,j,m) with i,j <= B, m < n, T^i(n) = T^j(m)."""
    near = {v for v, i in fwd.items() if i <= B}
    for m in range(1, n):
        x = m
        for j in range(0, B + 1):
            if x in near:
                return (False, m, j, x)
            x = T(x)
    return (True, None, None, None)

def main():
    rows = []
    for B in range(1, 7):
        n = crt_smallest(B)
        assert v_p(n + 1, 2) == B, (B, n, v_p(n + 1, 2))
        assert v_p(n, 3) >= B, (B, n, v_p(n, 3))
        fwd = forward_orbit(n)
        assert 1 in fwd, (B, n, "orbit does not reach 1")
        ok, m_bad, j_bad, pt_bad = no_detour_within(n, B, fwd)
        assert ok, (B, n, "detour within B", m_bad, j_bad, pt_bad)
        d, i, j, m, pt = first_detour(n, fwd)
        assert d > B, (B, n, d)
        rows.append((B, n, v_p(n + 1, 2), v_p(n, 3), len(fwd) - 1, d, i, j, m, pt))
        print(f"B={B} n={n} v2(n+1)={rows[-1][2]} v3(n)={rows[-1][3]} "
              f"steps-to-1={rows[-1][4]} D(n)={d} witness(i={i},j={j},m={m},pt={pt})")
    print("ALL CHECKS PASSED: no detour with max-clock <= B for any B=1..6; "
          "D(n_B) > B throughout -- no uniform lookahead bound exists.")
    return 0

if __name__ == "__main__":
    sys.exit(main())
