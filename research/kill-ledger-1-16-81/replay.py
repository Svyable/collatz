#!/usr/bin/env python3
"""Exact targeted replay for kill-ledger items 1, 16, 81 (PR #41 head ac09c85).
No census: only the pinned instances named in KILL-LEDGER.md are checked.
All arithmetic is exact integer arithmetic.
"""
from math import gcd


def T(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def it(x, k):
    for _ in range(k):
        x = T(x)
    return x


def E(x):
    return 2 * x


def O(x):
    assert x % 3 == 2, f"O illegal at {x}"
    return (2 * x - 1) // 3


def live_params(n):
    """(r, u) if n = 2^r u-1 is live (r>=2, u odd, 3^r u == 3 mod 4), else None."""
    v, r = n + 1, 0
    while v % 2 == 0:
        v //= 2
        r += 1
    if r >= 2 and v % 2 == 1 and (3**r * v) % 4 == 3:
        return r, v
    return None


def p_of(r, u):
    h = (3**r * u - 1) // 2
    return T(h)


# ---------------------------------------------------------------- job 1
# Least live input is n=7 (r=3, u=1), p=20; no m<7 ever reaches p.
assert all(live_params(n) is None for n in (1, 3, 5))
assert live_params(7) == (3, 1)
assert it(7, 5) == 20 and p_of(3, 1) == 20
entry_steps = {1: 1, 2: 0, 3: 4, 4: 1, 5: 3, 6: 5}  # T-steps to first reach 2
for m in range(1, 7):
    x, seen = m, []
    for _ in range(entry_steps[m]):
        seen.append(x)
        x = T(x)
    assert x == 2 and 20 not in seen
    assert T(2) == 1 and T(1) == 2  # {1,2} is a closed cycle, never 20
print("job1: n=7 least live; orbits of 1..6 enter {1,2} without 20")

# ---------------------------------------------------------------- job 16
# Branch (r,u)=(4,15): n=239, p=911, fresh seed q_1=2429 (k=1).
n, q = 239, 2429
assert live_params(n) == (4, 15) and p_of(4, 15) == 911
assert O(E(E(911))) == q
assert it(n, 6) == 911 and it(167, 15) == 911

# Multi-alternation witness from p: E^2 O^6 E O^2 E O^3 -> 167.
word = ['E', 'E'] + ['O'] * 6 + ['E'] + ['O'] * 2 + ['E'] + ['O'] * 3
assert len(word) == 15
x = 911
for ch in word:
    x = E(x) if ch == 'E' else O(x)
assert x == 167

# Two-run family E^j O^s from q: least legal j_s per s.
assert (q + 1) == 2 * 3**5 * 5  # v_3(q+1) = 5 exactly, so j_0 legal iff s<=5


def least_j(q, s):
    mod = 3**s
    for j in range(2 * 3 ** (s - 1)):
        if (pow(2, j, mod) * q) % mod == mod - 1:
            return j
    return None


expected_j = {1: 0, 2: 0, 3: 0, 4: 0, 5: 0, 6: 162, 7: 648}
expected_m_small = {1: 1619, 2: 1079, 3: 719, 4: 479, 5: 319}
for s in range(1, 8):
    j = least_j(q, s)
    assert j == expected_j[s], (s, j)
    # m < n  <=>  (2^j q + 1) * 2^s < n * 3^s   (exact cross-multiplication)
    assert (2**j * q + 1) * 2**s > n * 3**s, f"s={s} unexpectedly wins"
    if s in expected_m_small:
        assert (2**j * q + 1) * 2**s // 3**s - 1 == expected_m_small[s]
# s >= 8: legality forces m+1 >= 2^s >= 256 > 239 >= m+1 if m < n.
assert 2**8 > n
print("job16: E^jO^s loses for all s (j_s=0 s<=5; 162,648 at s=6,7; 2^s bound s>=8);"
      " multi-alternation witness 167 replays")

# ---------------------------------------------------------------- job 81
# PR #41 symbolic charts: larger-source residues mod 144 are constant != 10.
charts = {"route3": (48614395, 76527504, 139), "fixed-input": (239, 46656, 95)}
for name, (a, step, residue) in charts.items():
    assert a % 144 == residue and step % 144 == 0 and residue != 10
    assert a % 4 == 3 and step % 4 == 0  # live class: n == 3 (mod 4)
    assert live_params(a) is not None
# Sparse parents (pinned upstream sparse_index: S c => c % 144 == 10) are 2 mod 4.
assert 10 % 4 == 2 and 3 % 4 != 10 % 4
# Every live source is 3 mod 4 because 4 | 2^r for r >= 2 (finite sanity;
# the proof in the ledger is symbolic in r).
assert all((2**r) % 4 == 0 for r in range(2, 65))
print("job81: chart residues mod144 = 139, 95; live == 3 (mod 4) vs sparse == 2 (mod 4)")

print("kill-ledger replay OK")
