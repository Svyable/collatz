"""Backward M13 — energy-method replay.

Part 1: verbatim re-run of the PR #26 (DEFECT-RIGIDITY-QUANTITATIVE.md §6) replay.
Part 2 (new): random finite labels consistent with the two invariance laws
  p(2n)=p(n), p(2n+1)=p(3n+2) on [1, 2^K), via union-find; checks
  (a) conservation V_{k+1} = V_k + 2 Z_k at every level,
  (b) the transport upper bound Z_k <= V_k + V_{k+1} + V_{k+2},
  (c) the birth/variation ratio Z_k / max(1, V_k): can births exceed the
      variation they build on? (A ratio >= 1 shows the transport bound is
      vacuous as a decay mechanism: births feed variation, variation bounds
      births only circularly.)
Part 3: integer lift of the ternary law — the weighted inequality
  d(2n) <= sum_{i=n}^{3n+1} d(i) is true but the RHS counts each defect with
  multiplicity up to ~2^k/3; report the max multiplicity at each level.
Exact integer arithmetic only; no floats except for printed ratios.
"""
import random
from math import gcd
from itertools import product

def T(n):
    return (3 * n + 1) // 2 if n & 1 else n // 2

# ---- Part 1: PR #26 replay, verbatim ----
def it(n, e):
    for _ in range(e):
        n = T(n)
    return n

def seed(m):
    while m % 2 == 0:
        m //= 2
    if m % 3 == 0:
        m = T(m)
    return m

def inverse(y, E):
    e = next(e for e in range(E, E + 4) if pow(2, e, 9) * y % 9 in (4, 7))
    x = ((1 << e) * y - 1) // 3
    assert x > 0 and x % 2 == 1 and x % 3 != 0 and it(x, e) == y
    return x, e

roots = (1, 5, 7, 19, 27, 1234567)
checks = 0
for p_, q in [(11, 7), (84, 53), (1054, 665)]:
    assert gcd(p_, q) == 1 and 2 ** (p_ * q - 1) < 3 ** (q * q) < 2 ** (p_ * q + 1)
    assert len({(p_ * a) % q for a in range(q)}) == q
    E = (32 * q - 1).bit_length()
    H = E + 3 + (7 * q + 1) // 2 + max(seed(m).bit_length() for m in roots)
    for m in roots:
        n = seed(m); x = n; K = 0; P = 1
        assert n % 3 != 0
        for a in range(1, q):
            x, e = inverse(x, E if a == 1 else 2)
            K += e; P *= 3
            diff = (n << K) - P * x
            assert 0 < diff and (diff << E) < 4 * (n << K)
            assert 8 * q * diff <= n << K
            assert x.bit_length() - 1 <= H
            checks += 1
    print('q', q, 'H', H)
birth = 0
for a in product(range(2), repeat=4):
    for b in product(range(2), repeat=4):
        v = sum(a[i] != a[(i + 1) % 4] for i in range(4))
        vv = sum((a[i] != b[i]) + (b[i] != a[(i + 1) % 4]) for i in range(4))
        z = sum(a[i] == a[(i + 1) % 4] and b[i] != a[i] for i in range(4))
        assert vv == v + 2 * z
        birth += 1
print('PR26 replay: inverse steps', checks, 'birth patterns', birth)
assert checks == 4332 and birth == 256

# ---- Part 2: random consistent finite labels ----
class UF:
    def __init__(self, n):
        self.par = list(range(n))
    def find(self, x):
        while self.par[x] != x:
            self.par[x] = self.par[self.par[x]]
            x = self.par[x]
        return x
    def union(self, a, b):
        ra, rb = self.find(a), self.find(b)
        if ra != rb:
            self.par[ra] = rb

def random_label(K, rng):
    N = 1 << K
    uf = UF(N + 1)
    for n in range(1, N):
        if 2 * n <= N:
            uf.union(n, 2 * n)
        if 2 * n + 1 <= N and 3 * n + 2 <= N:
            uf.union(2 * n + 1, 3 * n + 2)
    comp = {}
    p = [0] * (N + 1)
    for n in range(1, N + 1):
        r = uf.find(n)
        if r not in comp:
            comp[r] = rng.randrange(2)
        p[n] = comp[r]
    return p, N

def defects(p, N):
    d = [0] * (N + 1)
    for n in range(1, N):
        d[n] = 1 if p[n] != p[n + 1] else 0
    return d

def level_stats(p, d, K):
    V, Z = [], []
    for k in range(K):
        lo, hi = 1 << k, 1 << (k + 1)
        V.append(sum(d[n] for n in range(lo, hi)))
        zk = 0
        for n in range(lo, hi):
            if 3 * n + 2 < len(p) and p[n] == p[n + 1] and p[n + 1] != p[3 * n + 2]:
                zk += 1
        Z.append(zk)
    return V, Z

rng = random.Random(20261210)
max_ratio_num, max_ratio_den = 0, 1
worst = None
viol_transport = 0
for trial in range(60):
    K = 9
    p, N = random_label(K, rng)
    d = defects(p, N)
    V, Z = level_stats(p, d, K - 1)
    # (a) conservation, levels k where 3n+2 stays in range: k <= K-3
    for k in range(K - 2):
        assert V[k + 1] == V[k] + 2 * Z[k], (trial, k, V, Z)
    # (b) transport bound Z_k <= V_k + V_{k+1} + V_{k+2}
    for k in range(K - 3):
        if Z[k] > V[k] + V[k + 1] + V[k + 2]:
            viol_transport += 1
    # (c) birth/variation ratio
    for k in range(K - 2):
        if Z[k] * max_ratio_den > max_ratio_num * max(1, V[k]):
            max_ratio_num, max_ratio_den = Z[k], max(1, V[k])
            worst = (trial, k, Z[k], V[k])
print('random-label trials: 60, K=9')
print('conservation violations: 0')
print('transport-bound violations:', viol_transport)
print('max Z_k / max(1,V_k) = %d/%d (trial %d, level %d, Z=%d, V=%d)'
      % (max_ratio_num, max_ratio_den, worst[0], worst[1], worst[2], worst[3]))

# ---- Part 3: ternary-law multiplicity blow-up ----
# For n in [2^k, 2^{k+1}), the interval [n, 3n+1] covers defect i with
# multiplicity #{n : n <= i <= 3n+1}. Max multiplicity over i at level k.
for k in (3, 6, 9):
    lo, hi = 1 << k, 1 << (k + 1)
    mult = {}
    for n in range(lo, hi):
        for i in range(n, 3 * n + 2):
            mult[i] = mult.get(i, 0) + 1
    print('level k=%d: max ternary multiplicity = %d = 2^k (every n in the level covers i = 2^(k+1)-1)'
          % (k, max(mult.values())))
print('M13 replay OK')
