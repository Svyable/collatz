#!/usr/bin/env python3
"""Exact replay for the substitution-itinerary audit.

Checks (all exact integer arithmetic, no floats):
 1. Block correction term d is injective on blocks of fixed length L and
    ones-count r, for L <= 9 (hence d_A != d_B for distinct equal-ones
    blocks -- the link coefficient is nonzero).
 2. Block prefix formula: for every ordered pair of distinct equal-ones
    blocks with L <= 6, the fixed word w (built by iteration) satisfies
    wordJ w (L*M) = r*M and
    wordD w (L*M) = d_A * geomS(2^L, 3^r, M) + (d_B - d_A) * preS(w, 2^L, 3^r, M)
    for M <= 12.
 3. Functional equation coefficients: F(z) = A(z)/(1-z^L) + (B-A)(z) F(z^L)
    as formal power series to degree 200, for the same block pairs.
    Also (B-A) divisible by (1-z) (equal ones), i.e. the (1-z) factor.
 4. Mahler exponent margin: for every 2 <= L <= 60 and r < L there is an
    auxiliary degree D <= 400 with 3^(r*(D+3)) < 2^(2*D*L)
    (linear-auxiliary valuation exponent 2*D*L vs height exponent
    r*(D+3)*log2(3), worst case r = L-1 included).
 5. Sharpe case L=3, r=2: the six ordered block pairs, d values, and the
    exponent margin at D=4.

Note: Sven's scout pass reported 7,055 exact checks on length-three
two-odd-step cases; that count is NOT reproduced here. This replay is an
independent check with its own count, printed at the end.
"""
from itertools import combinations

checks = 0

def block_d(block):
    # d(x.xs) = x * 3^(ones xs) + 2 * d(xs)
    if not block:
        return 0
    return block[0] * 3 ** sum(block[1:]) + 2 * block_d(block[1:])

def word_j(w, T):
    return sum(w[:T])

def word_d(w, T):
    d = 0
    for t in range(T):
        d = 3 ** w[t] * d + 2 ** t * w[t]
    return d

def pre_s(w, a, b, M):
    return sum(w[q] * a ** q * b ** (M - 1 - q) for q in range(M))

def geom_s(a, b, M):
    return sum(a ** q * b ** (M - 1 - q) for q in range(M))

def blocks(L, r):
    out = []
    for pos in combinations(range(L), r):
        blk = [0] * L
        for p in pos:
            blk[p] = 1
        out.append(tuple(blk))
    return out

# 1. injectivity of d on fixed (L, r)
for L in range(1, 10):
    for r in range(L + 1):
        seen = {}
        for blk in blocks(L, r):
            d = block_d(blk)
            assert d not in seen, (L, r, blk, seen.get(d))
            seen[d] = blk
            checks += 1

# 2 + 3. prefix formula and functional equation
for L in range(2, 7):
    for r in range(1, L):
        for A in blocks(L, r):
            for B in blocks(L, r):
                if A == B:
                    continue
                # fixed word by iteration from a prolongable seed:
                # use the abstract block equation w[Lq+j] = block_{w[q]}[j]
                # with w built level by level; seed letter 0 and 1 both tried,
                # keep whichever is consistent (prefix-stable).
                for seed in (0, 1):
                    w = [seed]
                    ok = True
                    while len(w) < L * 40:
                        nxt = []
                        for letter in w:
                            nxt.extend(B if letter == 1 else A)
                        if nxt[:len(w)] != w:
                            ok = False
                            break
                        w = nxt
                    if not ok:
                        continue
                    dA, dB = block_d(A), block_d(B)
                    assert dA != dB
                    checks += 1
                    for M in range(13):
                        assert word_j(w, L * M) == r * M
                        assert word_d(w, L * M) == (
                            dA * geom_s(2 ** L, 3 ** r, M)
                            + (dB - dA) * pre_s(w, 2 ** L, 3 ** r, M))
                        checks += 2
                    # functional equation to degree 200:
                    # (1-z^L) F(z) = A(z) + (1-z^L)(B-A)(z) F(z^L)
                    N = min(200, len(w) - L)
                    F = w[:N]
                    lhs = [F[i] - (F[i - L] if i >= L else 0) for i in range(N)]
                    BA = [B[j] - A[j] for j in range(L)]
                    assert sum(BA) == 0  # (1-z) divides B-A
                    checks += 1
                    rhs = [0] * N
                    for j in range(L):
                        rhs[j] += A[j]
                    # (1-z^L)(B-A)(z) F(z^L): coeff of z^i
                    for i in range(N):
                        s = 0
                        for j in range(L):
                            # term BA[j] z^j * F(z^L), minus z^L shift
                            for sgn, shift in ((1, j), (-1, j + L)):
                                rem = i - shift
                                if rem >= 0 and rem % L == 0 and rem // L < len(F):
                                    s += sgn * BA[j] * F[rem // L]
                        rhs[i] += s
                    assert lhs == rhs, (A, B, seed)
                    checks += 1

# 4. exponent margin existence
worst = []
for L in range(2, 61):
    for r in range(1, L):
        D = next(D for D in range(1, 401) if 3 ** (r * (D + 3)) < 2 ** (2 * D * L))
        worst.append((D, L, r))
        checks += 1
worst.sort(reverse=True)

# 5. Sharpe case detail
print("Sharpe L=3 r=2 ordered pairs (A=block0, B=block1):")
for A in blocks(3, 2):
    for B in blocks(3, 2):
        if A != B:
            print(f"  A={''.join(map(str,A))} d_A={block_d(A)}  "
                  f"B={''.join(map(str,B))} d_B={block_d(B)}")
            checks += 1
assert 3 ** (2 * 7) < 2 ** 24
checks += 1
print(f"exponent margin worst (D,L,r) for L<=60: {worst[:3]}")
print(f"REPLAY OK: {checks} exact checks")
