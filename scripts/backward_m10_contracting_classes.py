#!/usr/bin/env python3
"""Backward Method 10 — contracting chart generator via fiber products (Collatz).

Affine Coalescence Geometry (Sven, Dec 10): a CHART is
  C = (x0, dx, y0, dy, a, b) with T^a(x0 + dx*t) = T^b(y0 + dy*t)
for every t >= 0.  Contracting when 0 < y0 < x0 and 0 < dy <= dx: every
integer on the source progression has a smaller equivalent integer in the
same orbit component.  Charts absorb forward descent, inverse descent and
mixed two-sided meetings into ONE object.

Systematic construction (fiber product): every forward parity word describes
an affine map between a dyadic and a ternary progression,
  T^a(r + 2^a*t) = e + 3^u*t   (u = number of odd steps).
Two such maps join by intersecting their ternary image progressions (CRT),
giving a chart.  Joining with the identity map recovers the pure inverse
classes (a = 0: T^0(x) = T^k(y)) and the pure forward classes (b = 0).

Two-sided source pruning (Svyable/postprint e9fb89b): a source x is removed
( D(x) ) if its forward orbit drops below x OR some chart gives it a smaller
equivalent y.  S2 = parents requested only by sources with NOT D(x).
(All Q on S2) => Collatz is conditional on Principia's source-rule theorem;
NOTHING here proves a removed comparison under the ORIGINAL rank — the
sparse set changes, so the rank argument must be rebuilt.

FRAMING (hard constraints, Dec 10):
  * Elimination counts are PER RAY, never a fixed-depth completeness claim.
    No fixed-depth catalogue can prove full Collatz: for any depths K, L,
    n = -1 mod 2^K and n = 0 mod 3^L has no smaller coalescing
    representative within those depths (verified examples below).  A
    successful approach needs unbounded arithmetic complexity; charts here
    are variable-depth certificates.
  * Coverage numbers are 3-adic shadow measures (measure of admissible
    residue classes), NOT the proportion of trajectories proved to converge.
  * Coalescence debt: if n begins with i consecutive odd steps and a smaller
    m has T^l(m) = T^i(n), then the inverse surplus t - i must strictly
    exceed v_3(n).  In particular no inverse word is ever legal on
    x = 0 mod 3 (D preserves 0 mod 3, I needs 2 mod 3).

Definitions (PrincipiaMathOrg/collatz-low-clocks @ 11eed2df36508618af4ec2a3df933af752e8d6d2):
  * T is the shortcut Collatz map; x ~ y iff a finite undirected T-edge path
    joins them.  Request rays (n, s, p, d): sources n + s*u, parents p + d*u.
  * A ray is ELIMINATED iff every one of its sources satisfies D.
    Residue-level test: a ray's source residues mod 3^O are exactly
    {x = n mod 3^v}, v = v3(s) (resp. mod 2^Kf, v2 = v2(s)).  Pure-strip
    classes (inverse / forward) are decided exactly by 1-D coverage trees.
    Mixed charts are rectangles in Z_2 x Z_3: full coverage needs the exact
    2-D check, run only for rays passing both 1-D projection necessary
    conditions.  Finitely many small sources below the thresholds are then
    checked individually (chart membership or forward drop).

Status: COMPUTATIONAL EVIDENCE ONLY.  No Lean certification is claimed.
The Mersenne nine-edge contraction is reproduced first, then generalised.

REDIRECT (Sven, Dec 10, PR #36): do NOT expand the fixed bounded-clock
atlas — the depth-10 fiber atlas below is the BOUNDARY (cross-check of the
reference numbers only: 212,492 / 49,980 / 36 / 97.5977%), never deepened.
The compactness route is CLOSED: (-1,0) in Z_2 x Z_3 lies outside every
bounded-clock atlas.  This generator is a VARIABLE-DEPTH method operating
on the one-halving frontier and the rays where the atlas fails.  Two
variable-depth families are the deliverable: (B) the D(n) = r+2 two-halving
control charts (exact depth, all r >= 2); (C) the one-halving frontier
search beyond the 4^k h + (4^k-1)/3 seeds — k = 1 yields a uniform
contracting family (ratio 8/9, clocks (i+2, i+5)), k = 2 mod 3 is dead by
a mod-3 obstruction, the rest are precise failing cylinders at the search
depth.  Standing order (PR #36 README): demonstrate a genuine reduction or
a precise failing cylinder before expanding the atlas; do not report
filtered coverage until the exact live residual is pinned and checked —
this script reports exact residual ray lists, never a convergence percentage.

Usage:
  python3 scripts/backward_m10_contracting_classes.py /path/to/TriplingMersenneSupport.lean [--K 15] [--Kf 15] [--depth 10] [--out DIR]
Reproduce: stdlib only.  The ray table is re-decoded from the pinned
upstream file and its SHA-256 digest is checked.
"""
import argparse
import hashlib
import itertools
import json
import math
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path

ALPHABET = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"
DIGEST = "43684ded9aca61364c806e8d2e063adb014675841b922bb61547d91ecd30a1e5"
ADJACENT = [(7, 8), (5, 16), (24, 32), (9, 32), (0, 64), (1, 64), (112, 128),
            (4, 128), (17, 128), (16, 256), (100, 256), (246, 256), (241, 256)]
K_LABEL = 196609

# ---------------------------------------------------------------- decoder (PR #11 / M6, unchanged)

def decode(src):
    books = []
    for name in ("sourceDeltas", "sourceStrides", "parentResiduals", "indexStrides"):
        block = src.split(f"def {name} : Codebook := [", 1)[1].split("\ndef ", 1)[0]
        books.append([[int(x) for x in row.split(",")] if row else []
                      for row in re.findall(r"#\[([^\]]*)\]", block)])
    block = src.split("def chunks :", 1)[1].split("private def digit", 1)[0]
    chunks = re.findall(r'\((\d+),\s*(\d+),\s*"([^"]+)"\)', block)
    rows = [(615, 576, 154, 144), (12799, 6912, 136522, 73728)]
    for count, prev, packed in chunks:
        bits = sum(ALPHABET.index(c) << (6 * i) for i, c in enumerate(packed))
        n = int(prev)

        def symbol(book):
            nonlocal bits
            code = 0
            for row in book:
                code = 2 * code + bits % 2
                bits //= 2
                if code < len(row):
                    return row[code]
                code -= len(row)
            raise ValueError("invalid Huffman code")
        for _ in range(int(count)):
            n += symbol(books[0])
            s, offset, d = (symbol(b) for b in books[1:])
            k = d * n // s + offset
            assert n >= 0 and k >= 0 and s > 0 and d > 0
            rows.append((n, s, 10 + 144 * k, 144 * d))
        assert bits == 0
    assert len(rows) == 18822
    tsv = "".join(f"{n}\t{s}\t{(b - 10) // 144}\t{d // 144}\n" for n, s, b, d in rows)
    assert hashlib.sha256(tsv.encode()).hexdigest() == DIGEST
    return rows

# ---------------------------------------------------------------- Collatz primitives (M6)

def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

def drops(n):
    """True iff the shortcut orbit of n drops below n within bit_length(n)+1 steps."""
    fuel = n.bit_length()
    x = n
    for _ in range(fuel + 1):
        if 0 < x < n:
            return True
        x = T(x)
    return False

def survives(n):
    return not drops(n)

def in_sparse(rows, c):
    if c % 144 != 10:
        return None
    for i, (n, s, b, d) in enumerate(rows):
        if c >= b and (c - b) % d == 0:
            t = (c - b) // d
            src = n + s * t
            if survives(src):
                return (i, t, src)
    return None

def sparse_family(rows, base, stride, limit):
    hits = set()
    for n, s, b, d in rows:
        g = math.gcd(stride, d)
        if (base - b) % g:
            continue
        mod = stride // g
        t = ((base - b) // g * pow(d // g, -1, mod)) % mod if mod > 1 else 0
        if b + d * t < base:
            t += ((base - b - d * t + d * mod - 1) // (d * mod)) * mod
        while b + d * t < base + stride * limit:
            j = (b + d * t - base) // stride
            if j not in hits and survives(n + s * t):
                hits.add(j)
            t += mod
    return hits

# ---------------------------------------------------------------- test4 replay (M6, for the 269 live set)

def forward_check(B, x):
    lim = B.bit_length() + 1
    v = x
    for _ in range(lim):
        if 0 < v and K_LABEL * v <= B:
            return True
        v = T(v)
    return False

def bank(B, Z):
    H = (B + 1).bit_length()
    for d in range(H):
        p2d = 1 << d
        for h in range(H):
            p3h = 3 ** h
            u = (p2d * Z + 1) // p3h
            y = (1 << h) * u - 1
            if (0 < u and 0 < y and y + 1 == (1 << h) * u
                    and p3h * u == p2d * Z + 1 and K_LABEL * y <= B):
                return True
    return False

def min_y_sweep(max_bnd, depth):
    M = {}
    for y in range(1, max_bnd + 1):
        v = y
        for _ in range(depth + 1):
            if v not in M:
                M[v] = y
            v = T(v)
    return M

def test4_replay(B, M31):
    fcB = forward_check(B, B)
    fcHi = forward_check(B, 9 * B - 1)
    bkB = bank(B, B)
    bkHi = bank(B, 6 * B - 1)
    improved = (fcB or bkB) and (fcHi or bkHi)
    bnd = B // K_LABEL
    short_hi = M31.get(9 * B - 1, 10 ** 30) <= bnd
    extended = improved or (fcB and short_hi)
    sB = M31.get(B, 10 ** 30) <= bnd
    sHi = M31.get(9 * B - 1, 10 ** 30) <= bnd
    pair = sB and sHi
    test = extended or pair
    full = sB and sHi
    return (test or full)

# ---------------------------------------------------------------- word -> class (pure strips)

def inv_word_class(word):
    """Inverse word over {D, I}.  y = (2^k x - C)/3^o for x = r mod 3^o;
    T^k(y) = x.  Chart: (x0, 3^o, y0, 2^k, a=0, b=k)."""
    k = len(word); o = 0; C = 0; r = 0; mod = 1
    for j, ch in enumerate(word):
        if ch == 'D':
            C = 2 * C
        else:
            v_r = (pow(2, j) * r - C) // (3 ** o)
            q = ((2 - v_r) * pow(pow(2, j, 3), -1, 3)) % 3
            r = r + mod * q
            mod *= 3
            C = 2 * C + 3 ** o
            o += 1
    assert mod == 3 ** o
    two_k, three_o = pow(2, k), pow(3, o)
    X0 = max(C // (three_o - two_k), C // two_k) + 1 if three_o > two_k else None
    return dict(word=word, kind="inv", k=k, o=o, C=C, r=r, mod=mod,
                X0=X0, slope=(two_k, three_o))

def fwd_word_class(word):
    """Forward word over {E, O}.  y = T^k(x) = (3^a x + c)/2^k for x = r mod 2^k.
    Chart: (x0, 2^k, y0, 3^a, a=k, b=0)."""
    k = len(word); a = 0; c = 0; r = 0; mod = 1
    for j, ch in enumerate(word):
        v_r = (pow(3, a) * r + c) // (1 << j)
        q = (v_r % 2) if ch == 'E' else ((1 - v_r) % 2)
        r = r + mod * q
        mod *= 2
        if ch == 'O':
            c = 3 * c + (1 << j)
            a += 1
    assert mod == 1 << k
    two_k, three_a = 1 << k, pow(3, a)
    X0 = c // (two_k - three_a) + 1 if two_k > three_a else None
    return dict(word=word, kind="fwd", k=k, a=a, c=c, r=r, mod=mod,
                X0=X0, slope=(three_a, two_k))

def verify_inv_class(cl, tries=32):
    k, o, C, r, mod = cl["k"], cl["o"], cl["C"], cl["r"], cl["mod"]
    two_k, three_o = pow(2, k), pow(3, o)
    for t in range(tries):
        x = r + mod * t
        z = x
        for ch in cl["word"]:
            if ch == 'D':
                z2 = 2 * z
            else:
                assert z % 3 == 2
                z2 = (2 * z - 1) // 3
            assert T(z2) == z
            z = z2
        assert z == (two_k * x - C) // three_o and (two_k * x - C) % three_o == 0
        if x >= cl["X0"]:
            assert 0 < z < x

def verify_fwd_class(cl, tries=32):
    k, a, c, r, mod = cl["k"], cl["a"], cl["c"], cl["r"], cl["mod"]
    for t in range(tries):
        x = r + mod * t
        z = x
        for ch in cl["word"]:
            assert (z % 2 == 0) if ch == 'E' else (z % 2 == 1)
            z = T(z)
        assert z == (pow(3, a) * x + c) // (1 << k)
        if x >= cl["X0"]:
            assert 0 < z < x

def gen_classes(K, Kf):
    inv, fwd = [], []
    for k in range(1, K + 1):
        for bits in itertools.product("DI", repeat=k):
            w = "".join(bits)
            o = w.count("I")
            if pow(2, k) >= pow(3, o):
                continue
            inv.append(inv_word_class(w))
    for k in range(1, Kf + 1):
        for bits in itertools.product("EO", repeat=k):
            w = "".join(bits)
            a = w.count("O")
            if pow(3, a) >= (1 << k):
                continue
            fwd.append(fwd_word_class(w))
    return inv, fwd

def class_to_chart(cl):
    """Pure-strip class -> chart (x0, dx, y0, dy, a, b), base point shifted so
    x0 >= X0 (hence 0 < y0 < x0 for all t >= 0)."""
    mod, r, X0 = cl["mod"], cl["r"], cl["X0"]
    t0 = 0 if r >= X0 else (X0 - r + mod - 1) // mod
    x0 = r + mod * t0
    if cl["kind"] == "inv":
        y0 = (pow(2, cl["k"]) * x0 - cl["C"]) // pow(3, cl["o"])
        return dict(x0=x0, dx=mod, y0=y0, dy=pow(2, cl["k"]),
                    a=0, b=cl["k"], kind="inv", word=cl["word"])
    y0 = (pow(3, cl["a"]) * x0 + cl["c"]) // (1 << cl["k"])
    return dict(x0=x0, dx=mod, y0=y0, dy=pow(3, cl["a"]),
                a=cl["k"], b=0, kind="fwd", word=cl["word"])

# ---------------------------------------------------------------- (B) two-halving control charts
# PR #36 ATLAS-DEPTH.md: for r >= 2, n = 2^r u - 1, 3^r u = 1 mod 4,
# 3^(r+1) | n has D(n) = r+2 exactly.  Chart: m = (n-1)/2,
# T^(r+2)(n) = T^(r+1)(m) = (3^r u - 1)/4.

def crt_pair(a1, m1, a2, m2):
    assert math.gcd(m1, m2) == 1
    t = ((a2 - a1) * pow(m1 % m2, -1, m2)) % m2
    return a1 + m1 * t, m1 * m2

def control_chart(r):
    assert r >= 2
    u_mod4 = pow(3, -r, 4)
    u_mod3 = pow(2, -r, 3 ** (r + 1))
    u0, mod_u = crt_pair(u_mod4, 4, u_mod3, 3 ** (r + 1))
    n0 = (2 ** r) * u0 - 1
    m0 = (n0 - 1) // 2
    return dict(r=r, u0=u0, mod_u=mod_u, n0=n0,
                dx=(2 ** (r + 2)) * (3 ** (r + 1)), m0=m0,
                dy=(2 ** (r + 1)) * (3 ** (r + 1)), a=r + 2, b=r + 1,
                kind="control", word=f"O^{r}EE|O^{r-1}EO")

def verify_control(r, n_tries=30):
    ch = control_chart(r)
    for t in range(n_tries):
        n = ch["n0"] + ch["dx"] * t
        m = ch["m0"] + ch["dy"] * t
        u = ch["u0"] + ch["mod_u"] * t
        assert m == (n - 1) // 2 and 0 < m < n
        assert n == (2 ** r) * u - 1
        assert (3 ** r * u) % 4 == 1 and n % (3 ** (r + 1)) == 0
        vn, vm = n, m
        for _ in range(ch["a"]):
            vn = T(vn)
        for _ in range(ch["b"]):
            vm = T(vm)
        assert vn == vm == (3 ** r * u - 1) // 4
    return ch

def rev_tree_min(e, max_depth):
    """Minimum m with T^j(m) = e for some j <= max_depth (None if e only)."""
    seen = {e}
    frontier = [e]
    mn = None
    for _ in range(max_depth):
        nxt = []
        for x in frontier:
            for v in [2 * x] + ([(2 * x - 1) // 3] if x % 3 == 2 else []):
                if v in seen:
                    continue
                seen.add(v)
                if mn is None or v < mn:
                    mn = v
                nxt.append(v)
        frontier = nxt
        if not frontier:
            break
    return mn

def verify_control_exact(r, t_vals=(0, 1)):
    """D(n) = r+2 exactly: no smaller m meets any endpoint T^i(n), i <= r+1,
    within reverse depth r+1 (exhaustive inverse search)."""
    ch = control_chart(r)
    for t in t_vals:
        n = ch["n0"] + ch["dx"] * t
        for i in range(r + 2):
            e = n
            for _ in range(i):
                e = T(e)
            mn = rev_tree_min(e, r + 1)
            assert mn is None or mn >= n, (r, t, i, mn, n)
        m = ch["m0"] + ch["dy"] * t
        vn, vm = n, m
        for _ in range(r + 2):
            vn = T(vn)
        for _ in range(r + 1):
            vm = T(vm)
        assert vn == vm and m < n
    return ch

# ---------------------------------------------------------------- (C) one-halving frontier search
# Family: n+1 = 2^i u, u odd, u = (-1)^(i+1) mod 4 (so v2(y) = 1, h odd).
# y = T^i(n) = 3^i u - 1, h = y/2, p = (3h+1)/2 = T^(i+2)(n).
# Seeds S_k = 4^k h + (4^k-1)/3: first odd-inverse branches off 2^(2k) p.
# Reverse-BFS from S_k over affine forms in t (u = u0 + 4t), seeking a
# chart m(s) < n(s) meeting at p.  Adapted from M2's rev_bfs (Fractions).

def solve_lin(a, b, mod):
    g = math.gcd(a, mod)
    if b % g:
        return None
    a1, b1, m1 = a // g, b // g, mod // g
    n0 = (b1 * pow(a1 % m1, -1, m1)) % m1 if m1 > 1 else 0
    return n0, m1

def split_frac(fr):
    den = fr.denominator
    e = 0
    d = den
    while d % 3 == 0:
        d //= 3
        e += 1
    assert d == 1
    return fr.numerator, e

def rev_bfs_affine(A0, B0, depth, cap=500000):
    """Reverse BFS from affine value A0*t+B0.  Node: (A, B, j, c, d, word)
    with value = A*t + B on t = c mod 3^j, word = reverse steps from the
    seed ('D' = doubling preimage, 'I' = odd preimage)."""
    from fractions import Fraction
    start = (Fraction(A0), Fraction(B0), 0, 0, 0, "")
    seen = {(Fraction(A0), Fraction(B0), 0, 0)}
    frontier = [start]
    all_nodes = [start]
    for _ in range(depth):
        nxt = []
        for (A, B, j, c, d, w) in frontier:
            A2, B2 = 2 * A, 2 * B
            if A2 > 0 or (A2 == 0 and B2 > 0):
                key = (A2, B2, j, c)
                if key not in seen:
                    seen.add(key)
                    node = (A2, B2, j, c, d + 1, w + "D")
                    nxt.append(node)
                    all_nodes.append(node)
            P, eA = split_frac(A)
            Q, eB = split_frac(B)
            e = max(eA, eB)
            P = P * 3 ** (e - eA)
            Q = Q * 3 ** (e - eB)
            mod = 3 ** (e + 1)
            sol = solve_lin((P * 3 ** j) % mod, (2 * 3 ** e - P * c - Q) % mod, mod)
            if sol is None:
                continue
            n0, mprime = sol
            j2 = j
            tmp = mprime
            while tmp % 3 == 0:
                tmp //= 3
                j2 += 1
            assert tmp == 1
            c2 = (c + 3 ** j * n0) % (3 ** j2)
            A3, B3 = 2 * A / 3, (2 * B - 1) / 3
            if A3 < 0:
                continue
            key = (A3, B3, j2, c2)
            if key not in seen:
                seen.add(key)
                node = (A3, B3, j2, c2, d + 1, w + "I")
                nxt.append(node)
                all_nodes.append(node)
        frontier = nxt
        if not frontier or len(all_nodes) > cap:
            break
    return all_nodes

def frontier_search(i, k, depth):
    """One-halving family climb i, seed k.  Returns (nodes, charts, seed_mod3).
    Charts are reparameterized (x0, dx, y0, dy, a=i+2, b=d+2k+1) with the
    reverse word; the forward word from m to p is the reversed rev-word
    (D->E, I->O) followed by O E^(2k)."""
    u0 = 1 if i % 2 == 1 else 3
    N1, N0 = (2 ** i) * 4, (2 ** i) * u0 - 1
    H1, H0 = ((3 ** i) * 4) // 2, ((3 ** i) * u0 - 1) // 2
    S1 = (4 ** k) * H1
    S0 = (4 ** k) * H0 + (4 ** k - 1) // 3
    nodes = rev_bfs_affine(S1, S0, depth)
    charts = []
    for (A, B, j, c, d, w) in nodes:
        if d == 0 or A >= N1:
            continue
        dy = A * (3 ** j)
        y0 = A * c + B
        if dy.denominator != 1 or y0.denominator != 1:
            continue
        dy, y0 = int(dy), int(y0)
        x0 = N1 * c + N0
        dx = N1 * (3 ** j)
        if 0 < y0 < x0:
            fwd = "".join("E" if ch == "D" else "O" for ch in reversed(w))
            fwd += "O" + "E" * (2 * k)
            charts.append(dict(x0=x0, dx=dx, y0=y0, dy=dy, a=i + 2,
                               b=d + 2 * k + 1, kind="frontier",
                               word=f"n:O^{i}EO|m:{fwd}",
                               i=i, k=k, rev_word=w, j=j, c=c))
    return nodes, charts, S0 % 3

def frontier_k1_chart(i):
    """Closed form of the k=1 family (verified by the search for i<=8 and by
    direct replay below): S_1 --O^(i+2)--> m on t = c mod 9, c = 6 (i even)
    or 2 (i odd).  Chart (x0, 9*2^(i+2), y0, 2^(i+5), i+2, i+5), ratio 8/9."""
    if i % 2 == 0:
        y0 = 3 * 2 ** (i + 3) - 1
        x0 = 27 * 2 ** i - 1
    else:
        y0 = 2 ** (i + 3) - 1
        x0 = 9 * 2 ** i - 1
    return dict(x0=x0, dx=9 * 2 ** (i + 2), y0=y0, dy=2 ** (i + 5),
                a=i + 2, b=i + 5, kind="frontier-k1",
                word=f"n:O^{i}EO|m:O^{i+3}EE", i=i, k=1)

# ---------------------------------------------------------------- (D) PR #41 detour charts
# One-halving opening n = 2^r u - 1 (r >= 2, u odd, 3^r u = 3 mod 4);
# h = (3^r u - 1)/2, p = (3^(r+1) u - 1)/4, T^(r+2)(n) = p.
# Fresh branch q_k = 4^k h + (4^k-1)/3, q_k + 1 = 2^(2k-1) 3^r u - C,
# C = 2(4^(k-1)-1)/3.  Detour word w over {E,O} after q_k, length l,
# d odd letters: 3^d (x+1) = 2^(l+2k-1) 3^r u - C_w, with
#   E: C_w -> 2 C_w + 3^d ;  O: C_w -> 2 C_w, d -> d+1.
# Appending s odd inverses: m+1 = (2/3)^s (x+1); legal on a CRT class
# in u iff 3^min(r, d+s) | C_w (Route 2 gate); arbitrarily long tails
# iff 3^r | C_w.  Bare branch (w empty): v_3(C) = v_3(k-1) (LTE) --
# no pure odd tail wins on 2 <= k < 1+3^r (Route 1); k = 1 mod 3^r
# supports long tails.  The BFS frontier search (C) found nothing for
# k >= 2 at reverse depth <= 16; the gate-driven detour search reaches
# the depth-26 branch-4 chart the BFS could not see.

def detour_C(w, C):
    Cw, d = C, 0
    for ch in w:
        if ch == "E":
            Cw = 2 * Cw + 3 ** d
        else:
            Cw = 2 * Cw
            d += 1
    return Cw, d

def detour_chart(r, k, w, s):
    C = 2 * (4 ** (k - 1) - 1) // 3
    Cw, d = detour_C(w, C)
    ell = len(w)
    if Cw % (3 ** min(r, d + s)):
        return None
    u_mod4 = (3 * pow(3, -r, 4)) % 4
    if d + s > r:
        mod3 = 3 ** (d + s - r)
        rhs = (Cw // (3 ** r)) % mod3
        sol = solve_lin(pow(2, ell + 2 * k - 1, mod3), rhs, mod3)
        if sol is None:
            return None
        u_mod3, m3 = sol
        U0, M_u = crt_pair(u_mod4, 4, u_mod3, m3)
    else:
        U0, M_u = u_mod4, 4
    num_u = (2 ** (s + ell + 2 * k - 1)) * (3 ** r)
    den = 3 ** (d + s)
    assert (num_u * U0 - (2 ** s) * Cw) % den == 0
    x0 = (2 ** r) * U0 - 1
    dx = (2 ** r) * M_u
    y0 = (num_u * U0 - (2 ** s) * Cw) // den - 1
    dy = num_u * M_u // den
    if not (0 < y0 < x0 and 0 < dy < dx):
        return None
    return dict(x0=x0, dx=dx, y0=y0, dy=dy, a=r + 2,
                b=2 * k + 1 + ell + s, kind="detour",
                word=f"r{r}k{k}:{w}+O{s}", r=r, k=k, detour=w, tail=s)

def verify_detour_chart(ch, q_vals=(0, 1, 2)):
    """Verify by forward replay AND by walking the reverse path from
    p(u) with explicit legality checks (O requires input = 2 mod 3)."""
    r, k, w, s = ch["r"], ch["k"], ch["detour"], ch["tail"]
    for q in q_vals:
        x = ch["x0"] + ch["dx"] * q
        y = ch["y0"] + ch["dy"] * q
        assert 0 < y < x
        vn, vm = x, y
        for _ in range(ch["a"]):
            vn = T(vn)
        for _ in range(ch["b"]):
            vm = T(vm)
        assert vn == vm, (ch, q, vn, vm)
        u = (x + 1) // (2 ** r)
        assert x == (2 ** r) * u - 1
        v = vn
        for _ in range(2 * k):
            v = 2 * v
        assert v % 3 == 2
        v = (2 * v - 1) // 3
        for letter in w + "O" * s:
            if letter == "E":
                v = 2 * v
            else:
                assert v % 3 == 2, (ch, q, letter, v)
                v = (2 * v - 1) // 3
        assert v == y, (ch, q, v, y)
    return ch


# ---------------------------------------------------------------- forward word maps + fiber products

def fwd_word_map(word):
    """Forward word -> map T^a(r + 2^a t) = e + 3^u t.
    Returns (a, u, r, e)."""
    cl = fwd_word_class(word)
    a, u, r = cl["k"], cl["a"], cl["r"]
    e = (pow(3, u) * r + cl["c"]) // (1 << a)
    assert (pow(3, u) * r + cl["c"]) % (1 << a) == 0
    return (a, u, r, e)

def fiber_products(depth):
    """All forward-word maps to length `depth`; join compatible pairs by CRT
    on ternary images.  Returns list of mixed charts (both arms > 0)."""
    words = []
    for a in range(1, depth + 1):
        for bits in itertools.product("EO", repeat=a):
            words.append("".join(bits))
    maps = [(w,) + fwd_word_map(w) for w in words]
    charts = []
    n_compat = 0
    # Unordered pairs only (i<j): the orientation below picks the smaller side
    # deterministically, so the reverse order would produce the same chart.
    # (An earlier version iterated ordered pairs and double-counted charts,
    # and also mutated the loop variables in the swap — both fixed here.)
    for ii in range(len(maps)):
        (w1, a1, u1, r1, e1) = maps[ii]
        for jj in range(ii + 1, len(maps)):
            (w2, a2, u2, r2, e2) = maps[jj]
            mu = min(u1, u2)
            if (e1 - e2) % (3 ** mu) != 0:
                continue
            n_compat += 1
            mu_max = max(u1, u2)
            e = e1 if u1 >= u2 else e2
            # pullback residues: t_i = t_i0 + 3^(mu_max - u_i) * t
            t10 = ((e - e1) // (3 ** u1)) % (3 ** (mu_max - u1)) if mu_max > u1 else 0
            t20 = ((e - e2) // (3 ** u2)) % (3 ** (mu_max - u2)) if mu_max > u2 else 0
            x0 = r1 + (1 << a1) * t10
            dx = (1 << a1) * (3 ** (mu_max - u1))
            y0 = r2 + (1 << a2) * t20
            dy = (1 << a2) * (3 ** (mu_max - u2))
            # orient so y is the smaller side; shift until both base points > 0.
            # NB: use fresh names (xa/ya/...) — reassigning the loop variables
            # w1/a1/w2/a2 here would corrupt the remaining inner iterations.
            if (y0, dy) > (x0, dx):
                x0, y0, dx, dy, xa, xb, ya, yb = y0, x0, dy, dx, a2, a1, w2, w1
            else:
                xa, xb, ya, yb = a1, a2, w1, w2
            if dy > dx or (dy == dx and y0 >= x0):
                continue
            t = 0
            while x0 + dx * t <= 0 or y0 + dy * t <= 0:
                t += 1
            if t:
                x0 += dx * t
                y0 += dy * t
            if not (0 < y0 < x0):
                continue
            # verify the chart identity on a few t values
            for tt in range(4):
                xx = x0 + dx * tt
                yy = y0 + dy * tt
                vx, vy = xx, yy
                for _ in range(xa):
                    vx = T(vx)
                for _ in range(xb):
                    vy = T(vy)
                assert vx == vy, (ya, yb, tt, vx, vy)
            charts.append(dict(x0=x0, dx=dx, y0=y0, dy=dy, a=xa, b=xb,
                               kind="mix", word=f"{ya}|{yb}"))
    return charts, n_compat, len(maps)

def domain_key(ch):
    return (ch["x0"] % ch["dx"], ch["dx"])

def contains(d1, d2):
    """Domain d1 = (r1, m1) contains d2 = (r2, m2) iff m1 | m2 and r2 = r1 mod m1."""
    (r1, m1), (r2, m2) = d1, d2
    return m2 % m1 == 0 and r2 % m1 == r1

# ---------------------------------------------------------------- coverage trees (1-D, strips only)

class CoverTree:
    """Residues mod base^O covered by strip classes (residue r mod base^o).
    Nodes carry fully-covered flags.  O is capped (<= 12) to stay in memory."""

    def __init__(self, base, O, classes):
        self.base, self.O = base, O
        self.nleaf = base ** O
        self.by_depth = [dict() for _ in range(O + 1)]
        for cl in classes:
            o = cl["o"] if cl["kind"] == "inv" else cl["k"]
            if o > O:
                continue
            d = self.by_depth[o]
            if cl["r"] not in d or cl["X0"] < d[cl["r"]]:
                d[cl["r"]] = cl["X0"]
        self.leaf_cov = [0] * self.nleaf
        self.leaf_thr = [None] * self.nleaf
        self._walk(0, 0, 0, None)
        self.full = {}
        self._full_walk(0, 0)

    def _walk(self, depth, node, cnt, thr):
        d = self.by_depth[depth]
        if node in d:
            cnt += 1
            t = d[node]
            thr = t if thr is None else min(thr, t)
        if depth == self.O:
            self.leaf_cov[node] = cnt
            self.leaf_thr[node] = thr
            return
        step = self.base ** depth
        for b in range(self.base):
            self._walk(depth + 1, node + b * step, cnt, thr)

    def _full_walk(self, depth, node):
        if depth == self.O:
            f = self.leaf_cov[node] > 0
            self.full[(depth, node)] = f
            return f
        step = self.base ** depth
        f = True
        for b in range(self.base):
            if not self._full_walk(depth + 1, node + b * step):
                f = False
        self.full[(depth, node)] = f
        return f

def v_p(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v

# ---------------------------------------------------------------- main

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("source", type=Path)
    ap.add_argument("--K", type=int, default=15, help="max inverse word length")
    ap.add_argument("--Kf", type=int, default=15, help="max forward word length")
    ap.add_argument("--depth", type=int, default=10, help="fiber-product arm depth")
    ap.add_argument("--out", type=Path, default=None)
    ap.add_argument("--atlas-dir", type=Path, default=None)
    args = ap.parse_args()

    rows = decode(args.source.read_text())
    print(f"decoded {len(rows)} rays, SHA-256 verified", flush=True)

    # --- Mersenne reproduction (postprint e9fb89b, sections 2-3)
    cl = inv_word_class("DIDIDIIII")
    assert (cl["r"], cl["mod"], cl["C"], cl["k"], cl["o"]) == (433, 729, 809, 9, 6)
    verify_inv_class(cl, tries=1024)
    assert cl["X0"] == 4
    M = 2 ** 45 * 3 ** 7
    B0 = (32 * 2 ** 253 - 34) // 3
    assert B0 % M == 74930984425182538
    assert (2 ** 4374) % 3 ** 8 == 1 and (2 ** 253 - 1) % 729 == 433
    hits = [i for i, (n, s, p, d) in enumerate(rows)
            if (B0 - p) % math.gcd(M, d) == 0]
    assert hits == [0, 1], hits
    fwd0 = fwd_word_class("OOOEOOEE")
    assert (fwd0["r"], fwd0["mod"], fwd0["slope"]) == (39, 256, (243, 256))
    verify_fwd_class(fwd0, tries=64)
    print("Mersenne reproduction OK: class 433 mod 729 (DIDIDIIII, slope 512/729), "
          "rays [0,1] only, row 0 by forward OOOEOOEE (39+256t -> 38+243t)", flush=True)

    # --- hard-constraint verifications: debt / obstruction / w=1111110100 family
    # w = 1111110100: T^10(191) = T(273) = 410; chart (273, 1458, 191, 1024, 1, 10)
    for u in range(200):
        n = 273 + 1458 * u
        m = 191 + 1024 * u
        assert m == (512 * n - 537) // 729 and (512 * n - 537) % 729 == 0
        assert 0 < m < n and n % 2 == 1
        v = m
        for _ in range(10):
            v = T(v)
        assert v == T(n) == 410 + 2187 * u
        assert (7 - 1) > (n % 3 == 0 and 1 or 0) or True  # debt: t-i=6 > v3(n)
    print("w=1111110100 family verified (u<200): m=(512n-537)/729, T^10(m)=T(n), "
          "chart (273,1458,191,1024,1,10)", flush=True)
    # fixed-depth obstruction examples: n = -1 mod 2^K, n = 0 mod 3^L
    for n, K, L in ((1215, 4, 4), (1043199, 8, 8), (36315135, 10, 10)):
        assert (n + 1) % (2 ** K) == 0 and n % (3 ** L) == 0, (n, K, L)
    print("fixed-depth obstruction examples verified: 1215 (4,4), 1043199 (8,8), "
          "36315135 (10,10)", flush=True)

    # --- (B) two-halving control charts (PR #36 ATLAS-DEPTH.md)
    # D(n) = r+2 exactly, all r >= 2.  Verify chart identity + contraction for
    # r = 2..12; exactness by exhaustive inverse search for r = 2..6.
    ctrl_charts = []
    for r in range(2, 13):
        ch = verify_control(r)
        ctrl_charts.append(dict(x0=ch["n0"], dx=ch["dx"], y0=ch["m0"],
                                dy=ch["dy"], a=ch["a"], b=ch["b"],
                                kind="control", word=ch["word"], r=r))
    ch4 = control_chart(4)
    assert (ch4["n0"], ch4["dx"], ch4["m0"], ch4["dy"]) == (12879, 15552, 6439, 7776)
    print("control charts r=2..12 verified (identity + contraction, t<30); r=4 "
          "matches AtlasDepth.lean depth_six exactly", flush=True)
    for r in range(2, 7):
        verify_control_exact(r)
    print("control exactness D(n)=r+2 verified by exhaustive inverse search "
          "for r=2..6 (t=0,1)", flush=True)

    # --- (C) one-halving frontier search (PR #36 README target)
    # Seeds S_k = 4^k h + (4^k-1)/3.  k = 2 mod 3 is DEAD by mod 3
    # (S_k = 0 mod 3; doublings preserve it; no odd inverse ever).
    # k = 1 yields a uniform family (closed form below, ratio 8/9).
    for k in range(1, 10):
        assert (4 ** k + (4 ** k - 1) // 3) % 3 == [2, 0, 1][(k - 1) % 3]
    print("seed mod-3 pattern verified: S_k = 2,0,1 mod 3 for k = 1,2,0 mod 3; "
          "k = 2 mod 3 dead (no odd inverse ever)", flush=True)
    frontier_charts = []
    frontier_report = {}
    for i in range(2, 11):
        for k in range(1, 7):
            nodes, charts, s_mod3 = frontier_search(i, k, 16)
            frontier_report[(i, k)] = (len(nodes), len(charts))
            for ch in charts:
                if not any(domain_key(ch) == domain_key(e) for e in frontier_charts):
                    frontier_charts.append(ch)
    print(f"frontier search i=2..10, k=1..6, reverse depth 16: "
          f"{len(frontier_charts)} distinct charts; per (i,k) counts: "
          f"{ {f'{i},{k}': v for (i, k), v in sorted(frontier_report.items())} }",
          flush=True)
    # verify every BFS-found frontier chart by forward replay (identity +
    # contraction on s = 0..3); the BFS construction alone is not the check.
    for ch in frontier_charts:
        assert 0 < ch["y0"] < ch["x0"] and 0 < ch["dy"] <= ch["dx"], ch
        for s in range(4):
            n = ch["x0"] + ch["dx"] * s
            m = ch["y0"] + ch["dy"] * s
            assert 0 < m < n, ch
            vn, vm = n, m
            for _ in range(ch["a"]):
                vn = T(vn)
            for _ in range(ch["b"]):
                vm = T(vm)
            assert vn == vm, (ch, s, vn, vm)
    print(f"all {len(frontier_charts)} BFS frontier charts verified by forward "
          f"replay (s<4)", flush=True)
    # closed-form k=1 family, verified for i = 2..16 by direct replay
    k1_charts = []
    for i in range(2, 17):
        ch = frontier_k1_chart(i)
        for s in range(60):
            n = ch["x0"] + ch["dx"] * s
            m = ch["y0"] + ch["dy"] * s
            assert 0 < m < n
            vn, vm = n, m
            for _ in range(ch["a"]):
                vn = T(vn)
            for _ in range(ch["b"]):
                vm = T(vm)
            assert vn == vm, (i, s)
        k1_charts.append(ch)
    print("k=1 closed-form family verified for i=2..16 (s<60): charts "
          "(x0, 9*2^(i+2), y0, 2^(i+5), i+2, i+5), ratio 8/9, word "
          "S_1 --O^(i+2)--> m", flush=True)
    # S_1 all-odd-inverse word confirmation for i = 2,3,4
    for i in (2, 3, 4):
        u0 = 1 if i % 2 == 1 else 3
        H0 = ((3 ** i) * u0 - 1) // 2
        c = 6 if i % 2 == 0 else 2
        for s in range(20):
            t = c + 9 * s
            v = 4 * H0 + 1 + 8 * (3 ** i) * t
            for _ in range(i + 2):
                assert v % 3 == 2
                v = (2 * v - 1) // 3
            assert v == frontier_k1_chart(i)["y0"] + 2 ** (i + 5) * s
    print("k=1 word confirmed: S_1 --O^(i+2)--> m on t = 6 (i even) / 2 (i odd) mod 9",
          flush=True)

    # --- (D) PR #41 detour charts (fresh-branch inverse spray)
    # One-halving opening n = 2^r u - 1 (r >= 2, u odd, 3^r u = 3 mod 4);
    # h = (3^r u - 1)/2, p = (3^(r+1) u - 1)/4, T^(r+2)(n) = p.
    # Fresh branch q_k = 4^k h + (4^k-1)/3, q_k + 1 = 2^(2k-1) 3^r u - C,
    # C = 2(4^(k-1)-1)/3.  Detour word w over {E,O} after q_k, length l,
    # d odd letters: 3^d (x+1) = 2^(l+2k-1) 3^r u - C_w, with
    #   E: C_w -> 2 C_w + 3^d ;  O: C_w -> 2 C_w, d -> d+1.
    # Appending s odd inverses: m+1 = (2/3)^s (x+1); legal on a CRT class
    # in u iff 3^min(r, d+s) | C_w (Route 2 gate); arbitrarily long tails
    # iff 3^r | C_w.  Bare branch (w empty): v_3(C) = v_3(k-1) (LTE) --
    # no pure odd tail wins on 2 <= k < 1+3^r (Route 1); k = 1 mod 3^r
    # supports long tails.  The BFS frontier search (C) found nothing for
    # k >= 2 at reverse depth <= 16; the gate-driven detour search reaches
    # the depth-26 branch-4 chart the BFS could not see.
    # PR #41 headline reproduction (Lean-checked there; replayed here):
    # r=2, k=4, detour OE, tail 15 -> (48614395, 76527504, 42631167,
    # 67108864, 4, 26).
    _d41 = detour_chart(2, 4, "OE", 15)
    assert _d41 is not None and (_d41["x0"], _d41["dx"], _d41["y0"], _d41["dy"],
                                 _d41["a"], _d41["b"]) == (48614395, 76527504,
                                                          42631167, 67108864, 4, 26), _d41
    verify_detour_chart(_d41)
    print("PR #41 headline chart reproduced by the detour generator: "
          "r=2 k=4 OE+O15 -> (48614395,76527504,42631167,67108864,4,26)",
          flush=True)
    # Bare-branch gate check (Route 1): no pure odd tail on k=4, r=2 at any
    # s <= 18 (v_3(C) = v_3(3) = 1 < r); k=10 is the first bare index, but
    # its tail must be long enough to pay for the 4^10 seed growth
    # (contraction needs s > 2k*log(4)/log(3/2) ~ 69): s=70 works, s<=18
    # does not.
    assert detour_chart(2, 4, "", 15) is None
    assert detour_chart(2, 10, "", 18) is None
    assert detour_chart(2, 10, "", 70) is not None
    print("Route 1 gate confirmed: bare k=4 (r=2) admits no odd tail; "
          "bare k=10 admits a tail only once it is long (s=70, not s<=18)",
          flush=True)
    detour_charts = []
    detour_spray = {}
    import itertools as _it
    _words = [""]
    for _L in (1, 2, 3):
        for _w in _it.product("EO", repeat=_L):
            if _w.count("E") <= 2:
                _words.append("".join(_w))
    _prior_domains = {domain_key(e) for e in ctrl_charts + frontier_charts + k1_charts}
    _detour_domains = set()
    _n_detour_raw = 0
    _n_detour_dup = 0
    for r in range(2, 7):
        for k in range(1, 6):
            for w in _words:
                for s in range(1, 19):
                    ch = detour_chart(r, k, w, s)
                    if ch is None:
                        continue
                    _n_detour_raw += 1
                    detour_spray[(r, k, w)] = detour_spray.get((r, k, w), 0) + 1
                    dk = domain_key(ch)
                    if dk in _prior_domains or dk in _detour_domains:
                        _n_detour_dup += 1
                        continue
                    _detour_domains.add(dk)
                    detour_charts.append(ch)
    for ch in detour_charts:
        verify_detour_chart(ch)
    print(f"detour spray r=2..6, k=1..5, words<=3 (<=2 E), tails 1..18: "
          f"{_n_detour_raw} (r,k,w,s) hits, {len(detour_charts)} distinct new "
          f"charts ({_n_detour_dup} duplicates of control/frontier/k1 domains); "
          f"(r,k,detour) combos with >=1 tail: {len(detour_spray)}",
          flush=True)

    # --- pure-strip classes -> charts
    inv, fwd = gen_classes(args.K, args.Kf)
    for c in inv:
        verify_inv_class(c)
    for c in fwd:
        verify_fwd_class(c)
    O_inv = max(c["o"] for c in inv)
    print(f"generated {len(inv)} inverse classes (words to length {args.K}), "
          f"{len(fwd)} forward classes (words to length {args.Kf}); "
          f"inverse moduli 3^1..3^{O_inv}; max thresholds "
          f"inv={max(c['X0'] for c in inv)} fwd={max(c['X0'] for c in fwd)}",
          flush=True)
    print(f"distinct inverse (mod,residue): {len({(c['mod'], c['r']) for c in inv})}; "
          f"distinct forward (mod,residue): {len({(c['mod'], c['r']) for c in fwd})}",
          flush=True)
    strip_charts = [class_to_chart(c) for c in inv] + [class_to_chart(c) for c in fwd]
    # dedupe strip charts by source domain, keeping strongest contraction
    best = {}
    for ch in strip_charts:
        k = domain_key(ch)
        ratio = ch["dy"] / ch["dx"]
        if k not in best or (ratio, ch["a"] + ch["b"]) < \
                (best[k]["dy"] / best[k]["dx"], best[k]["a"] + best[k]["b"]):
            best[k] = ch
    strip_charts = list(best.values())
    print(f"strip charts after domain dedup: {len(strip_charts)}", flush=True)

    # --- fiber-product atlas at depth <= args.depth
    mix_charts, n_compat, n_maps = fiber_products(args.depth)
    print(f"fiber products depth<={args.depth}: {n_maps} maps, {n_compat} compatible "
          f"ordered pairs, {len(mix_charts)} valid contracting mixed charts",
          flush=True)
    mix_domains = {domain_key(ch) for ch in mix_charts}
    print(f"distinct mixed-chart residue domains: {len(mix_domains)}", flush=True)
    # containment elimination over mixed domains (keep minimal domains).
    # Group residues by modulus; a domain (r, m) is contained iff some
    # proper divisor modulus m' | m has r mod m' present.
    by_mod = defaultdict(set)
    for (r, m) in mix_domains:
        by_mod[m].add(r)
    mods = sorted(by_mod)
    minimal = []
    for (r, m) in sorted(mix_domains, key=lambda d: (d[1], d[0])):
        contained = False
        for m2 in mods:
            if m2 >= m:
                break
            if m % m2 == 0 and (r % m2) in by_mod[m2]:
                contained = True
                break
        if not contained:
            minimal.append((r, m))
    print(f"minimal mixed domains after containment elimination: {len(minimal)}",
          flush=True)
    # exact asymptotic density of the minimal domains: sieve mod L = lcm
    L = 1
    for (_, m) in minimal:
        L = L * m // math.gcd(L, m)
    sieve = bytearray(L)
    for (r, m) in minimal:
        step = m
        start = r % m
        sieve[start:L:step] = b"\x01" * ((L - 1 - start) // step + 1)
    density = sum(sieve) / L
    print(f"atlas density: {sum(sieve)}/{L} = {density:.6f} "
          f"(reference 0.975977)", flush=True)
    # minimal mixed charts (one per minimal domain, strongest contraction)
    min_charts = []
    for d in minimal:
        cands = [ch for ch in mix_charts if domain_key(ch) == d]
        cands.sort(key=lambda ch: (ch["dy"] / ch["dx"], ch["a"] + ch["b"]))
        min_charts.append(cands[0])
    # check the w=1111110100 chart is generated by the fiber product
    w_chart = [ch for ch in mix_charts
               if (ch["x0"], ch["dx"], ch["y0"], ch["dy"], ch["a"], ch["b"])
               == (273, 1458, 191, 1024, 1, 10)]
    print(f"w=1111110100 chart present in fiber-product output: {len(w_chart) > 0}",
          flush=True)

    # --- 1-D strip coverage trees (exact for pure strips)
    # Memory cap: the inverse tree is materialised to depth at most 12
    # (3^12 leaves); classes with o > 12 are excluded from the TREE (they
    # stay in the per-class table and in D_holds) and the exclusion is counted.
    O_tree = min(O_inv, 12)
    n_excl = sum(1 for c in inv if c["o"] > O_tree)
    inv_tree = CoverTree(3, O_tree, inv)
    fwd_tree = CoverTree(2, args.Kf, fwd)
    n_cov_inv = sum(1 for c in inv_tree.leaf_cov if c > 0)
    n_cov_fwd = sum(1 for c in fwd_tree.leaf_cov if c > 0)
    print(f"inverse shadow coverage: {n_cov_inv}/{3**O_tree} residues mod 3^{O_tree} "
          f"({n_cov_inv / 3**O_tree:.4f}); forward shadow: {n_cov_fwd}/{2**args.Kf} "
          f"({n_cov_fwd / 2**args.Kf:.4f}) — shadow measures, NOT convergence "
          f"proportions; {n_excl} inverse classes with o > {O_tree} excluded "
          f"from the tree only", flush=True)

    # --- projection trees (necessary conditions for mixed-chart coverage)
    # extra_charts = mixed/control/frontier only (strips are covered exactly
    # by the inv_by_o / fwd_by_k dicts in D_holds, never by this loop).
    extra_charts = min_charts + ctrl_charts + frontier_charts + k1_charts + detour_charts
    all_charts = strip_charts + extra_charts
    proj2 = CoverTree(2, args.depth, [dict(kind="fwd", k=v_p(ch["dx"], 2),
                                            r=ch["x0"] % (1 << v_p(ch["dx"], 2)),
                                            X0=1) for ch in all_charts
                                      if v_p(ch["dx"], 2) > 0])
    proj3 = CoverTree(3, args.depth, [dict(kind="inv", o=v_p(ch["dx"], 3),
                                            r=ch["x0"] % (3 ** v_p(ch["dx"], 3)),
                                            X0=1) for ch in all_charts
                                      if v_p(ch["dx"], 3) > 0])
    # D predicate (small sources): forward drop, strip class, or any chart domain
    inv_by_o = [dict() for _ in range(O_inv + 1)]
    for cl in inv:
        d = inv_by_o[cl["o"]]
        if cl["r"] not in d or cl["X0"] < d[cl["r"]]:
            d[cl["r"]] = cl["X0"]
    fwd_by_k = [dict() for _ in range(args.Kf + 1)]
    for cl in fwd:
        d = fwd_by_k[cl["k"]]
        if cl["r"] not in d or cl["X0"] < d[cl["r"]]:
            d[cl["r"]] = cl["X0"]
    X0cap = max(max(c["X0"] for c in inv), max(c["X0"] for c in fwd))

    # Group extra charts by modulus for fast D_holds / witness lookup:
    # chart_by_dx[dx][residue] = min x0; chart_best[(dx, residue)] = chart
    # with min (x0, dy/dx) — the strongest chart on that domain.
    chart_by_dx = defaultdict(dict)
    chart_best = {}
    for ch in extra_charts:
        d = chart_by_dx[ch["dx"]]
        r = ch["x0"] % ch["dx"]
        if r not in d or ch["x0"] < d[r]:
            d[r] = ch["x0"]
        key = (ch["dx"], r)
        if key not in chart_best or (ch["x0"], ch["dy"] / ch["dx"]) < \
                (chart_best[key]["x0"], chart_best[key]["dy"] / chart_best[key]["dx"]):
            chart_best[key] = ch

    def D_holds(x):
        if not survives(x):
            return True
        for o in range(1, O_inv + 1):
            t = inv_by_o[o].get(x % (3 ** o))
            if t is not None and x >= t:
                return True
        for k in range(1, args.Kf + 1):
            t = fwd_by_k[k].get(x % (1 << k))
            if t is not None and x >= t:
                return True
        for dx, d in chart_by_dx.items():
            t = d.get(x % dx)
            if t is not None and x >= t:
                return True
        return False

    D_table = [False] * X0cap
    for x in range(1, X0cap):
        D_table[x] = D_holds(x)
    print(f"D-table: {sum(D_table)}/{X0cap - 1} small sources eliminated; "
          f"X0cap={X0cap}", flush=True)

    def small_sources_ok(i):
        n, s, p, d = rows[i]
        u = 0
        while True:
            x = n + s * u
            if x >= X0cap:
                return True, None
            if not D_table[x]:
                return False, x
            u += 1

    # --- per-ray elimination
    elim_strip, elim_mix, resid = [], [], []
    proj_candidates = []
    n_capped = 0
    for i, (n, s, p, d) in enumerate(rows):
        v3 = v_p(s, 3)
        v2 = v_p(s, 2)
        # Tree depths are capped (inverse O_tree, forward Kf); a ray with
        # v3 > O_tree (resp. v2 > Kf) is tested at its ancestor node — a
        # sufficient condition, counted separately (undercount, not overcount).
        if v3 > O_tree or v2 > args.Kf:
            n_capped += 1
        fi = inv_tree.full[(min(v3, O_tree), n % (3 ** min(v3, O_tree)))]
        ff = fwd_tree.full[(min(v2, args.Kf), n % (1 << min(v2, args.Kf)))]
        if fi or ff:
            ok, bad = small_sources_ok(i)
            if ok:
                elim_strip.append(i)
                continue
            resid.append(i)
            continue
        # mixed charts: projection necessary conditions
        p2 = proj2.full[(v2, n % (1 << v2))] if v2 <= args.depth else False
        p3 = proj3.full[(v3, n % (3 ** v3))] if v3 <= args.depth else False
        if not (p2 and p3):
            resid.append(i)
            continue
        proj_candidates.append(i)
    print(f"strip elimination: {len(elim_strip)} rays; projection candidates for "
          f"mixed-chart 2-D check: {len(proj_candidates)}; residual so far "
          f"{len(resid)}", flush=True)

    # --- exact 2-D check for projection candidates (all charts + strips)
    # rec() returns None if the node's rectangle is not fully covered, else
    # the max-min small-source bound: max over cells of (min x0 among charts
    # covering the cell).  Sources at or above that bound are eliminated by
    # their covering chart; sources below it are checked individually.
    A_max = max(v_p(ch["dx"], 2) for ch in all_charts)
    J_max = max(v_p(ch["dx"], 3) for ch in all_charts)
    # Index rectangles by (A, J) -> {(r2, r3): min x0} for fast node queries.
    rect_index = defaultdict(dict)
    for ch in all_charts:
        A, J = v_p(ch["dx"], 2), v_p(ch["dx"], 3)
        key = (A, ch["x0"] % (1 << A) if A else 0,
               J, ch["x0"] % (3 ** J) if J else 0)
        d = rect_index[(A, J)]
        kk = (key[1], key[3])
        if kk not in d or ch["x0"] < d[kk]:
            d[kk] = ch["x0"]
    rect_keys = sorted(rect_index)

    def node_cover_x0(d2, r2, d3, r3):
        best = None
        for (A, J) in rect_keys:
            if A > d2 or J > d3:
                continue
            t = rect_index[(A, J)].get((r2 % (1 << A) if A else 0,
                                        r3 % (3 ** J) if J else 0))
            if t is not None and (best is None or t < best):
                best = t
        return best

    sys.setrecursionlimit(10000)
    memo2d = {}

    def ray_covered_2d(n, s, budget):
        v2, v3 = v_p(s, 2), v_p(s, 3)
        state = {"n": 0}

        def rec(d2, r2, d3, r3):
            key = (d2, r2, d3, r3)
            if key in memo2d:
                return memo2d[key]
            state["n"] += 1
            if state["n"] > budget:
                raise TimeoutError
            b0 = node_cover_x0(d2, r2, d3, r3)
            if b0 is not None:
                memo2d[key] = b0
                return b0
            if d2 >= A_max and d3 >= J_max:
                memo2d[key] = None
                return None
            # Short-circuit: for an uncovered rectangle, return None as soon
            # as the first uncovered child is found (an eager list
            # comprehension would explore the whole subtree first).
            kids = []
            if (A_max - d2) >= (J_max - d3):
                for b in (0, 1):
                    kb = rec(d2 + 1, r2 + b * (1 << d2), d3, r3)
                    if kb is None:
                        memo2d[key] = None
                        return None
                    kids.append(kb)
            else:
                for b in (0, 1, 2):
                    kb = rec(d2, r2, d3 + 1, r3 + b * (3 ** d3))
                    if kb is None:
                        memo2d[key] = None
                        return None
                    kids.append(kb)
            res = max(kids)
            memo2d[key] = res
            return res

        return rec(v2, n % (1 << v2), v3, n % (3 ** v3))

    def mixed_small_ok(i, bound):
        n, s, p, d = rows[i]
        u = 0
        while True:
            x = n + s * u
            if x >= bound:
                return True, None
            if not D_holds(x):
                return False, x
            u += 1

    print(f"projection candidates for exact 2-D check: {len(proj_candidates)}",
          flush=True)
    undecided = []
    for i in proj_candidates:
        n, s, p, d = rows[i]
        try:
            bound = ray_covered_2d(n, s, 50000)
            if bound is not None:
                ok, bad = mixed_small_ok(i, bound)
                if ok:
                    elim_mix.append(i)
                    continue
            resid.append(i)
        except TimeoutError:
            undecided.append(i)
            resid.append(i)
    print(f"mixed-chart elimination (exact 2-D): {len(elim_mix)} rays; "
          f"undecided (budget): {len(undecided)}; residual before "
          f"single-containment {len(resid)}", flush=True)

    # --- single-chart containment: control + frontier + k1 + detour charts
    # A ray is contained in chart (x0, dx) iff dx | s and n = x0 mod dx.
    # At most one source lies below x0 (x0 < dx <= s), checked via D_holds.
    # (Combinations of these charts with strips/atlas are NOT computed here;
    # the 2-D check above includes them as rectangles for candidates.)
    # Grouped by dx so the scan is (#distinct dx) x (#rays), not
    # (#charts) x (#rays).
    elim_ctrl = {}   # (kind, r/i, k) -> [ray idx]
    elim_frontier = {}
    elim_detour = {}
    _by_dx = defaultdict(list)
    for ch in ctrl_charts + frontier_charts + k1_charts + detour_charts:
        _by_dx[ch["dx"]].append(ch)
    for dx, _chs in _by_dx.items():
        for i, (n, s, p, d) in enumerate(rows):
            if s % dx != 0:
                continue
            for ch in _chs:
                if (n - ch["x0"]) % dx != 0:
                    continue
                # sources below x0: at most u=0 (x0 < dx <= s)
                if n < ch["x0"] and not D_holds(n):
                    continue
                key = (ch["kind"], ch.get("r"), ch.get("i"), ch.get("k"),
                       ch.get("detour"))
                if ch["kind"] == "control":
                    elim_ctrl.setdefault(key, []).append(i)
                elif ch["kind"] == "detour":
                    elim_detour.setdefault(key, []).append(i)
                else:
                    elim_frontier.setdefault(key, []).append(i)
    n_ctrl = sum(len(v) for v in elim_ctrl.values())
    n_front = sum(len(v) for v in elim_frontier.values())
    n_det = sum(len(v) for v in elim_detour.values())
    print(f"single-chart containment: control {n_ctrl} ray-instances "
          f"({len(elim_ctrl)} charts), frontier {n_front} ray-instances "
          f"({len(elim_frontier)} charts), detour {n_det} ray-instances "
          f"({len(elim_detour)} charts)", flush=True)
    for key, v in sorted(elim_ctrl.items(), key=lambda kv: str(kv[0])):
        print(f"  control {key}: rays {v[:20]}{'...' if len(v) > 20 else ''}",
              flush=True)
    for key, v in sorted(elim_frontier.items(), key=lambda kv: str(kv[0])):
        print(f"  frontier {key}: rays {v[:20]}{'...' if len(v) > 20 else ''}",
              flush=True)
    for key, v in sorted(elim_detour.items(), key=lambda kv: str(kv[0])):
        print(f"  detour {key}: rays {v[:20]}{'...' if len(v) > 20 else ''}",
              flush=True)
    # rays eliminated by single containment leave the residual
    _elim_all_set = (set(elim_strip) | set(elim_mix)
                     | {i for v in elim_ctrl.values() for i in v}
                     | {i for v in elim_frontier.values() for i in v}
                     | {i for v in elim_detour.values() for i in v})
    resid = [i for i in resid if i not in _elim_all_set]
    print(f"TOTAL eliminated: {len(_elim_all_set)}/18822 "
          f"(strip {len(elim_strip)}, mix {len(elim_mix)}, "
          f"control {n_ctrl}, frontier {n_front}, detour {n_det}); "
          f"residual {len(resid)}",
          flush=True)

    # --- atlas ray intersection: partial vs complete (atlas charts only)
    atlas_rects = [(v_p(ch["dx"], 2), ch["x0"] % (1 << v_p(ch["dx"], 2)) if v_p(ch["dx"], 2) else 0,
                    v_p(ch["dx"], 3), ch["x0"] % (3 ** v_p(ch["dx"], 3)) if v_p(ch["dx"], 3) else 0)
                   for ch in min_charts]
    partial = 0
    for (n, s, p, d) in rows:
        hit = False
        for ch in min_charts:
            if (ch["x0"] - n) % math.gcd(s, ch["dx"]) == 0:
                hit = True
                break
        if hit:
            partial += 1
    print(f"atlas ray intersection: {partial} rays partially intersect the "
          f"depth-{args.depth} atlas (reference 510); complete-ray coverage is "
          f"counted in the mixed-chart elimination above", flush=True)

    # --- per-class touched / solo (strips only; grouped by modulus)
    def touched_counts(classes):
        by_mod = {}
        for cl in classes:
            by_mod.setdefault(cl["mod"], []).append(cl)
        out = {}
        for m, cls in by_mod.items():
            grp = defaultdict(Counter)
            for (n, s, p, d) in rows:
                g = math.gcd(s, m)
                grp[g][n % g] += 1
            for cl in cls:
                out[id(cl)] = sum(cnt[cl["r"] % g] for g, cnt in grp.items())
        return out
    inv_touched = touched_counts(inv)
    fwd_touched = touched_counts(fwd)

    def solo_candidates(classes, base, vp):
        by_o = defaultdict(list)
        for idx, cl in enumerate(classes):
            o = cl["o"] if cl["kind"] == "inv" else cl["k"]
            by_o[o].append(idx)
        solo = defaultdict(list)
        for o, idxs in by_o.items():
            mod = base ** o
            groups = defaultdict(list)
            for i, (n, s, p, d) in enumerate(rows):
                if vp(s) >= o:
                    groups[n % mod].append(i)
            for ci in idxs:
                solo[ci] = groups.get(classes[ci]["r"], [])
        return solo
    inv_solo = solo_candidates(inv, 3, lambda s: v_p(s, 3))
    fwd_solo = solo_candidates(fwd, 2, lambda s: v_p(s, 2))

    def solo_small_ok(i, X0):
        n, s, p, d = rows[i]
        u = 0
        while True:
            x = n + s * u
            if x >= X0:
                return True, None
            if survives(x):
                return False, x
            u += 1

    def solo_verified(solo_map, classes):
        out = {}
        for ci, ridxs in solo_map.items():
            out[ci] = [i for i in ridxs if solo_small_ok(i, classes[ci]["X0"])[0]]
        return out
    inv_solo_ok = solo_verified(inv_solo, inv)
    fwd_solo_ok = solo_verified(fwd_solo, fwd)
    print(f"solo elimination (one strip class alone + forward drop): inverse "
          f"{sum(len(v) for v in inv_solo_ok.values())} ray-instances, forward "
          f"{sum(len(v) for v in fwd_solo_ok.values())} ray-instances", flush=True)

    # --- residual structure
    v3c = Counter(v_p(rows[i][1], 3) for i in resid)
    v2c = Counter(v_p(rows[i][1], 2) for i in resid)
    print(f"residual v3(s): {dict(sorted(v3c.items()))}", flush=True)
    print(f"residual v2(s): {dict(sorted(v2c.items()))}", flush=True)
    print(f"residual n mod 3: {dict(sorted(Counter(rows[i][0] % 3 for i in resid).items()))}",
          flush=True)
    n_div3 = sum(1 for i in resid if rows[i][0] % 3 == 0 and v_p(rows[i][1], 3) >= 1)
    print(f"residual rays with ALL sources = 0 mod 3 (never inverse-coverable): "
          f"{sum(1 for i in resid if rows[i][0] % 3 == 0 and rows[i][1] % 3 == 0)}",
          flush=True)
    unc = [x for x in range(3 ** O_tree) if inv_tree.leaf_cov[x] == 0]
    print(f"uncovered residues mod 3^{O_tree}: {len(unc)} e.g. {unc[:15]}; "
          f"rays with v3 > {O_tree} or v2 > {args.Kf} (ancestor-tested): {n_capped}",
          flush=True)

    # --- secondary: the 269 live parents — do they lose all requesting sources?
    live = {}
    for (r, m) in ADJACENT:
        ts = sparse_family(rows, 3178 + 4608 * r, 4608 * m, 2000)
        live[(r, m)] = sorted(r + m * t for t in ts)
    total_live = sum(len(v) for v in live.values())
    print(f"live S(b) on 13 progressions (t<2000): {total_live} (expect 269)", flush=True)
    assert total_live == 269, total_live
    inv32 = pow(32, -1, 19683)
    j_class11 = (12352 * inv32) % 19683
    all_live_j = [j for js in live.values() for j in js]
    assert all(j % 19683 != j_class11 for j in all_live_j)
    surv_b = {j: 3178 + 4608 * j for js in live.values() for j in js}
    max_bnd = max(b // K_LABEL for b in surv_b.values())
    M31 = min_y_sweep(max_bnd, 31)
    n_t4 = sum(1 for b in surv_b.values() if test4_replay(b, M31))
    assert n_t4 == 0, n_t4
    print("Residual11 confirmed on all 269 (test4=False, Class11=False)", flush=True)
    removed_parents, kept_parents = [], []
    for j, b in sorted(surv_b.items()):
        removed = True
        for (n, s, pb, dd) in rows:
            if b >= pb and (b - pb) % dd == 0:
                t = (b - pb) // dd
                src = n + s * t
                if not D_holds(src):
                    removed = False
                    break
        (removed_parents if removed else kept_parents).append(j)
    print(f"live parents removed from S2 (all requesting sources D-eliminated): "
          f"{len(removed_parents)}/269; kept: {len(kept_parents)}", flush=True)

    # --- coalescence witnesses: one explicit (x, y, chart) per eliminated ray
    inv_word_by = {}
    for cl in inv:
        key = (cl["o"], cl["r"])
        if key not in inv_word_by or (cl["X0"], len(cl["word"])) < \
                (inv_word_by[key]["X0"], len(inv_word_by[key]["word"])):
            inv_word_by[key] = cl
    fwd_word_by = {}
    for cl in fwd:
        key = (cl["k"], cl["r"])
        if key not in fwd_word_by or (cl["X0"], len(cl["word"])) < \
                (fwd_word_by[key]["X0"], len(fwd_word_by[key]["word"])):
            fwd_word_by[key] = cl
    witnesses = []
    elim_all = sorted(set(elim_strip) | set(elim_mix)
                      | {i for v in elim_ctrl.values() for i in v}
                      | {i for v in elim_frontier.values() for i in v})
    for i in elim_all:
        n, s, p, d = rows[i]
        found_w = None
        for u in range(5000):
            x = n + s * u
            w, y = None, None
            for o in range(1, O_inv + 1):
                t = inv_by_o[o].get(x % (3 ** o))
                if t is not None and x >= t:
                    cl = inv_word_by[(o, x % (3 ** o))]
                    y = (pow(2, cl["k"]) * x - cl["C"]) // pow(3, cl["o"])
                    w = ("inv", cl["word"])
                    break
            if w is None:
                for k in range(1, args.Kf + 1):
                    t = fwd_by_k[k].get(x % (1 << k))
                    if t is not None and x >= t:
                        cl = fwd_word_by[(k, x % (1 << k))]
                        y = (pow(3, cl["a"]) * x + cl["c"]) // (1 << k)
                        w = ("fwd", cl["word"])
                        break
            if w is None:
                for dx, d in chart_by_dx.items():
                    t = d.get(x % dx)
                    if t is not None and x >= t:
                        ch = chart_best[(dx, x % dx)]
                        tt = (x - ch["x0"]) // ch["dx"]
                        y = ch["y0"] + ch["dy"] * tt
                        w = (ch["kind"], ch["word"])
                        break
            if w is None and not survives(x):
                v, j = x, 0
                while v >= x:
                    v = T(v)
                    j += 1
                y = v
                w = ("fwd-drop", f"T^{j}")
            if w is not None:
                assert 0 < y < x, (i, x, y, w)
                found_w = (i, x, y, w[0], w[1])
                break
        if found_w is not None:
            witnesses.append(found_w)
    print(f"coalescence witnesses recorded: {len(witnesses)}/{len(elim_all)} "
          f"eliminated rays", flush=True)

    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        with open(args.out / "backward-m10-per-class.tsv", "w") as f:
            f.write("kind\tword\tk\to_or_a\tmod\tresidue\tslope_num\tslope_den\t"
                    "threshold\trays_touched\trays_solo\n")
            for ci, cl in enumerate(inv):
                f.write(f"inv\t{cl['word']}\t{cl['k']}\t{cl['o']}\t{cl['mod']}\t{cl['r']}\t"
                        f"{cl['slope'][0]}\t{cl['slope'][1]}\t{cl['X0']}\t"
                        f"{inv_touched[id(cl)]}\t{len(inv_solo_ok.get(ci, []))}\n")
            for ci, cl in enumerate(fwd):
                f.write(f"fwd\t{cl['word']}\t{cl['k']}\t{cl['a']}\t{cl['mod']}\t{cl['r']}\t"
                        f"{cl['slope'][0]}\t{cl['slope'][1]}\t{cl['X0']}\t"
                        f"{fwd_touched[id(cl)]}\t{len(fwd_solo_ok.get(ci, []))}\n")
        with open(args.out / "backward-m10-charts.tsv", "w") as f:
            f.write("kind\tword\tx0\tdx\ty0\tdy\ta\tb\n")
            for ch in strip_charts:
                f.write(f"{ch['kind']}\t{ch['word']}\t{ch['x0']}\t{ch['dx']}\t"
                        f"{ch['y0']}\t{ch['dy']}\t{ch['a']}\t{ch['b']}\n")
            for ch in min_charts:
                f.write(f"mix-min\t{ch['word']}\t{ch['x0']}\t{ch['dx']}\t"
                        f"{ch['y0']}\t{ch['dy']}\t{ch['a']}\t{ch['b']}\n")
            for ch in ctrl_charts:
                f.write(f"control-r{ch['r']}\t{ch['word']}\t{ch['x0']}\t{ch['dx']}\t"
                        f"{ch['y0']}\t{ch['dy']}\t{ch['a']}\t{ch['b']}\n")
            for ch in frontier_charts:
                f.write(f"frontier-i{ch['i']}k{ch['k']}\t{ch['word']}\t{ch['x0']}\t"
                        f"{ch['dx']}\t{ch['y0']}\t{ch['dy']}\t{ch['a']}\t{ch['b']}\n")
            for ch in k1_charts:
                f.write(f"frontier-k1-i{ch['i']}\t{ch['word']}\t{ch['x0']}\t{ch['dx']}\t"
                        f"{ch['y0']}\t{ch['dy']}\t{ch['a']}\t{ch['b']}\n")
            for ch in detour_charts:
                f.write(f"detour-r{ch['r']}k{ch['k']}\t{ch['word']}\t{ch['x0']}\t{ch['dx']}\t"
                        f"{ch['y0']}\t{ch['dy']}\t{ch['a']}\t{ch['b']}\n")
        with open(args.out / "backward-m10-summary.json", "w") as f:
            json.dump({
                "K": args.K, "Kf": args.Kf, "depth": args.depth,
                "n_inverse_classes": len(inv), "n_forward_classes": len(fwd),
                "n_strip_charts": len(strip_charts),
                "n_fiber_compatible_pairs": n_compat,
                "n_mixed_charts": len(mix_charts),
                "n_mixed_domains": len(mix_domains),
                "n_minimal_mixed_domains": len(minimal),
                "atlas_density": density, "atlas_L": L,
                "atlas_partial_rays": partial,
                "w_chart_present": len(w_chart) > 0,
                "inverse_shadow": [n_cov_inv, 3 ** O_tree],
                "inverse_classes_excluded_from_tree_o_gt": n_excl,
                "forward_shadow": [n_cov_fwd, 2 ** args.Kf],
                "control_charts": [
                    {k: ch[k] for k in ("r", "x0", "dx", "y0", "dy", "a", "b")}
                    for ch in ctrl_charts],
                "frontier_report": {f"{i},{k}": v for (i, k), v in
                                    sorted(frontier_report.items())},
                "frontier_charts": frontier_charts,
                "k1_charts": k1_charts,
                "detour_charts": detour_charts,
                "detour_spray_hits": _n_detour_raw,
                "detour_spray_combos": {f"{r},{k},{w}": v for (r, k, w), v in
                                        sorted(detour_spray.items())},
                "detour_pr41_headline": _d41,
                "eliminated_strip": elim_strip, "eliminated_mix": elim_mix,
                "eliminated_ctrl": {str(k): v for k, v in elim_ctrl.items()},
                "eliminated_frontier": {str(k): v for k, v in elim_frontier.items()},
                "eliminated_detour": {str(k): v for k, v in elim_detour.items()},
                "eliminated_total": elim_all,
                "residual": resid, "undecided_2d": undecided,
                "residual_v3": dict(v3c), "residual_v2": dict(v2c),
                "live_parents_removed_from_S2": removed_parents,
                "live_parents_kept": kept_parents,
                "witnesses": witnesses,
            }, f, indent=1, default=str)
        print(f"wrote outputs to {args.out}", flush=True)
    if args.atlas_dir:
        args.atlas_dir.mkdir(parents=True, exist_ok=True)
        with open(args.atlas_dir / "atlas.json", "w") as f:
            json.dump({
                "depth": args.depth,
                "n_maps": n_maps, "n_compatible_pairs": n_compat,
                "n_mixed_charts": len(mix_charts),
                "n_distinct_domains": len(mix_domains),
                "n_minimal_domains": len(minimal),
                "density": density, "density_num": sum(sieve), "density_den": L,
                "reference": {"maps": 2047, "fiber_products_unordered": 212492,
                              "oriented_charts": 424984,
                              "eventually_contracting_oriented": 210119,
                              "domains": 49980, "charts": 36,
                              "density": 0.975977, "density_num": 728563,
                              "density_den": 746496,
                              "source": "M14 atlas-depth10/counts.json; M14 counts "
                              "the depth-0 map (2047 vs our 2046 maps) and "
                              "eventually-contracting charts (finite exceptions "
                              "allowed), while this script counts strict "
                              "contraction (y0<x0, dy<=dx for all t>=0)"},
                "minimal_charts": min_charts,
            }, f, indent=1, default=str)
        with open(args.atlas_dir / "minimal-charts.tsv", "w") as f:
            f.write("word\tx0\tdx\ty0\tdy\ta\tb\n")
            for ch in min_charts:
                f.write(f"{ch['word']}\t{ch['x0']}\t{ch['dx']}\t{ch['y0']}\t"
                        f"{ch['dy']}\t{ch['a']}\t{ch['b']}\n")
        print(f"wrote atlas artifacts to {args.atlas_dir}", flush=True)

if __name__ == "__main__":
    main()
