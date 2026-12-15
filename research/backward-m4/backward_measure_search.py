"""Backward Method 4 (ORIGINAL brief, now SECONDARY per Sven's Dec 10 06:19
reframe) — backward measure search for the Collatz F-iteration.

The descent search is demoted: the forward measure lane is triply killed
and a backward descent is a secondary question at best. This script is kept
as the record of the falsification of the LIN/LOG backward-measure families.

Class under test (stated BEFORE the search):
  F is the iterated-bridge step of gap-sweep cell-1 (SPEC.md section 5),
  total on odd w, 4 branches:
    F1 LemmaA      g(w) >= 2 : F(w) = odd part of (w-1)/2 (coalescence)
    F2 M2          g(w) = 1, gm odd  : F(w) = m' = 3^(k'+1) * B
    F3 LemmaA-exit g(w) = 1, gm even, g'' >= 2 : F(w) = m' (coalescence at exit)
    F4 R2-recurse  g(w) = 1, gm even, g'' = 1 : new exit point, repeat
  E0 is the exit step: for odd n with g(n) = 1, E0(n) = y_k = 2m+1, the first
  exit point of n's block (reached by T^(r+1+2k)(n)). E0 is a forward edge of
  the staircase; the killer steps 159 -> 607 and 27 -> 31 are E0-steps,
  111 -> 159 is an F-step (F3 branch).

  A BACKWARD MEASURE is Phi : odd positive integers -> R such that
    (i)   Phi(F(w)) - Phi(w)   >= delta > 0  for every odd w > 1, and
    (ii)  Phi(E0(n)) - Phi(n)  >= delta > 0  for every odd n > 1, g(n) = 1, and
    (iii) Phi is bounded below (else infinite backward descent in R is possible).
  Then every backward chain from 1 has length <= Phi(1)/delta: well-founded
  backward descent. (Equivalently: Phi strictly INCREASES along every forward
  edge F and E0. This is the mirror image of the forward-measure lanes, which
  asked Phi to DECREASE along forward edges and were triply killed.)

  Families searched (small coefficients):
    LIN : Phi(n) = a*n + b*s(n) + c*g(n) + d*t(n)
    LOG : Phi(n) = a*log2(n) + b*s(n) + c*g(n) + d*t(n)
  where s(n) = v2(n+1) (climb length), g(n) = v2(3^s*u - 1) with n+1 = 2^s*u
  (halving count), t(n) = v2(n-1) (t(1) := 0 by convention).
  Admissible (bounded below): a > 0 (any b,c,d), or a = 0 with b,c,d >= 0.

Replay: every F-step on odd w <= N and every E0-step on odd n <= N, g(n)=1,
plus the three named killer steps (asserted present), plus exact asymptotic
witness sequences (LemmaA Mersenne chain, U1d unbounded-ratio family).

RESULT (Dec 10, replay N = 200,000; 99,999 F-steps + 50,001 E0-steps):
  Both families FALSIFIED on the replay: best min-gap 0 attained only by
  the zero coefficients (a,b,c,d) = (0,0,0,0); every nonzero candidate has
  a killer edge (min gap < 0). Smallest killer overall: the F1 edge 3 -> 1.
  Asymptotic obstruction: the Mersenne LemmaA chain (w = 2^(2k)-1 ->
  2^(2k-1)-1) drives the LIN gap to -inf for a > 0 and the LOG gap to -a;
  the U1d M2 chain (m'/n -> inf like (3/2)^s) drives the LIN gap to -inf
  for a < 0 and the LOG gap to -inf for a < 0; a = 0 is killed on the
  replay by the F1 edge 3 -> 1 (and the whole 27-orbit chain
  27 -> 111 -> 159 -> 303 -> 81 -> 15 -> 7 -> 3 -> 1 forces five strict
  increases between Phi(303) and Phi(1)).

No Lean claim is made here: this is a computational falsification.
"""

import math
import numpy as np

# ---------------------------------------------------------------- core maps

def T(n):
    return (3 * n + 1) // 2 if n & 1 else n // 2

def v2(n):
    assert n > 0, "v2(0) undefined"
    return (n & -n).bit_length() - 1

def block(x):
    """Odd x: return (s, u, g, z) with x+1 = 2^s*u, g = v2(3^s*u - 1)."""
    assert x & 1
    s = v2(x + 1)
    u = (x + 1) // 2**s
    g = v2(3**s * u - 1)
    z = (3**s * u - 1) // 2**g
    return s, u, g, z

def F_step(w):
    """Iterated-bridge step (cell-1 iterate_stats.py F_step). Returns (F(w), branch)."""
    s, u, g, _ = block(w)
    if g >= 2:
        m2 = (w - 1) // 2
        if m2 & 1:
            return m2, 'F1-lemmaA'
        t = v2(m2)
        q = m2 // 2**t
        if s + 1 >= t:
            return q, 'F1-lemmaA'
        return q, 'F1-lemmaA'
    y, m = w, (w - 1) // 2
    steps = 0
    while True:
        s, up, gp, _ = block(y)
        assert gp == 1, (w, y, s, gp)
        gm = v2(3**(s - 1) * up - 1)
        assert gm >= 2
        B = (3**(s - 1) * up - 1) // 2**gm
        kp = (gm - 2) // 2
        mprime = 3**(kp + 1) * B
        zk = 1 + 3**(kp + 1) * 2**(gm - 1 - 2 * kp) * B
        if gm % 2 == 1:
            return mprime, 'F2-M2'
        sp, upp, gpp, _ = block(zk)
        assert sp >= 2
        if gpp >= 2:
            return mprime, 'F3-lemmaA-exit'
        steps += s + 1 + 2 * kp
        y, m = zk, mprime

def E0(n):
    """Exit step: odd n with g(n)=1 -> y_k = 2m+1. Returns (y_k, g')."""
    s, u, g, _ = block(n)
    assert g == 1, (n, g)
    h = v2(3**(s - 1) * u - 1)
    assert h >= 2, (n, h)  # g=1 forces h>=2
    k = (h - 2) // 2
    w = (3**(s - 1) * u - 1) // 2**h
    m = 3**(k + 1) * w
    y = 2 * m + 1
    sp, up, gp, _ = block(y)
    return y, gp

def feats(n):
    """(s, g, t) features of odd n. t(1) := 0."""
    s, u, g, _ = block(n)
    t = 0 if n == 1 else v2(n - 1)
    return s, g, t

# ---------------------------------------------------------------- self-test

def self_test():
    cases_F = {3: 1, 5: 1, 7: 3, 15: 7, 27: 111, 31: 111, 81: 15,
               103: 111, 111: 159, 159: 303, 303: 81}
    for w, want in cases_F.items():
        got, br = F_step(w)
        assert got == want, (w, got, want, br)
    cases_E0 = {27: (31, 1), 111: (283, 1), 159: (607, 3), 303: (163, 4)}
    for n, (want, want_gp) in cases_E0.items():
        got, gp = E0(n)
        assert got == want and gp == want_gp, (n, got, gp, want, want_gp)
    assert E0(159)[0] == 607 and E0(27)[0] == 31 and F_step(111)[0] == 159
    w, orbit = 27, [27]
    while w != 1:
        w, _ = F_step(w)
        orbit.append(w)
    assert orbit == [27, 111, 159, 303, 81, 15, 7, 3, 1], orbit
    print("self-test OK: F and E0 match all hand-computed values")

# ---------------------------------------------------------------- replay data

def build_replay(N):
    dn, ds, dg, dt, dlog = [], [], [], [], []
    src, tgt, kind = [], [], []
    nF = nE = 0
    for w in range(3, N + 1, 2):
        fw, br = F_step(w)
        assert fw & 1
        sw, gw, tw = feats(w)
        sf, gf, tf = feats(fw)
        dn.append(fw - w); ds.append(sf - sw); dg.append(gf - gw); dt.append(tf - tw)
        dlog.append(math.log2(fw) - math.log2(w))
        src.append(w); tgt.append(fw); kind.append(br)
        nF += 1
    for n in range(3, N + 1, 2):
        s, u, g, _ = block(n)
        if g != 1:
            continue
        y, gp = E0(n)
        sn, gn, tn = feats(n)
        sy, gy, ty = feats(y)
        dn.append(y - n); ds.append(sy - sn); dg.append(gy - gn); dt.append(ty - tn)
        dlog.append(math.log2(y) - math.log2(n))
        src.append(n); tgt.append(y); kind.append('E0')
        nE += 1
    print(f"replay N={N}: {nF} F-steps, {nE} E0-steps, {nF + nE} edges")
    return dict(
        dn=np.array(dn, dtype=np.float64), ds=np.array(ds, dtype=np.float64),
        dg=np.array(dg, dtype=np.float64), dt=np.array(dt, dtype=np.float64),
        dlog=np.array(dlog, dtype=np.float64),
        src=np.array(src), tgt=np.array(tgt), kind=kind)

# ---------------------------------------------------------------- backward tree

def backward_bfs(N):
    children = {}
    for w in range(3, N + 1, 2):
        fw, _ = F_step(w)
        if fw <= N:
            children.setdefault(fw, []).append(w)
    depth = {1: 0}
    frontier = [1]
    d = 0
    while frontier:
        d += 1
        nxt = []
        for v in frontier:
            for c in children.get(v, ()):
                if c not in depth:
                    depth[c] = d
                    nxt.append(c)
        frontier = nxt
    deepest = max(depth, key=lambda x: depth[x])
    chain = [deepest]
    w = deepest
    while w != 1:
        w, _ = F_step(w)
        chain.append(w)
    return d - 1, deepest, chain, len(depth)

# ---------------------------------------------------------------- grid search

def grid_search(data, family):
    base = data['dn'] if family == 'LIN' else data['dlog']
    ds, dg, dt = data['ds'], data['dg'], data['dt']
    a_vals = [-2.0, -1.0, -0.5, 0.0, 0.5, 1.0, 2.0]
    bcd = [-8.0, -4.0, -2.0, -1.0, 0.0, 1.0, 2.0, 4.0, 8.0]
    best = (-1e18, None, None)
    for a in a_vals:
        for b in bcd:
            for c in bcd:
                for dd in bcd:
                    gap = a * base + b * ds + c * dg + dd * dt
                    m = gap.min()
                    if m > best[0]:
                        best = (m, (a, b, c, dd), int(gap.argmin()))
    return best

def admissible(coef):
    a, b, c, d = coef
    if a > 0:
        return True
    if a == 0 and b >= 0 and c >= 0 and d >= 0:
        return True
    return False

# ---------------------------------------------------------------- asymptotic witnesses

def mersenne_seq(kmax=12):
    out = []
    for k in range(1, kmax + 1):
        w = 2**(2 * k) - 1
        fw, br = F_step(w)
        assert fw == 2**(2 * k - 1) - 1 and br == 'F1-lemmaA', (w, fw, br)
        out.append((w, fw))
    return out

def u1d_seq(kmax=6):
    out = []
    for k in range(kmax + 1):
        s = 12 * k + 11
        n = (8 * 2**s - 13) // 9
        assert (8 * 2**s - 13) % 9 == 0
        mprime = (3**s - 3) // 8
        fw, br = F_step(n)
        assert fw == mprime, (k, fw, mprime, br)
        out.append((n, fw))
    return out

def gap_of(coef, family, w, fw):
    a, b, c, d = coef
    sw, gw, tw = feats(w)
    sf, gf, tf = feats(fw)
    base = (fw - w) if family == 'LIN' else (math.log2(fw) - math.log2(w))
    return a * base + b * (sf - sw) + c * (gf - gw) + d * (tf - tw)

# ---------------------------------------------------------------- main

def main():
    self_test()
    N = 200_000
    data = build_replay(N)
    maxdepth, deepest, chain, nnodes = backward_bfs(N)
    print(f"backward BFS from 1 (N={N}): {nnodes} nodes reached, "
          f"max depth {maxdepth}, deepest node {deepest}")
    print(f"  longest chain: {' <- '.join(map(str, chain))}")
    for family in ('LIN', 'LOG'):
        best_gap, best_coef, killer = grid_search(data, family)
        s, t, k = data['src'][killer], data['tgt'][killer], data['kind'][killer]
        print(f"{family}: best min-gap {best_gap:.6g} at coef (a,b,c,d)={best_coef} "
              f"admissible={admissible(best_coef)}")
        print(f"   smallest killer: {k} edge {s} -> {t} "
              f"(gap {gap_of(best_coef, family, int(s), int(t)):.6g})")
        base = data['dn'] if family == 'LIN' else data['dlog']
        ds, dg, dt = data['ds'], data['dg'], data['dt']
        a_vals = [-2.0, -1.0, -0.5, 0.0, 0.5, 1.0, 2.0]
        bcd = [-8.0, -4.0, -2.0, -1.0, 0.0, 1.0, 2.0, 4.0, 8.0]
        best_adm = (-1e18, None, None)
        for a in a_vals:
            for b in bcd:
                for c in bcd:
                    for dd in bcd:
                        if not admissible((a, b, c, dd)):
                            continue
                        gap = a * base + b * ds + c * dg + dd * dt
                        m = gap.min()
                        if m > best_adm[0]:
                            best_adm = (m, (a, b, c, dd), int(gap.argmin()))
        bg, bc, bk = best_adm
        print(f"   best ADMISSIBLE min-gap {bg:.6g} at {bc}; "
              f"killer {data['kind'][bk]} {data['src'][bk]} -> {data['tgt'][bk]}")
    print("Mersenne LemmaA chain gaps (LIN a=1,b=c=d=0):",
          [round(gap_of((1, 0, 0, 0), 'LIN', w, fw), 1) for w, fw in mersenne_seq(6)])
    print("U1d M2 chain gaps (LIN a=-1,b=c=d=0):",
          [round(gap_of((-1, 0, 0, 0), 'LIN', n, fw), 1) for n, fw in u1d_seq(4)])
    print("U1d ratios m'/n:", [round(fw / n, 1) for n, fw in u1d_seq(4)])
    print("Mersenne gaps (LOG a=1,b=c=d=0):",
          [round(gap_of((1, 0, 0, 0), 'LOG', w, fw), 3) for w, fw in mersenne_seq(6)])
    print("U1d gaps (LOG a=-1,b=c=d=0):",
          [round(gap_of((-1, 0, 0, 0), 'LOG', n, fw), 3) for n, fw in u1d_seq(4)])

if __name__ == '__main__':
    main()
