"""Backward Method 4 (REFRAMED, Sven Dec 10 06:19 CT) — HITTING statement.

The descent search is demoted: the forward measure lane is triply killed and
a backward descent is secondary (see backward_measure_search.py, which
falsifies the LIN/LOG backward-measure families). The #1 method is now
smaller-orbit coalescence, and this script is its backward-tree subroutine.

Pinned objects (do not re-derive): T is the shortcut Collatz map
(T(n) = n/2 for even n, (3n+1)/2 for odd n); F is the iterated-bridge step
of gap-sweep cell-1, total on odd w, 4 branches (F1 LemmaA g>=2, F2 M2,
F3 LemmaA-at-exit, F4 R2-recurse); E0(n) = y_k is the exit step.
F(w) is a MEETING ORIGIN: T^a(w) = T^c(F(w)) for some a, c. Hence by
induction the T-orbit of w meets the T-orbit of F^j(w) for every j.

---------------- HITTING STATEMENT (primary) ----------------
Let O(m) = {T^k(m) : k >= 0} be the forward T-orbit of m, and
minOrig(x) = min { m >= 1 : x in O(m) }.
For odd n, the backward F-tree to depth D is
  B^F_D(n) = { w odd : F^j(w) = n for some 0 <= j <= D }.
H(D, N_F, N): for every odd n <= N, the set B^F_D(n) intersected with
[1, N_F] contains a node w with minOrig(w) < n.
A witness is (w, m, j, b): F^j(w) = n, T^b(m) = w, m < n.
Then O(m) coalesces with O(n) (through w and the F-chain meetings).
The meeting point w may EXCEED both n and m; the downhill move is m < n,
BETWEEN orbits, not a downhill Collatz step. This is the relaxation.

---------------- BASELINE (exact, depth-free) ----------------
B(N): n hits iff minOrig(n) < n (n itself lies on a smaller T-orbit).
PROOF of the reduction: the T-ancestor tree of n hits O(m), m < n, iff
n in O(m). (=>) x in tree(n) cap O(m) gives T^a(x) = n, T^b(m) = x, so
T^(a+b)(m) = n. (<=) n in tree(n) cap O(m) at depth 0. Hence for the
T-ancestor tree the depth bound is vacuous, and the statement is exactly
minOrig(n) < n. In particular every n divisible by 3 misses: its
T-ancestor tree is the pure doubling ray {n*2^j} (n = 0 mod 3 has no odd
preimage, and neither does any n*2^j), so minOrig(n) = n. Also every
n = 2 mod 3 hits: its odd predecessor (2n-1)/3 < n reaches n in one step.
The baseline is the control: H-F can only rescue baseline misses via
depth >= 1 tree nodes.

---------------- SECONDARY (F-orbit version) ----------------
H_orb(D, N_F, N): for every odd n <= N, B^F_D(n) intersected with [1, N_F]
contains a node w < n. Equivalent to: n lies on the F-orbit of some odd
m < n within D F-steps (F^j(m) = n, j <= D). H_orb => H (take w = m).

Bounds used here: N = 100_000 (odd n tested), N_F = 3_000_000 (F-table),
V_MAX = 3_000_000 (minOrig computed exactly to this bound), D = 0..8.
A miss is reported with its depth-8 tree status; the smallest misses get
an exact beyond-table depth-1 preimage check (LemmaA closed form to 1e8,
M2 and F3 closed forms over every e' = 1..v3(n) and every 3-split,
each candidate verified by direct F_step). Caveat: >= 2-round preimages
beyond N_F are not enumerated by the closed forms (the table DP covers
all preimages <= N_F at every depth <= D).

Correctness notes (bugs found and fixed during this run, Dec 10):
- minOrig walks: the walk from m = 1 is deactivated, but O(1) = {1, 2},
  so best[2] = 1 must be preset (else n = 2 is wrongly a miss).
- H DP: the hit predicate best[w] < n has threshold n, not w. An earlier
  version propagated the boolean best[w] < w, which over-reported hits
  (e.g. it claimed n = 27 hits at D = 1 via w = 193 with best[193] = 171,
  but 171 is not < 27). Fixed by propagating m_D(n) = min best over the
  tree (min-propagation, same pattern as the low_D DP) and testing
  m_D(n) < n. Validated by an explicit-BFS differential test (0
  mismatches on both H and H_orb at small scale).
- Closed-form preimages: B = n / 3^e' may share factors of 3, and u' need
  only be odd, not 3-free, so every split s-1 in 0..v3(M) gives a
  candidate. An earlier version forced e' = v3(n) and s-1 = v3(M) and
  missed 6 of the 9 depth-1 preimages of 27.

No Lean claim is made: this is a computational hit/miss census. A miss
is a coalescence-failure class for the sweep, not a disproof of Collatz.
"""

import math
import numpy as np

# ---------------------------------------------------------------- core maps
# (F_step / block copied from gap-sweep cell-1 iterate_stats.py F_step,
#  values only; step-count bookkeeping dropped.)

def T(n):
    return (3 * n + 1) // 2 if n & 1 else n // 2

def v2(n):
    assert n > 0, "v2(0) undefined"
    return (n & -n).bit_length() - 1

def block(x):
    assert x & 1
    s = v2(x + 1)
    u = (x + 1) // 2**s
    g = v2(3**s * u - 1)
    z = (3**s * u - 1) // 2**g
    return s, u, g, z

def F_step(w, max_rounds=10000):
    s, u, g, _ = block(w)
    if g >= 2:
        m2 = (w - 1) // 2
        if m2 & 1:
            return m2, 'F1-lemmaA'
        t = v2(m2)
        q = m2 // 2**t
        return q, 'F1-lemmaA'
    y = w
    rounds = 0
    while True:
        rounds += 1
        assert rounds <= max_rounds, ("F cascade did not terminate", w)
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
        y = zk

def self_test():
    cases_F = {3: 1, 5: 1, 7: 3, 15: 7, 27: 111, 31: 111, 81: 15,
               103: 111, 111: 159, 159: 303, 303: 81}
    for w, want in cases_F.items():
        got, br = F_step(w)
        assert got == want, (w, got, want, br)
    w, orbit = 27, [27]
    while w != 1:
        w, _ = F_step(w)
        orbit.append(w)
    assert orbit == [27, 111, 159, 303, 81, 15, 7, 3, 1], orbit
    print("self-test OK")

# ---------------------------------------------------------------- minOrig

def compute_minorig(V_MAX, step_cap=5000):
    INF = V_MAX + 1
    best = np.full(V_MAX + 1, INF, dtype=np.int32)
    best[1] = 1
    best[2] = 1  # walk 1 is deactivated below, but O(1) = {1, 2}
    cur = np.zeros(V_MAX + 1, dtype=np.int64)
    cur[1:] = np.arange(1, V_MAX + 1, dtype=np.int64)
    alive = np.ones(V_MAX + 1, dtype=bool)
    alive[0] = False
    alive[1] = False
    steps = 0
    while alive.any() and steps < step_cap:
        steps += 1
        idx = np.nonzero(alive)[0]
        c = cur[idx]
        ok = c <= V_MAX
        np.minimum.at(best, c[ok], idx[ok].astype(np.int32))
        nxt = np.where(c & 1, (3 * c + 1) // 2, c // 2)
        cur[idx] = nxt
        dead = (nxt == 1) | (nxt == 2)
        alive[idx[dead]] = False
    assert steps < step_cap, "minOrig walks did not finish within step cap"
    assert not alive.any(), "minOrig walks still alive"
    assert (best[1:] <= V_MAX).all(), "some node <= V_MAX never marked"
    print(f"minOrig computed to V_MAX={V_MAX} in {steps} vector steps")
    return best

# ---------------------------------------------------------------- F-table

def build_ftable(N_F):
    n_odd = N_F // 2
    Fval = np.zeros(n_odd + 1, dtype=np.int64)
    par, ch = [], []
    for w in range(3, N_F + 1, 2):  # w=1 is the root; F(1) undefined
        fw, _ = F_step(w)
        if fw == 1:
            Fval[w // 2] = 1
            continue
        if fw <= N_F and (fw & 1):
            Fval[w // 2] = fw
            par.append(fw // 2)
            ch.append(w // 2)
        else:
            Fval[w // 2] = -1
    par = np.array(par, dtype=np.int64)
    ch = np.array(ch, dtype=np.int64)
    print(f"F-table to N_F={N_F}: {len(par)} in-table edges, "
          f"{int((Fval == -1).sum())} odd w with F(w) outside table, "
          f"{int((Fval == 1).sum())} odd w with F(w)=1")
    return Fval, par, ch

# ---------------------------------------------------------------- DP layers

def dp_layers(par, ch, n_odd, best_full, D_max):
    """m_D[n] = min_{w in B^F_D(n)} best[w]; H-hit <=> m_D(n) < n.
    low_D[n] = min node value in B^F_D(n); H_orb-hit <=> low_D(n) < n."""
    m = best_full.copy()
    low = np.arange(0, n_odd + 1, dtype=np.int64) * 2 + 1
    low[0] = 1
    ms = [m.copy()]
    lows = [low.copy()]
    for _ in range(D_max):
        new_m = m.copy()
        np.minimum.at(new_m, par, m[ch])
        m = new_m
        new_low = low.copy()
        np.minimum.at(new_low, par, low[ch])
        low = new_low
        ms.append(m.copy())
        lows.append(low.copy())
    return ms, lows

# ---------------------------------------------------------------- witnesses

def _children_map(par, ch):
    children = {}
    for p, c in zip(par.tolist(), ch.tolist()):
        children.setdefault(p, []).append(c)
    return children

def witness_bfs(n, par, ch, best, N_F, D_max):
    from collections import deque
    children = _children_map(par, ch)
    start = n // 2
    seen = {start: 0}
    dq = deque([start])
    if best[n] < n:
        return (0, n, int(best[n]))
    while dq:
        u = dq.popleft()
        d = seen[u]
        if d >= D_max:
            continue
        for c in children.get(u, ()):
            if c in seen:
                continue
            seen[c] = d + 1
            w = 2 * c + 1
            if best[w] < n:
                return (d + 1, w, int(best[w]))
            dq.append(c)
    return None

def witness_orbit_bfs(n, par, ch, N_F, D_max):
    from collections import deque
    children = _children_map(par, ch)
    start = n // 2
    seen = {start}
    dq = deque([(start, 0)])
    while dq:
        u, d = dq.popleft()
        if d >= D_max:
            continue
        for c in children.get(u, ()):
            if c in seen:
                continue
            seen.add(c)
            w = 2 * c + 1
            if w < n:
                return (d + 1, w)
            dq.append((c, d + 1))
    return None

# ---------------------------------------------------------------- exact depth-1 preimages

def v3(n):
    c = 0
    while n % 3 == 0:
        n //= 3
        c += 1
    return c

def exact_depth1_preimages(n, W_MAX=10**8):
    out = []
    # LemmaA family: w = 2^(t+1)*n + 1 (only t = 0, 1 can have g >= 2;
    # verified by direct F_step in all cases).
    t = 0
    while True:
        w = 2**(t + 1) * n + 1
        if w > W_MAX:
            break
        fw, br = F_step(w)
        if fw == n:
            out.append((w, br))
        t += 1
    # M2/F3 closed forms: one candidate family per e' = 1..v3(n), per branch
    e = v3(n)
    for eprime in range(1, e + 1):
        B = n // 3**eprime
        for gm, tag in ((2 * eprime + 1, 'M2-closed'), (2 * eprime, 'F3-closed')):
            M = 2**gm * B + 1
            for s1 in range(1, v3(M) + 2):  # s-1 in 0..v3(M)
                up = M // 3**(s1 - 1)
                w = 2**s1 * up - 1
                if w <= W_MAX:
                    fw, br = F_step(w)
                    if fw == n:
                        out.append((w, tag))
    return sorted(set(out))

# ---------------------------------------------------------------- main

def main():
    self_test()
    V_MAX = 3_000_000
    N_F = 3_000_000
    N = 100_000
    D_MAX = 8
    best = compute_minorig(V_MAX)

    # ---- baseline: minOrig(n) < n over all n <= N
    n_all = np.arange(1, N + 1)
    base_hit_all = best[1:N + 1] < n_all
    misses_all = n_all[~base_hit_all]
    print(f"BASELINE (minOrig(n)<n), n<= {N}: hit rate "
          f"{base_hit_all.mean():.4f} ({base_hit_all.sum()}/{N})")
    print(f"  smallest baseline misses: {misses_all[:25].tolist()}")
    print(f"  baseline misses by n mod 3: " +
          ", ".join(f"{r}: {int(((misses_all % 3) == r).sum())}/{int(((n_all % 3) == r).sum())}"
                    for r in range(3)))
    mult3 = n_all[n_all % 3 == 0]
    assert (best[mult3] == mult3).all(), "a multiple of 3 hit?!"
    assert (best[n_all[n_all % 3 == 2]] < n_all[n_all % 3 == 2]).all(), \
        "an n=2 mod 3 missed?!"

    # ---- F-table + DP
    Fval, par, ch = build_ftable(N_F)
    n_odd = N_F // 2
    odds = np.arange(1, N + 1, 2)
    oidx = odds // 2
    best_full = np.full(n_odd + 1, V_MAX + 1, dtype=np.int32)
    all_vals = 2 * np.arange(n_odd) + 1
    best_full[:n_odd] = best[all_vals]
    ms, lows = dp_layers(par, ch, n_odd, best_full, D_MAX)
    print("H (F-tree x T-orbit) hit rates over odd n <= %d:" % N)
    for D in range(D_MAX + 1):
        h = ms[D][oidx] < odds
        print(f"  D={D}: {h.mean():.4f} ({int(h.sum())}/{len(odds)})")
    print("H_orb (F-tree contains smaller node) hit rates:")
    for D in range(D_MAX + 1):
        h = lows[D][oidx] < odds
        print(f"  D={D}: {h.mean():.4f} ({int(h.sum())}/{len(odds)})")

    # smallest misses at D_MAX
    missH = odds[~(ms[D_MAX][oidx] < odds)]
    missO = odds[~((lows[D_MAX][oidx] < odds))]
    print(f"smallest H misses at D={D_MAX}: {missH[:25].tolist()}")
    print(f"smallest H_orb misses at D={D_MAX}: {missO[:25].tolist()}")
    print(f"count H misses: {len(missH)}, H_orb misses: {len(missO)}")
    for name, miss in (("H", missH), ("H_orb", missO)):
        print(f"  {name} misses by n mod 3: " +
              ", ".join(f"{r}: {int(((miss % 3) == r).sum())}"
                        for r in range(3)))
        print(f"  {name} misses by size: <1000: {int((miss < 1000).sum())}, "
              f"1000-9999: {int(((miss >= 1000) & (miss < 10000)).sum())}, "
              f">=10000: {int((miss >= 10000).sum())}")

    # feature: among odd multiples of 3, rescued-vs-missed by v3(n)
    hitH = ms[D_MAX][oidx] < odds
    mult3o = odds[odds % 3 == 0]
    hit3 = hitH[odds % 3 == 0]
    for e in (1, 2, 3):
        sel = np.array([v3(int(x)) == e for x in mult3o])
        if sel.any():
            print(f"  odd n=0 mod 3, v3={e}: rescued "
                  f"{int(hit3[sel].sum())}/{int(sel.sum())}")
    sel = np.array([v3(int(x)) >= 4 for x in mult3o])
    if sel.any():
        print(f"  odd n=0 mod 3, v3>=4: rescued "
              f"{int(hit3[sel].sum())}/{int(sel.sum())}")
    base_miss1 = (odds % 3 == 1) & (best[odds] == odds)
    print(f"  odd n=1 mod 3 baseline misses: {int(base_miss1.sum())}, "
          f"H-rescued: {int((base_miss1 & hitH).sum())}")

    # ---- killer-step test cases n = 27, 111, 159
    for n in (27, 111, 159):
        w_hit = witness_bfs(n, par, ch, best, N_F, D_MAX)
        o_hit = witness_orbit_bfs(n, par, ch, N_F, D_MAX)
        print(f"n={n}: baseline minOrig={int(best[n])} "
              f"({'HIT' if best[n] < n else 'MISS'}); "
              f"H witness={w_hit}; H_orb witness={o_hit}")

    # ---- exact beyond-table depth-1 preimage check for smallest H misses
    print("exact beyond-table depth-1 preimage check (W_MAX=1e8) for "
          "smallest H misses:")
    for n in missH[:10].tolist():
        pre = exact_depth1_preimages(int(n))
        beyond = [(w, br) for (w, br) in pre if w > N_F]
        rescued = [(w, br) for (w, br) in pre
                   if w <= V_MAX and best[w] < n]
        beyond_unchecked = [(w, br) for (w, br) in pre if w > V_MAX]
        print(f"  n={n}: depth-1 preimages (<=1e8): {pre[:12]}"
              f"{' ...' if len(pre) > 12 else ''} | beyond-table: {len(beyond)}"
              f" | any with minOrig<n: {rescued[:5]}"
              f" | beyond-V_MAX (minOrig unevaluated): {len(beyond_unchecked)}")

if __name__ == '__main__':
    main()
