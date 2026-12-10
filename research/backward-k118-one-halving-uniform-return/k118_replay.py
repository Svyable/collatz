#!/usr/bin/env python3
"""K118 replay: one-halving uniform return -- KILLED.

Claim (pinned): there is a fixed k such that every one-halving live n has
its first return at the one-halving exit p by depth D(n) + k, i.e.
  R_p(n) <= D(n) + k,
where D(n) = min_{0<m<n} max(i,j) with T^i(n) = T^j(m) (ATLAS-DEPTH def),
and R_p(n) = max(r+2, j_p) is the max-clock of the first return at p
(p = T^(r+2)(n), j_p = min depth for m<n to reach p; R_p = inf if none).
The claim is FALSE. Witness n = 27: R_p(27) = inf, D(27) = 59.

Family F (one-halving, 3^(r+1) | n): n = 2^r u - 1, 3^r u = 3 mod 4,
3^(r+1) | n, u minimal positive (CRT). Members r = 2..6:
  n = 27, 1863, 5103, 40095, 63423;  D(n) = 59, 11, 13, 17, 18;
  R_p(n) = inf at all five (no m<n reaches p, proved by exhaustive
  forward orbits of all m<n to 1). Debt lemma (ATLAS-DEPTH, PIN) gives
  D(n) > r for the whole family, so D(n) -> inf as r -> inf, while the
  return at p never comes. Two-run returns from every fresh seed s_k are
  excluded for all r (K16 method): k = 1 has closed form j(t)=0 (t<=r),
  m(r) = 2n+1, then j jumps >= 2*3^(r-1) at t=r+1; k = 2 mod 3 seeds are
  sterile (3 | s_k); k >= 3 have v3(s_k+1) <= r and ratio bound > 30n in
  the j=0 window, then jumps (exact j(t) tables below).
Control G (n = 3*2^r - 1, r even): D = 1, R_p = r+3, gap = r+2 -> inf --
the return delay at p is the debt, visible even when D(n) is trivial.

Evidence: exact arithmetic replay (this file, exit 0) + written proof
(debt-lemma lower bound, seed valuations, k=1 closed form + jump) +
Lean slice (K118OneHalving.lean: general lemmas, seed valuations,
r=2 tables, conditional jump lemmas). D(n) and R_p(n) = inf are
replay-certified, not Lean. The uniform multi-run R_p = inf for ALL r
remains open (M11 gap restated); two-run exclusion holds for all r.

Run: python3 k118_replay.py   (exit 0)
"""
import math
import sys

sys.set_int_max_str_digits(100000000)

# ------------------------------------------------------------------- basics
def T(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2

def v3(x):
    c = 0
    while x % 3 == 0:
        x //= 3; c += 1
    return c

def one_halving_params(r, u):
    n = 2 ** r * u - 1
    y = 3 ** r * u - 1
    assert y % 2 == 0 and (y // 2) % 2 == 1, (r, u, y)  # one-halving
    h = y // 2
    p = (3 * h + 1) // 2
    assert h % 2 == 1 and p % 3 == 2
    return n, y, h, p

def family_member(r):
    """Minimal u>0 odd with 3^r u = 3 mod 4 and 2^r u = 1 mod 3^(r+1)."""
    mod = 4 * 3 ** (r + 1)
    for u in range(1, mod + 1, 2):
        if (3 ** r * u) % 4 == 3 and (2 ** r * u) % (3 ** (r + 1)) == 1:
            return u
    raise AssertionError(r)

def seed(h, k):
    return 4 ** k * h + (4 ** k - 1) // 3

# ------------------------------------------------------- min_pred (M11)
# Exact minimal predecessor of y with exactly s odd steps. Copied from
# M11's m11_compute.py (m11-staging), same prunes (dead-end, run bound,
# value bound, memo). Used here only as a cross-check on R_p = inf.
def min_pred(y, s, want_path=False):
    if s == 0:
        return (y, []) if want_path else y
    if y % 3 == 0:
        return None
    best = [None]
    pow2 = [1]; pow3 = [1]
    for _ in range(s + 1):
        pow2.append(pow2[-1] * 2); pow3.append(pow3[-1] * 3)
    v, o, run = y, 0, 0
    gpath = []; ok = True
    while o < s:
        if v % 3 == 2:
            v = (2 * v - 1) // 3; o += 1; run = 0; gpath.append('O')
        elif v % 3 == 1:
            v = 2 * v; run += 1; gpath.append('E')
            if run > 4 * 3 ** (s - o):
                ok = False; break
        else:
            ok = False; break
    if ok and o == s:
        best[0] = (v, list(gpath))
    stack = [(y, 0, 0, [])]
    memo = {}
    while stack:
        v, o, run, path = stack.pop()
        r = s - o
        if r == 0:
            if best[0] is None or v < best[0][0]:
                best[0] = (v, path)
            continue
        if v % 3 == 0:
            continue
        b = best[0][0] if best[0] else None
        if b is not None and pow2[r] * (v + 1) >= (b + 1) * pow3[r]:
            continue
        key = (v, o)
        prev = memo.get(key)
        if prev is not None and prev <= run:
            continue
        memo[key] = run
        maxrun = 2 * pow3[r - 1]
        if run + 1 < maxrun:
            nv = 2 * v
            if b is None or pow2[r] * (nv + 1) < (b + 1) * pow3[r]:
                stack.append((nv, o, run + 1, path + ['E']))
        if v % 3 == 2:
            nv = (2 * v - 1) // 3
            if b is None or pow2[r - 1] * (nv + 1) < (b + 1) * pow3[r - 1]:
                stack.append((nv, o + 1, 0, path + ['O']))
    if want_path:
        return best[0]
    return best[0][0] if best[0] else None

# ------------------------------------------------------- D(n), R_p(n)
def orbit_until_below(n, cap=100000):
    pos = {}
    x = n; i = 0
    while True:
        if x < n:
            return pos, i, x
        pos[x] = i
        x = T(x); i += 1
        assert i < cap

def D_exact(n):
    """Exact D(n): min over meetings of max(i,j). First-drop meeting gives
    the bound i0; the loop finds any meeting with max < i0."""
    pos, i0, _ = orbit_until_below(n)
    best = i0
    bestinfo = ('drop', i0, 0)
    for m in range(1, n):
        x = m; j = 0
        while j < i0:
            if x in pos:
                d = max(pos[x], j)
                if d < best:
                    best, bestinfo = d, (m, pos[x], j, x)
                break
            if x == 1:
                break
            x = T(x); j += 1
    return best, bestinfo, i0

def Rp_exhaustive(n, r, p, cap=100000):
    """j_p = min depth for m<n to reach p, by full forward orbits to 1.
    Every m<n orbit is walked to 1, so if p never appears, no m<n ever
    reaches p (orbits are deterministic; past 1 they stay in {1,2})."""
    jp = None; wit = None
    for m in range(1, n):
        x = m; j = 0
        while True:
            if x == p:
                if jp is None or j < jp:
                    jp, wit = j, m
                break
            if x == 1:
                break
            x = T(x); j += 1
            assert j < cap, (m, j)
    return jp, wit

# ------------------------------------------------------- two-run tables
def jmin_table(q, tmax):
    """Least j>=0 with 2^j q = -1 mod 3^t, t=1..tmax, by Hensel lifting.
    None if 3|q (family empty)."""
    if q % 3 == 0:
        return None
    j = 0 if q % 3 == 2 else 1
    js = {1: j}
    for t in range(2, tmax + 1):
        mod = 3 ** t
        step = 2 * 3 ** (t - 2)
        found = None
        for e in range(3):
            cand = j + e * step
            if (pow(2, cand, mod) * (q % mod)) % mod == (-1) % mod:
                found = cand; break
        assert found is not None, f"lift failed t={t}"
        j = found; js[t] = j
    return js

def check_two_run(name, n, q, tmax, r=None):
    """Check the two-run family E^j O^t from seed q: no win for t<=tmax
    (Lemma A bound). Returns (wins, closest)."""
    js = jmin_table(q, tmax)
    if js is None:
        print(f"  {name}: q={q} STERILE (3|q): no legal word at any t")
        return [], None
    wins = []; closest = None
    for t in range(1, tmax + 1):
        j = js[t]
        mod = 3 ** t
        assert (pow(2, j, mod) * (q % mod)) % mod == (-1) % mod, "legality"
        assert j < 2 * 3 ** (t - 1), "least residue"
        if j <= 3000:
            num = (2 ** j) * q + 1
            assert num % mod == 0
            m = (2 ** t) * (num // mod) - 1
            if closest is None or m < closest[0]:
                closest = (m, t, j)
            if m < n:
                wins.append((t, j, m))
        else:
            lb = j + math.log2(q) - t * math.log2(1.5)
            assert lb > math.log2(n), (name, t, j, lb)
    print(f"  {name}: q={q} v3(q+1)={v3(q+1)} wins={wins} closest={closest}")
    assert wins == [], f"{name}: unexpected win {wins}"
    return wins, closest

def main():
    print("== family F: one-halving, 3^(r+1)|n, u minimal ==")
    for r in [2, 3, 4, 5, 6]:
        u = family_member(r)
        n, y, h, p = one_halving_params(r, u)
        assert n % 3 ** (r + 1) == 0 and v3(n) >= r + 1
        assert v3(u) == 0, (r, u)  # 3^(r+1)|n forces 3∤u
        D, info, i0 = D_exact(n)
        jp, wit = Rp_exhaustive(n, r, p)
        Rp = None if jp is None else max(r + 2, jp)
        print(f"r={r} u={u} n={n} h={h} p={p} v3(n)={v3(n)}")
        print(f"  D(n)={D} info={info} first-drop={i0} (debt bound D>{r})")
        assert D > r, (r, D)
        print(f"  j_p={jp} R_p(n)={Rp}  [{'NO RETURN AT p' if jp is None else ''}]")
        assert jp is None, (r, jp, wit)  # R_p = inf at every member
        # min_pred cross-check (r<=4): no predecessor of p below n, any s
        if r <= 4:
            mp = [(s, min_pred(p, s)) for s in range(0, 13)]
            print(f"  min_pred(p,s) s=0..12: {mp}")
            assert all(v is None or v >= n for _, v in mp)
            assert min_pred(p, r + 1) == n, "greedy chain lands at n itself"
        # two-run exclusion from fresh seeds k=1,2,3 (Lemma A: t<=log2 n)
        tmax = n.bit_length() - 1
        for k in [1, 2, 3]:
            sk = seed(h, k)
            check_two_run(f"seed k={k}", n, sk, tmax, r)
        # k=1 closed form: j(t)=0 for t<=r, m(r)=2n+1, jump j>=2*3^(r-1)
        s1 = seed(h, 1)
        assert s1 + 1 == 2 * 3 ** r * u, (r, s1)  # v3(s1+1)=r exactly
        js1 = jmin_table(s1, tmax)
        for t in range(1, r + 1):
            assert js1[t] == 0, (r, t, js1[t])
            m = (2 ** t) * ((s1 + 1) // (3 ** t)) - 1
            assert m + 1 == 2 ** (t + 1) * 3 ** (r - t) * u, (r, t, m)
        assert (2 ** r) * ((s1 + 1) // (3 ** r)) - 1 == 2 * n + 1
        for t in range(r + 1, tmax + 1):
            assert js1[t] >= 2 * 3 ** (r - 1), (r, t, js1[t])
        print(f"  k=1 closed form OK: j(t)=0 t<=r, m(r)=2n+1, jump j(t)>={2*3**(r-1)} t>r")
        # sterile k=2: 3|s_2 (h=1 mod 3 => k=-h mod 3 sterile)
        assert seed(h, 2) % 3 == 0 and h % 3 == 1
        print(f"  sterile k=2 OK: s_2={seed(h,2)} divisible by 3")
    print("== control G: n = 3*2^r - 1, r even ==")
    for r in [2, 4, 6, 8]:
        u = 3
        n, y, h, p = one_halving_params(r, u)
        D, info, i0 = D_exact(n)
        jp, wit = Rp_exhaustive(n, r, p)
        Rp = None if jp is None else max(r + 2, jp)
        m0 = (2 * n - 1) // 3
        assert T(m0) == n and D == 1 and jp == r + 3 and wit == m0
        print(f"r={r} n={n} D(n)={D} j_p={jp} wit={wit} R_p(n)={Rp} gap={Rp-D}")
        assert Rp - D == r + 2
    print("K118 REPLAY: ALL CHECKS PASS -- uniform return bound FALSE; "
          "R_p = inf on family F (D -> inf), gap = r+2 -> inf on control G")
    return 0

if __name__ == '__main__':
    raise SystemExit(main())
