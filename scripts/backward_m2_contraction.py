#!/usr/bin/env python3
"""Backward M2 (a): contraction family for the surviving climb>=4 classes.

Background (Svyable/postprint commit dd15214, research/collatz-inverse-bridge-
contraction-20261210.md): T is the shortcut Collatz map; B(z) means z ~ 6z+1
for z = 2 mod 3.  With z = 27k-1, w = 24k-1 (w+1 = 8(z+1)/9),
T^2(w) = 2z+1 and T^3(6w+1) = 6z+1, so B(z) iff C(z) (z ~ 2z+1) given B(w).
For odd z = 2^r u - 1, g = v2(3^r u - 1): if g >= 2 then C(z) iff B(t) with
t = (3^r u - 1)/4; for r >= 4, t > z.  Surviving frontier S: z = 26 mod 27,
odd, r >= 4, g >= 2 (3.125% of z = 26 mod 27 in the 65,536 replay).

This script does two searches.
(A) Same-companion (p/q) generalisation: find all (p, q, patterns) with
    T^s(w) = 2z+1, T^(s+1)(6w+1) = 6z+1 for w = p*n-1, z = q*n-1, and all
    direct descents T^s(w) = z, T^s(6w+1) = 6z+1.  These reproduce the
    companion C(z), so they cannot close S (the obstruction is in C(z)
    itself); they are reported as the family, with exact domains.
(B) t-target search: for each r >= 4, reverse-BFS from t(s) and from
    6z(s)+1 over affine forms in s (z = 27*2^r*(4s+d) - 1, d = 3 if r even
    else 1, so v2(z+1) = r and g >= 2), looking for a common w with
    T^d1(w) = t and T^d2(6w+1) = 6z+1, w < z, w = 2 mod 3.
    Such a w closes S_r outright: z ~ t ~ w ~ 6w+1 ~ 6z+1, with B(w) by
    least failure.  Exact fractions: S_r is a 2^-(r-3) share of S.

Status: computational evidence only.  No Lean certification is claimed.
Reproduce: python3 scripts/backward_m2_contraction.py [subcommand] [opts]
"""
import argparse
import json
import sys
from fractions import Fraction
from math import gcd


def T(x):
    return (3 * x + 1) // 2 if x & 1 else x // 2


def Tit(x, k):
    for _ in range(k):
        x = T(x)
    return x


def v2(x):
    return (x & -x).bit_length() - 1


# ------------------------------------------------------------------ patterns
# f_pi(x) = (3^a x + c) / 2^s ; appending E keeps (a,c); appending O sends
# (a,c) -> (a+1, 3c + 2^s).  Also track parity legality: a pattern is legal
# on the ray v(n) = alpha*n + beta (n in a residue class) iff every step's
# required parity holds for all n in the class; classes are refined mod 2.

def build_patterns(S):
    out = {0: [(0, 0, 0)]}
    for s in range(1, S + 1):
        prev = out[s - 1]
        cur = []
        p2 = 1 << (s - 1)
        for mask, a, c in prev:
            cur.append((mask, a, c))
            cur.append((mask | p2, a + 1, 3 * c + p2))
        out[s] = cur
    return out


def fmt_mask(mask, s):
    return "".join("O" if (mask >> k) & 1 else "E" for k in range(s))


def legal_classes_direct(alpha, beta, mask, s):
    """Direct method: a class n = res mod 2^j is legal iff for every
    n0 in {res, res+2^j, ...} up to 2^s the parity pattern matches; since
    parities over s steps depend only on n mod 2^s, test n0 = res + q*2^j
    for q in range(2^(s-j)).  Search j = 0..s for maximal classes."""
    mod = 1 << s
    good = []
    for n0 in range(mod):
        v = alpha * n0 + beta
        ok = True
        for k in range(s):
            if (v & 1) != ((mask >> k) & 1):
                ok = False
                break
            v = T(v)
        if ok:
            good.append(n0)
    # compress into maximal classes mod 2^j
    classes = []
    remaining = set(good)
    for j in range(s, -1, -1):
        step = 1 << j
        for res in range(step):
            members = [r for r in range(res, mod, step) if r in remaining]
            if len(members) == mod // step:
                classes.append((step, res))
                remaining -= set(members)
        if not remaining:
            break
    return classes, good


# ------------------------------------------------------------------ (A) p/q family

def cmd_pq(args):
    S = args.max_s
    pats = build_patterns(S + 1)
    rows = []
    # same companion: T^s(w)=2z+1 (pattern pi1, len s1, a odds, c1 = 3^a-2^s1),
    #                 T^(s1+1)(6w+1)=6z+1 (pattern pi2, len s1+1, a odds,
    #                 c2 = 5*(3^a - 2^(s1+1))); p = 2^(s1+1), q = 3^a.
    for s1 in range(1, S + 1):
        for mask1, a, c1 in pats[s1]:
            if c1 != 3 ** a - 2 ** s1:
                continue
            for mask2, a2, c2 in pats[s1 + 1]:
                if a2 != a or c2 != 5 * (3 ** a - 2 ** (s1 + 1)):
                    continue
                p, q = 2 ** (s1 + 1), 3 ** a
                if p >= q:
                    continue
                # w = p*n-1 must be = 2 mod 3: p*n = 0 mod 3; q*n = 0 mod 3
                # (z = q*n-1 = 2 mod 3).  p is a power of 2, so need n = 0 mod 3.
                # Parity legality of pi1 on w and pi2 on 6w+1, for n = 0 mod 3.
                rows.append(dict(kind="same-companion", ratio=f"{p}/{q}", a=a,
                                 s1=s1, pi1=fmt_mask(mask1, s1),
                                 pi2=fmt_mask(mask2, s1 + 1),
                                 p=p, q=q))
    # direct descent: T^s(w)=z, T^s(6w+1)=6z+1, same s and a;
    # c1 = 3^a - 2^s, c2 = 5*(3^a - 2^s); p = 2^s, q = 3^a.
    for s in range(1, S + 1):
        for mask1, a, c1 in pats[s]:
            if c1 != 3 ** a - 2 ** s:
                continue
            for mask2, a2, c2 in pats[s]:
                if a2 != a or c2 != 5 * (3 ** a - 2 ** s):
                    continue
                p, q = 2 ** s, 3 ** a
                if p >= q:
                    continue
                rows.append(dict(kind="direct-descent", ratio=f"{p}/{q}", a=a,
                                 s1=s, pi1=fmt_mask(mask1, s),
                                 pi2=fmt_mask(mask2, s), p=p, q=q))
    # parity legality + numeric replay for each row
    for r in rows:
        p, q = r["p"], r["q"]
        s1 = r["s1"]
        s2 = s1 + 1 if r["kind"] == "same-companion" else s1
        m1 = sum((1 << k) if ch == "O" else 0 for k, ch in enumerate(r["pi1"]))
        m2 = sum((1 << k) if ch == "O" else 0 for k, ch in enumerate(r["pi2"]))
        cl1, _ = legal_classes_direct(p, -1, m1, s1)
        cl2, _ = legal_classes_direct(6 * p, -5, m2, s2)
        # domain: n = 0 mod 3 (for w,z = 2 mod 3) intersected with legality
        # classes (mod 2^j).  Report legality classes and replay over n = 3,6,...
        r["legal_w"] = cl1
        r["legal_6w1"] = cl2
        ok = True
        for n in range(3, 3 * 200 + 1, 3):
            z, w = q * n - 1, p * n - 1
            if r["kind"] == "same-companion":
                if not (Tit(w, s1) == 2 * z + 1 and Tit(6 * w + 1, s2) == 6 * z + 1):
                    ok = False
                    break
            else:
                if not (Tit(w, s1) == z and Tit(6 * w + 1, s2) == 6 * z + 1):
                    ok = False
                    break
        r["replay_200"] = ok
    print(f"(p/q) family, patterns to length {S}: {len(rows)} rows")
    for r in rows:
        print(r["kind"], r["ratio"], "a=", r["a"], "s1=", r["s1"],
              "pi1=", r["pi1"], "pi2=", r["pi2"],
              "legal_w=", r["legal_w"], "legal_6w1=", r["legal_6w1"],
              "replay200=", r["replay_200"])
    if args.out:
        with open(args.out, "w") as f:
            json.dump(rows, f, indent=2, default=str)
        print("wrote", args.out)


# ------------------------------------------------------------------ (B) t-target BFS

def solve_lin(a, b, mod):
    """Solve a*n = b (mod mod); return (n0, mod') with n = n0 mod mod', or None."""
    g = gcd(a, mod)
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
    return fr.numerator, e  # fr = numerator / 3^e


def rev_bfs(A0, B0, depth, cap=200000):
    """Reverse BFS from the affine value A0*s+B0 (integers).
    State: (A, B, j, c): value = A*s + B (Fractions), domain s = c mod 3^j.
    Returns list of (A, B, j, c, steps)."""
    start = (Fraction(A0), Fraction(B0), 0, 0, 0)
    seen = {(Fraction(A0), Fraction(B0), 0, 0)}
    frontier = [start]
    all_nodes = [start]
    for _ in range(depth):
        nxt = []
        for (A, B, j, c, d) in frontier:
            # double step: y -> 2y
            A2, B2 = 2 * A, 2 * B
            if A2 > 0 or (A2 == 0 and B2 > 0):
                if A2 * c + B2 > 0 or A2 > 0:
                    key = (A2, B2, j, c)
                    if key not in seen:
                        seen.add(key)
                        node = (A2, B2, j, c, d + 1)
                        nxt.append(node)
                        all_nodes.append(node)
            # odd-preimage step: y -> (2y-1)/3, valid iff y = 2 mod 3 on domain
            P, eA = split_frac(A)
            Q, eB = split_frac(B)
            e = max(eA, eB)
            P = P * 3 ** (e - eA)
            Q = Q * 3 ** (e - eB)
            # condition: P*s + Q = 2*3^e (mod 3^(e+1)) for s = c + 3^j n
            mod = 3 ** (e + 1)
            a_n = P * 3 ** j
            b_n = 2 * 3 ** e - P * c - Q
            sol = solve_lin(a_n % mod, b_n % mod, mod)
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
            # positivity on the new domain: smallest s is c2
            if A3 < 0:
                continue
            if A3 * c2 + B3 <= 0 and A3 == 0:
                continue
            if A3 > 0 and A3 * c2 + B3 <= 0:
                # value could still be positive for larger s only if A3>0;
                # smallest s in domain is c2, so this fails everywhere small;
                # but larger s grow: check at s = c2 only matters if A3>0
                # (values increase), so if value(c2) <= 0, larger s may pass.
                # Keep the node; the replay will check small s explicitly.
                pass
            key = (A3, B3, j2, c2)
            if key not in seen:
                seen.add(key)
                node = (A3, B3, j2, c2, d + 1)
                nxt.append(node)
                all_nodes.append(node)
        frontier = nxt
        if not frontier or len(all_nodes) > cap:
            break
    return all_nodes


def cmd_ttarget(args):
    results = {}
    for r in range(args.rmin, args.rmax + 1):
        d = 3 if r % 2 == 0 else 1
        # z(s) = 27*2^r*(4s+d) - 1 ; t(s) = (27*3^r*(4s+d) - 1)/4
        Az, Bz = 27 * 2 ** (r + 2), 27 * 2 ** r * d - 1
        At, Bt = 27 * 3 ** r, (27 * 3 ** r * d - 1) // 4
        assert (27 * 3 ** r * d - 1) % 4 == 0
        A6, B6 = 6 * Az, 6 * Bz + 1
        if args.target == "t":
            A1s, B1s = At, Bt
            tgt_name = "t"
        else:
            A1s, B1s = Az, Bz
            tgt_name = "z"
        t_tree = rev_bfs(A1s, B1s, args.depth)
        g_tree = rev_bfs(A6, B6, args.depth)
        by_ab = {}
        for (A, B, j, c, dd) in g_tree:
            by_ab.setdefault((A, B), []).append((j, c, dd))
        matches = []
        for (A1, B1, j1, c1, d1) in t_tree:
            for (j2, c2, d2) in by_ab.get((6 * A1, 6 * B1 + 1), []):
                if c1 % 3 ** min(j1, j2) != c2 % 3 ** min(j1, j2):
                    continue
                j = max(j1, j2)
                cc = c1 if j1 >= j2 else c2
                if j1 >= j2:
                    cc = c1
                else:
                    cc = c2
                # combined residue: the finer of the two (they agree mod 3^min)
                matches.append(dict(A1=str(A1), B1=str(B1), j1=j1, c1=c1, d1=d1,
                                    j2=j2, c2=c2, d2=d2, j=j, c=cc))
        # replay-verify each match over s in its class
        verified = []
        for m in matches:
            A1, B1 = Fraction(m["A1"]), Fraction(m["B1"])
            j, c = m["j"], m["c"]
            ok = True
            wmod3 = set()
            for s in range(c, c + 3 ** j * 300, 3 ** j if j else 1):
                z = Az * s + Bz
                tgt = At * s + Bt if args.target == "t" else z
                w = A1 * s + B1
                if w.denominator != 1:
                    ok = False
                    break
                w = int(w)
                wmod3.add(w % 3)
                if not (0 < w < z and w % 3 == 2):
                    ok = False
                    break
                if not (Tit(w, m["d1"]) == tgt and Tit(6 * w + 1, m["d2"]) == 6 * z + 1
                        and (Tit(z, r + 2) == tgt if args.target == "t" else True)):
                    ok = False
                    break
            if ok:
                m["wmod3"] = sorted(wmod3)
                m["replay_s300"] = True
                verified.append(m)
        results[r] = dict(d=d, Az=Az, Bz=Bz, At=At, Bt=Bt, target=args.target,
                          t_tree=len(t_tree), g_tree=len(g_tree),
                          matches=len(matches), verified=verified,
                          match_list=matches)
        print(f"r={r} target={args.target}: t_tree={len(t_tree)} g_tree={len(g_tree)} "
              f"matches={len(matches)} VERIFIED={len(verified)}", flush=True)
        for m in verified:
            print(f"   VERIFIED r={r}: w = {m['A1']}*s + {m['B1']}, "
                  f"s = {m['c']} mod 3^{m['j']}, d1={m['d1']} d2={m['d2']}")
        for m in matches:
            if m not in verified:
                print(f"   match (unverified) r={r}: w = {m['A1']}*s + {m['B1']}, "
                      f"s = {m['c']} mod 3^{m['j']}, d1={m['d1']} d2={m['d2']}")
    if args.out:
        with open(args.out, "w") as f:
            json.dump(results, f, indent=2, default=str)
        print("wrote", args.out)


# ------------------------------------------------------------------ (S) replay

def cmd_replay(args):
    N = args.N
    from collections import Counter
    cnt = Counter()
    by_r = Counter()
    for j in range(N):
        z = 26 + 27 * j
        if z % 4 == 2:
            cnt["direct_even"] += 1
        elif z % 4 == 0:
            cnt["even_reduce"] += 1
        else:
            r = v2(z + 1)
            u = (z + 1) // 2 ** r
            g = v2(3 ** r * u - 1)
            if g == 1:
                cnt["direct_odd"] += 1
            else:
                t = (3 ** r * u - 1) // 4
                if r <= 3:
                    cnt["odd_reduce"] += 1
                else:
                    cnt["nondecrease"] += 1
                    by_r[r] += 1
    print(dict(cnt), "total", sum(cnt.values()))
    print("surviving by r:", dict(sorted(by_r.items())))
    print("surviving share of S by r:",
          {r: by_r[r] / sum(by_r.values()) for r in sorted(by_r)})


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("pq")
    p.add_argument("--max-s", type=int, default=8)
    p.add_argument("--out", default="")
    p.set_defaults(fn=cmd_pq)
    p = sub.add_parser("ttarget")
    p.add_argument("--rmin", type=int, default=4)
    p.add_argument("--rmax", type=int, default=8)
    p.add_argument("--depth", type=int, default=12)
    p.add_argument("--target", choices=["t", "z"], default="t")
    p.add_argument("--out", default="")
    p.set_defaults(fn=cmd_ttarget)
    p = sub.add_parser("replay")
    p.add_argument("--N", type=int, default=200000)
    p.set_defaults(fn=cmd_replay)
    args = ap.parse_args()
    args.fn(args)


if __name__ == "__main__":
    main()
