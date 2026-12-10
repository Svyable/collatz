#!/usr/bin/env python3
"""Backward Method 6 — backward closure of Residual11 (Collatz).

Definitions (PrincipiaMathOrg/collatz-low-clocks @ 11eed2df36508618af4ec2a3df933af752e8d6d2):
  * profile family B = 10 + 144k; Q(P, c) := P c <-> P (9c-1).
  * StepOn R: for B in S n Residual11, prove Q(B) from Below at B, where Below
    gives Q(c) for 0 < c, c % 9 = 1, V(c) < B, with V(c) = c if c in S else
    1769481 * c  (OneFamilyResidual.lean, TriplingOneFamilySparseRequests.lean).
  * Residual11(B) := Residual4(B) and not Class11(B); Residual4(B) := test4(B/144) = false
    (OneFamilyStepBridge.lean, TriplingFullHorizonResidual.lean).
  * test4(k) = test(k) || fullPair(k); test = extended || pairSearch;
    extended = improved || (forwardCheck B B && shortAncestor B (9B-1));
    improved = (forwardCheck B B || bank B B) && (forwardCheck B (9B-1) || bank B (6B-1)).
  * search(B, fuel, x) (TriplingShortAncestorResidual.search) is backward BFS from x:
    preimages 2x and (2x-1)/3 if x % 3 = 2, success = reach y with 0 < y and
    196609*y <= B.  search_iff: search B t x = true <-> exists paid y, j <= t,
    shortcutStep^[j] y = x.  We replay it by the equivalent FORWARD sweep:
    for every paid y (196609*y <= B), walk T^j(y), j <= t, and record the
    smallest y reaching each value.  Identical set, O(Bnd * t) instead of
    exponential backward BFS.
  * forwardCheck(B, x): forward orbit of x hits a paid label within log2(B)+2 steps.
  * bank(B, Z): the exact word bank (TriplingExactWordDecision.bank).

New computation (this method):
  BC-L (extended label search): the same label mechanism as test4's search, but
    with the depth horizon extended from log2(B)+1 (~31) to D in {40,48,64,96,128}.
    A survivor b is REMOVED-L at depth D iff both arms b and 9b-1 are reached
    from a paid label (196609*y <= b) within D shortcut steps.
  BC-S / BC-G (sparse / gate-free node in the backward tree): a survivor b is
    REMOVED-S iff some y in its depth-D backward tree satisfies y in S, y < b
    (so Q(y) is available from Below at b), and the second arm connects:
    either the forward orbits of 9b-1 and 9y-1 meet (pair coalescence), or
    both 9b-1 and 9y-1 are label-paid (paid1).  REMOVED-G is the same with
    y in GateFree = {81044074, 112396906} (Q(y) certified with no Below, so
    no y < b condition).  The falsification caps the paid-node set: the 47
    AdjacentPaid b-values are already in S, so they add nothing beyond S;
    the falsification blocks the (false) enlargement "every survivor's b0 in S".

Scope: the 13 adjacent progressions, window t < 2000 (26,000 j-values), i.e.
the 269 live cases (47 paid, 222 survivors) of rank-gate-set-difference-2026-12-10.
Counts in this window are measurements, not proved densities; the falsification
(j = 640) and every per-case certificate below are exact.

Usage: python3 scripts/backward_m6_residual_closure.py /path/to/TriplingMersenneSupport.lean
"""
import argparse
import hashlib
import math
import re
import sys
from pathlib import Path

ALPHABET = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"
DIGEST = "43684ded9aca61364c806e8d2e063adb014675841b922bb61547d91ecd30a1e5"
ADJACENT = [(7, 8), (5, 16), (24, 32), (9, 32), (0, 64), (1, 64), (112, 128),
            (4, 128), (17, 128), (16, 256), (100, 256), (246, 256), (241, 256)]
GATE_FREE = (81044074, 112396906)  # parents of j=17587, j=24391 (PR #11)
K_LABEL = 196609

# ---------------------------------------------------------------- decoder (PR #11, unchanged)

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

# ---------------------------------------------------------------- Collatz primitives

def T(n):
    """Shortcut step: n/2 if even else (3n+1)/2."""
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

def drops(n):
    """drops n (Nat.size n) n: True iff the shortcut orbit of n drops below n
    within bit_length(n) steps.  False = source survives."""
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
    """S(c) via sparse_iff: exists a ray hitting c with surviving source.
    Returns (ray_index, t, source) of the first witness, else None."""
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
    """j < limit with base + stride*j in S (exact; same as PR #11)."""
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

# ---------------------------------------------------------------- test4 replay

def forward_check(B, x):
    """ResistantTwoBlockNative.forwardCheck: forward orbit of x hits a paid
    label (196609*u <= B) within log2(B)+2 steps (j < log2+2)."""
    lim = B.bit_length() + 1  # j ranges over List.range (B.log2+2)
    v = x
    for _ in range(lim):
        if 0 < v and K_LABEL * v <= B:
            return True
        v = T(v)
    return False

def bank(B, Z):
    """TriplingExactWordDecision.bank: exists d,h <= (B+1).log2 with atPair."""
    H = (B + 1).bit_length()  # (B+1).log2 + 1 values 0..log2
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
    """M[value] = smallest paid y (1 <= y <= max_bnd) with T^j(y) = value for
    some j <= depth.  Forward replay of search/shortAncestor."""
    M = {}
    for y in range(1, max_bnd + 1):
        v = y
        for _ in range(depth + 1):
            if v not in M:
                M[v] = y
            v = T(v)
    return M

def test4_replay(B, M31):
    """test4(k) for B = 10+144k, using the depth-31 sweep M31.
    Returns (test4, parts dict)."""
    k = (B - 10) // 144
    fcB = forward_check(B, B)
    fcHi = forward_check(B, 9 * B - 1)
    bkB = bank(B, B)
    bkHi = bank(B, 6 * B - 1)
    improved = (fcB or bkB) and (fcHi or bkHi)
    bnd = B // K_LABEL
    short_hi = M31.get(9 * B - 1, 10 ** 30) <= bnd  # shortAncestor B (9B-1)
    extended = improved or (fcB and short_hi)
    sB = M31.get(B, 10 ** 30) <= bnd
    sHi = M31.get(9 * B - 1, 10 ** 30) <= bnd
    pair = sB and sHi  # pairSearch (clock = log2+1 in-window) == fullPair
    test = extended or pair
    full = sB and sHi
    return (test or full), {"fcB": fcB, "fcHi": fcHi, "bkB": bkB, "bkHi": bkHi,
                            "improved": improved, "short_hi": short_hi,
                            "extended": extended, "pair": pair, "full": full}

# ---------------------------------------------------------------- BC-S / BC-G

def bfs_below(b, D):
    """Backward tree of b (shortcut preimages) to depth D, pruned to nodes that
    can still reach a value < b: node v at depth d with rem steps left is kept
    only if v * 2**rem < b * 3**rem (optimistic all-odd shrinkage; safe).
    Returns dict value -> smallest depth."""
    best = {b: 0}
    frontier = [b]
    for d in range(D):
        rem = D - d - 1
        p2, p3 = 2 ** rem, 3 ** rem
        nxt = []
        for x in frontier:
            if x % 3 == 2:
                cands = (2 * x, (2 * x - 1) // 3)
            else:
                cands = (2 * x,)
            for v in cands:
                if v in best:
                    continue
                if v * p2 >= b * p3:
                    continue
                best[v] = d + 1
                nxt.append(v)
        frontier = nxt
        if not frontier:
            break
    return best

def fwd_orbit_set(x, L):
    """First L shortcut iterates of x (including x itself)."""
    out = set()
    v = x
    for _ in range(L):
        out.add(v)
        v = T(v)
    return out

def fwd_descent(x, bnd, F):
    """First (j, u) with T^j(x) = u <= bnd and j <= F, else None.
    (Forward replay of forwardCheck with horizon F instead of log2(B)+2.)"""
    v = x
    for j in range(F + 1):
        if 0 < v <= bnd:
            return (j, v)
        v = T(v)
    return None

def arm2_connect(b, y, M, bnd, L=3000):
    """Arm-2 connection for a paid arm-1 node y (Q(y) known, P(b)<->P(9y-1)):
    returns ('coalesce', value, steps_from_9b-1, steps_from_9y-1) if the forward
    orbits of 9b-1 and 9y-1 meet within L steps, ('labels', ...) if both 9b-1
    and 9y-1 are label-paid in the sweep M, else None."""
    A = {}
    v = 9 * b - 1
    for i in range(L):
        if v not in A:
            A[v] = i
        v = T(v)
    v = 9 * y - 1
    for i in range(L):
        if v in A:
            return ("coalesce", v, A[v], i)
        v = T(v)
    if M.get(9 * b - 1, 10 ** 30) <= bnd and M.get(9 * y - 1, 10 ** 30) <= bnd:
        return ("labels", M.get(9 * b - 1), M.get(9 * y - 1))
    return None

# ---------------------------------------------------------------- main

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("source", type=Path)
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args()
    rows = decode(args.source.read_text())
    print(f"decoded {len(rows)} rays, SHA-256 verified", flush=True)

    # --- replay: live residual on the 13 progressions, t < 2000
    live = {}   # (r, m) -> list of global j with b(j) in S, j = r + m*t, t < 2000
    for (r, m) in ADJACENT:
        ts = sparse_family(rows, 3178 + 4608 * r, 4608 * m, 2000)
        live[(r, m)] = sorted(r + m * t for t in ts)
    total_live = sum(len(v) for v in live.values())
    print(f"live S(b) on 13 progressions (t<2000): {total_live} (expect 269)")
    assert total_live == 269, total_live

    # paid subset: b0 = 298 + 432j in S
    b0hits = sparse_family(rows, 298, 432, 600000)
    paid, surv = {}, {}
    for key, js in live.items():
        paid[key] = [j for j in js if j in b0hits]
        surv[key] = [j for j in js if j not in b0hits]
    n_paid = sum(len(v) for v in paid.values())
    n_surv = sum(len(v) for v in surv.values())
    print(f"paid {n_paid} (expect 47); survivors {n_surv} (expect 222)")
    assert (n_paid, n_surv) == (47, 222)
    for key in ADJACENT:
        print(f"  j={key[0]}+{key[1]}t: S={len(live[key])} paid={len(paid[key])} surv={len(surv[key])}")

    # --- Class11 check: b = 10+144*(12374+19683t) needs k = 12374 mod 19683;
    # b(j) = 3178+4608j -> k = 22+32j.  32j = 12352 mod 19683 -> j = 386 mod 19683.
    inv32 = pow(32, -1, 19683)
    j_class11 = (12352 * inv32) % 19683
    print(f"Class11 needs j = {j_class11} mod 19683")
    all_live_j = [j for js in live.values() for j in js]
    assert all(j % 19683 != j_class11 for j in all_live_j)
    print("Class11 = False on all 269 live cases (Residual11 = Residual4 here)")

    # --- test4 replay at depth 31 (fullPair horizon)
    surv_b = {}
    for key, js in surv.items():
        for j in js:
            surv_b[j] = 3178 + 4608 * j
    max_bnd = max(b // K_LABEL for b in surv_b.values())
    M31 = min_y_sweep(max_bnd, 31)
    n_test4_true = 0
    for j, b in surv_b.items():
        t4, parts = test4_replay(b, M31)
        assert parts["bkB"] is False and parts["bkHi"] is False, (j, b, parts)
        if t4:
            n_test4_true += 1
    print(f"test4 replay: {n_test4_true}/222 survivors have test4=True (expect 0); "
          f"bank=False everywhere in-window")
    assert n_test4_true == 0

    # --- BC-L ladder: extended label search at depths 40..128
    print("BC-L ladder (both arms label-paid within D steps):")
    bc_l = {}
    for D in (40, 48, 64, 96, 128):
        M = min_y_sweep(max_bnd, D) if D != 31 else M31
        removed = []
        for j, b in surv_b.items():
            bnd = b // K_LABEL
            if M.get(b, 10 ** 30) <= bnd and M.get(9 * b - 1, 10 ** 30) <= bnd:
                removed.append(j)
        bc_l[D] = removed
        print(f"  D={D}: removed {len(removed)}/222  {removed[:12]}")
    print("BC-L done", flush=True)

    # --- BC-F: extended FORWARD descent (extends Principia's forwardCheck horizon
    # log2(B)+2 to F steps).  Arm paid iff its forward orbit hits u with
    # 196609*u <= b; both arms paid -> Q(b) via interval + labels (same lemmas
    # as pays_forward, longer horizon; certificate = explicit (j, u) per arm).
    print("BC-F extended forward-descent scan:")
    bc_f = {}
    for F in (200, 500, 2000):
        removed = []
        details = {}
        for j, b in sorted(surv_b.items()):
            bnd = b // K_LABEL
            d1 = fwd_descent(b, bnd, F)
            d2 = fwd_descent(9 * b - 1, bnd, F)
            if d1 is not None and d2 is not None:
                removed.append(j)
                details[j] = [d1, d2]
        bc_f[F] = {"removed": removed, "details": details}
        print(f"  F={F}: removed {len(removed)}/222")
    print("BC-F done", flush=True)

    # --- BC-S / BC-G: backward tree to depth D, seeking S-nodes < b / gate-free nodes
    print("BC-S/BC-G backward-tree scan:")
    bc_s = {}
    bc_g = {}
    mod4_bad = []
    nodes_below_total = 0
    M64 = min_y_sweep(max_bnd, 64)
    for D in (48, 64):
        rem_s, rem_g, arm1_only = [], [], []
        for j, b in sorted(surv_b.items()):
            tree = bfs_below(b, D)
            below = [v for v in tree if v < b]
            nodes_below_total += len(below)
            if any(v % 4 != 3 for v in below):
                mod4_bad.append((j, b, D, [v for v in below if v % 4 != 3][:5]))
            prof = [v for v in below if v % 144 == 10]
            s_nodes = [(v, in_sparse(rows, v)) for v in prof]
            s_nodes = [(v, w) for v, w in s_nodes if w]
            bnd = b // K_LABEL
            for (y, w) in s_nodes:
                arm2 = arm2_connect(b, y, M64, bnd)
                (rem_s if arm2 else arm1_only).append([j, b, [[y, list(w)]], arm2])
            gf = [v for v in tree if v in GATE_FREE]
            for y in gf:
                arm2 = arm2_connect(b, y, M64, bnd)
                (rem_g if arm2 else arm1_only).append([j, b, y, arm2])
        bc_s[D] = rem_s
        bc_g[D] = rem_g
        print(f"  D={D}: BC-S removed {len(rem_s)}/222; BC-G removed {len(rem_g)}/222; "
              f"arm-1-only (blocked at arm 2): {len(arm1_only)}")
    print(f"  total nodes<b across all (D=48,64) scans: {nodes_below_total}; "
          f"mod-4 violations (node<b with v%4!=3): {len(mod4_bad)} {mod4_bad[:3]}")

    # --- BC-G forward check: are any survivors on the forward orbit of a gate-free parent?
    gf_hits = []
    for g in GATE_FREE:
        orb = fwd_orbit_set(g, 5000)
        for j, b in sorted(surv_b.items()):
            if b in orb:
                gf_hits.append((g, j, b))
    print(f"gate-free forward-orbit hits on survivors (5000 steps): {gf_hits}")

    if args.out:
        import json
        args.out.write_text(json.dumps({
            "live_per_prog": {f"{r}+{m}t": len(v) for (r, m), v in live.items()},
            "paid_per_prog": {f"{r}+{m}t": len(v) for (r, m), v in paid.items()},
            "survivors": {f"{r}+{m}t": v for (r, m), v in surv.items()},
            "bc_l": {str(d): v for d, v in bc_l.items()},
            "bc_f": {str(f): {"removed": v["removed"],
                              "details": {str(j): det for j, det in v["details"].items()}}
                     for f, v in bc_f.items()},
            "bc_s": {str(d): v for d, v in bc_s.items()},
            "bc_g": {str(d): v for d, v in bc_g.items()},
            "mod4_violations": [[j, b, d, vs] for j, b, d, vs in mod4_bad],
            "nodes_below_total_D48_D64": nodes_below_total,
            "gate_free_forward_hits": gf_hits,
        }, indent=1))
        print(f"wrote {args.out}")

if __name__ == "__main__":
    main()
