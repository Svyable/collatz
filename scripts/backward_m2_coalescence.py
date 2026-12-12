#!/usr/bin/env python3
"""Backward M2: uniform coalescence rules from pattern pairs + numeric sweep.

Shortcut Collatz map T(n) = n/2 (n even), (3n+1)/2 (n odd).

Core lemma (pattern-pair meeting rule).  A length-s pattern pi (sequence of
E/O steps) sends x to (3^a x + c(pi)) / 2^s, where a = #odd steps and c(pi)
depends only on the pattern.  Two rays x and x-d meet after patterns
(pi1, pi2) with the SAME (a, s) iff c(pi2) - c(pi1) = 3^a * d.
  d = -1 : adjacent pair (x, x+1)  -- the Profile214 Adjacent family.
  d >= 1 : smaller partner (x, x-d) -- coalescence with a downhill move
           between orbits; the meeting point may exceed both starts.

This script:
  (1) enumerates all pattern pairs with s <= S, for d = -1 (adjacent) and
      d >= 1 (smaller partners), computes the exact residue classes
      (x mod 2^s) where both patterns are legal, and the union coverage
      of residues mod 2^16;
  (2) runs a numeric sweep: for each n <= N, the smallest m < n and the
      largest m < n whose orbit meets n's orbit within D steps
      (meeting point anywhere), to cross-check the affine rules.

Status: computational evidence only.  No Lean certification is claimed.
Reproduce: python3 scripts/backward_m2_coalescence.py [subcommand] [opts]
"""
import argparse
import json
import sys
from collections import defaultdict

INV6561 = None  # 6561^{-1} mod 2^s, computed per s


def T(x):
    return (3 * x + 1) // 2 if x & 1 else x // 2


# ---------------------------------------------------------------- patterns
# A pattern is a bitmask: bit k (0-based, LSB = first step) = 1 iff step k is O.
# Appending a step at the end: E keeps (a, c); O sends (a, c) -> (a+1, 3c+2^s).

def build_patterns(S):
    """Return dict s -> list of (mask, a, c) for all patterns of length s."""
    out = {0: [(0, 0, 0)]}
    for s in range(1, S + 1):
        prev = out[s - 1]
        cur = []
        p2 = 1 << (s - 1)
        for mask, a, c in prev:
            cur.append((mask, a, c))                    # append E
            cur.append((mask | p2, a + 1, 3 * c + p2))  # append O
        out[s] = cur
    return out


def parity_mask(x0, s):
    """Bitmask of parities of T^0..T^(s-1) applied to x0 (bit k = parity of k-th iterate)."""
    m = 0
    v = x0
    for k in range(s):
        if v & 1:
            m |= 1 << k
            v = (3 * v + 1) // 2
        else:
            v //= 2
    return m


def legal_sets(s):
    """Return dict mask -> set of x0 in [0, 2^s) whose s-step parity pattern is mask."""
    d = defaultdict(set)
    for x0 in range(1 << s):
        d[parity_mask(x0, s)].add(x0)
    return d


# ---------------------------------------------------------------- pairs

def find_pairs(pats, S, d_values):
    """Find (s, a, d, pi1, pi2) with c2 - c1 = 3^a * d.

    pats: output of build_patterns. d_values: iterable of partner offsets
    (negative = partner above, positive = partner below).
    """
    res = []
    pow3 = [3 ** a for a in range(S + 1)]
    for s in range(1, S + 1):
        by_a = defaultdict(lambda: defaultdict(list))
        for mask, a, c in pats[s]:
            by_a[a][c].append(mask)
        for a, by_c in by_a.items():
            t = pow3[a]
            for c1, masks1 in by_c.items():
                for d in d_values:
                    c2 = c1 + t * d
                    masks2 = by_c.get(c2)
                    if not masks2:
                        continue
                    for m1 in masks1:
                        for m2 in masks2:
                            res.append((s, a, d, m1, m2))
    return res


def legal_x0(s, pi1, pi2, d, lsets):
    """Residues x0 mod 2^s where pi1 is legal on x0 and pi2 is legal on x0-d."""
    mod = 1 << s
    s1 = lsets.get(pi1, set())
    s2 = lsets.get(pi2, set())
    if not s1 or not s2:
        return frozenset()
    shifted = {(y + d) % mod for y in s2}
    return frozenset(s1 & shifted)


def fmt_mask(mask, s):
    return "".join("O" if (mask >> k) & 1 else "E" for k in range(s))


# ---------------------------------------------------------------- coverage

def union_coverage(cylinders, S):
    """cylinders: iterable of (s, x0). Return #covered residues mod 2^S."""
    covered = bytearray(1 << S)
    for s, x0 in cylinders:
        step = 1 << s
        for r in range(x0, 1 << S, step):
            covered[r] = 1
    return sum(covered)


def cmd_pairs(args):
    S = args.max_s
    pats = build_patterns(S)
    print(f"patterns built to s={S}", file=sys.stderr)
    # --- adjacent: d = -1
    adj = find_pairs(pats, S, [-1])
    print(f"adjacent pattern pairs (d=-1), s<={S}: {len(adj)}")
    # --- smaller partners: d >= 1
    part = find_pairs(pats, S, range(1, args.max_d + 1))
    print(f"smaller-partner pattern pairs (1<=d<={args.max_d}), s<={S}: {len(part)}")
    # legality + coverage, per s
    adj_cyl = []
    part_cyl = []          # (s, x0, d)
    adj_rows = []
    part_rows = []
    for s in range(1, S + 1):
        lsets = legal_sets(s)
        for (ss, a, d, m1, m2) in adj:
            if ss != s:
                continue
            lx = legal_x0(s, m1, m2, d, lsets)
            if lx:
                adj_rows.append(dict(s=s, a=a, d=d, pi1=fmt_mask(m1, s),
                                     pi2=fmt_mask(m2, s), classes=len(lx)))
                adj_cyl.extend((s, x0) for x0 in lx)
        for (ss, a, d, m1, m2) in part:
            if ss != s:
                continue
            lx = legal_x0(s, m1, m2, d, lsets)
            if lx:
                part_rows.append(dict(s=s, a=a, d=d, pi1=fmt_mask(m1, s),
                                      pi2=fmt_mask(m2, s), classes=len(lx)))
                part_cyl.extend((s, x0, d) for x0 in lx)
        print(f"  s={s}: adjacent rows {sum(1 for r in adj_rows if r['s']==s)}, "
              f"partner rows {sum(1 for r in part_rows if r['s']==s)}", file=sys.stderr)
    cov_adj = union_coverage(adj_cyl, 16) if S >= 1 else 0
    print(f"ADJACENT union coverage of j mod 2^16 (s<={S}): {cov_adj}/65536 = {cov_adj/65536:.4f}")
    # partner coverage of x residues mod 2^16
    cov_part = union_coverage([(s, x0) for (s, x0, d) in part_cyl], 16)
    print(f"PARTNER union coverage of x mod 2^16 (s<={S}, d<={args.max_d}): "
          f"{cov_part}/65536 = {cov_part/65536:.4f}")
    # minimal d per x-residue mod 2^16
    best = {}
    for (s, x0, d) in part_cyl:
        step = 1 << s
        for r in range(x0, 1 << 16, step):
            if r not in best or d < best[r]:
                best[r] = d
    from collections import Counter
    print("minimal-partner-distance histogram over covered x mod 2^16:")
    print(dict(sorted(Counter(best.values()).items())))
    print(f"residues with NO smaller-partner witness (s<={S}, d<={args.max_d}): "
          f"{65536 - len(best)}")
    if args.out:
        with open(args.out, "w") as f:
            json.dump(dict(adjacent_rows=adj_rows, partner_rows=part_rows,
                           coverage_adjacent_2_16=cov_adj,
                           coverage_partner_2_16=cov_part,
                           uncovered_partner_2_16=65536 - len(best),
                           best_d_by_x_mod_2_16=[best.get(r, -1) for r in range(65536)]),
                      f, indent=2)
        print(f"wrote {args.out}")


# ---------------------------------------------------------------- numeric sweep

def cmd_sweep(args):
    N, D = args.N, args.depth
    # best_min[v] = (smallest m, steps_m) reaching v within D steps, m processed so far
    # best_max[v] = (largest m, steps_m) reaching v within D steps, m processed so far
    best_min = {}
    best_max = {}
    rows = []
    no_wit = 0
    on_orbit = 0
    for n in range(1, N + 1):
        # orbit of n, D steps
        orb = []
        v = n
        for k in range(D + 1):
            orb.append(v)
            v = T(v)
        orbset = set(orb)
        m_min, v_min, k_n_min, k_m_min = None, None, None, None
        m_max, v_max, k_n_max, k_m_max = None, None, None, None
        for k_n, v in enumerate(orb):
            e = best_min.get(v)
            if e is not None and (m_min is None or e[0] < m_min):
                m_min, k_m_min, v_min, k_n_min = e[0], e[1], v, k_n
            e2 = best_max.get(v)
            if e2 is not None and (m_max is None or e2[0] > m_max):
                m_max, k_m_max, v_max, k_n_max = e2[0], e2[1], v, k_n
        if m_min is None:
            no_wit += 1
            rows.append(dict(n=n, m_min=None, m_max=None))
        else:
            if m_min in orbset:
                on_orbit += 1
            rows.append(dict(n=n, m_min=m_min, d_min=n - m_min, meet_min=v_min,
                             steps_n_min=k_n_min, steps_m_min=k_m_min,
                             m_max=m_max, d_max=n - m_max, meet_max=v_max,
                             steps_n_max=k_n_max, steps_m_max=k_m_max))
        # insert n's orbit for future (smaller) queries
        for k_n, v in enumerate(orb):
            if v not in best_min:
                best_min[v] = (n, k_n)
            best_max[v] = (n, k_n)
        if n % 200000 == 0:
            print(f"  ... n={n} no_witness_so_far={no_wit}", file=sys.stderr)
    print(f"N={N} D={D}: no smaller witness: {no_wit}; "
          f"min-witness on n's own orbit: {on_orbit}")
    from collections import Counter
    print("d_min histogram (top 20):",
          dict(Counter(r["d_min"] for r in rows if r["m_min"] is not None).most_common(20)))
    print("d_max histogram (top 20):",
          dict(Counter(r["d_max"] for r in rows if r["m_min"] is not None).most_common(20)))
    print("m_min histogram (top 20):",
          dict(Counter(r["m_min"] for r in rows if r["m_min"] is not None).most_common(20)))
    if args.out:
        with open(args.out, "w") as f:
            json.dump(rows, f)
        print(f"wrote {args.out}")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("pairs")
    p.add_argument("--max-s", type=int, default=16)
    p.add_argument("--max-d", type=int, default=128)
    p.add_argument("--out", default="")
    p.set_defaults(fn=cmd_pairs)
    p = sub.add_parser("sweep")
    p.add_argument("--N", type=int, default=1000000)
    p.add_argument("--depth", type=int, default=16)
    p.add_argument("--out", default="")
    p.set_defaults(fn=cmd_sweep)
    args = ap.parse_args()
    args.fn(args)


if __name__ == "__main__":
    main()
