#!/usr/bin/env python3
"""Backward M2 (a+c chain): close surviving bridge classes via coalescence.

Chain lemma.  Let z be a bridge parameter (z = 2 mod 3) and d = 0 mod 3,
d >= 3.  If
  (i)   the orbit of z meets the orbit of z-d, and
  (ii)  the orbit of 6z+1 meets the orbit of 6(z-d)+1 = 6z+1-6d,
then B(z) holds: z ~ z-d ~ 6(z-d)+1 ~ 6z+1, where B(z-d) holds by least
failure (z-d < z, z-d = 2 mod 3).  Meetings (i),(ii) are instances of the
pattern-pair coalescence rule (backward_m2_coalescence.py): x meets x-d'
iff some pattern pair (pi1,pi2) with c(pi2)-c(pi1) = 3^a*d' is legal on
(x, x-d').

This script recomputes, for s <= S and d' = 0 mod 3, d' <= DMAX, the exact
set of x residues mod 2^16 covered by a rule of offset d', then tests the
chain on the surviving frontier S_r (z = 27*2^r*(4s+d) - 1, r >= 4, g >= 2)
and reports the fraction of S closed per r and in total
(S_r has share 2^-(r-3) of S).

Status: computational evidence only.  No Lean certification is claimed.
Reproduce: python3 scripts/backward_m2_chain.py [--max-s 16] [--dmax 768]
"""
import argparse
import json
import sys
from collections import defaultdict

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from backward_m2_coalescence import build_patterns, legal_sets, legal_x0


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--max-s", type=int, default=16)
    ap.add_argument("--dmax", type=int, default=768)
    ap.add_argument("--rmax", type=int, default=9)
    ap.add_argument("--out", default="")
    args = ap.parse_args()
    S, DMAX = args.max_s, args.dmax
    pats = build_patterns(S)
    pow3 = [3 ** a for a in range(S + 1)]
    # bitset[d] : bytearray over x mod 2^16, 1 iff a rule of offset d covers x
    bitset = {d: bytearray(1 << 16) for d in range(3, DMAX + 1, 3)}
    for s in range(1, S + 1):
        lsets = legal_sets(s)
        by_a = defaultdict(lambda: defaultdict(list))
        for mask, a, c in pats[s]:
            by_a[a][c].append(mask)
        for a, by_c in by_a.items():
            t = pow3[a]
            for c1, masks1 in by_c.items():
                for d in range(3, DMAX + 1, 3):
                    c2 = c1 + t * d
                    masks2 = by_c.get(c2)
                    if not masks2:
                        continue
                    for m1 in masks1:
                        for m2 in masks2:
                            lx = legal_x0(s, m1, m2, d, lsets)
                            if not lx:
                                continue
                            bs = bitset[d]
                            step = 1 << s
                            for x0 in lx:
                                for r in range(x0, 1 << 16, step):
                                    bs[r] = 1
        print(f"  s={s} done", file=sys.stderr, flush=True)
    cov = {d: sum(bs) for d, bs in bitset.items()}
    print("per-offset coverage of x mod 2^16 (d = 0 mod 3):")
    print({d: cov[d] for d in sorted(cov) if cov[d]})
    # chain test on S_r
    total = 0.0
    per_r = {}
    for r in range(4, args.rmax + 1):
        dd = 3 if r % 2 == 0 else 1
        Az, Bz = 27 * 2 ** (r + 2), 27 * 2 ** r * dd - 1
        closed = 0
        N = 1 << 16
        for sp in range(N):
            z = (Az * sp + Bz) % (1 << 16)
            w = (6 * Az * sp + 6 * Bz + 1) % (1 << 16)
            ok = False
            for d in range(3, DMAX // 6 + 1, 3):
                if bitset[d][z] and bitset[6 * d][w]:
                    ok = True
                    break
            if ok:
                closed += 1
        frac = closed / N
        per_r[r] = frac
        total += (2.0 ** (-(r - 3))) * frac
        print(f"r={r}: chain closes {closed}/{N} = {frac:.4f} of S_r", flush=True)
    print(f"TOTAL fraction of surviving frontier S closed by the chain: {total:.4f}")
    print(f"(shares: S_r is 2^-(r-3) of S; residual uncovered = {1 - total:.4f})")
    if args.out:
        with open(args.out, "w") as f:
            json.dump(dict(per_offset_coverage=cov, per_r=per_r,
                           total_closed=total), f, indent=2)
        print("wrote", args.out)


if __name__ == "__main__":
    main()
