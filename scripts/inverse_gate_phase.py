#!/usr/bin/env python3
"""Exact finite inverse-phase scan; not a proof of residual membership.

Input: pinned TriplingMersenneSupport.lean from Principia PR #8.
The decoder checks the published SHA-256. No third-party packages.
The scan uses each parent's native binary-length horizon and never
enlarges it; each candidate is the first dyadic phase of an orbit vertex.
"""
import argparse
import json
from pathlib import Path
from principia_gate_free import decode, sparse_family


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def orbit(x, horizon):
    out = [x]
    for _ in range(horizon):
        out.append(step(out[-1]))
    return out


def scan(rows, limit):
    parents = sparse_family(rows, 3178, 4608, limit)
    sparse_indices = sparse_family(rows, 10, 144, 22+32*limit)
    phases = {r: next(d for d in range(18) if (2**d*r) % 27 == 2)
              for r in range(27) if r % 3}
    hits, seeds, alternative_seeds = [], 0, 0
    parents_with_seeds, parents_with_alternatives = set(), set()
    tested = 0
    for j in sorted(parents):
        B = 3178+4608*j
        H = B.bit_length()
        lo, hi = orbit(B, H), orbit(9*B-1, H)
        right = {v: i for i, v in reversed(list(enumerate(hi)))}
        if set(lo) & set(hi):
            continue
        tested += 1
        seen = set()
        for a, n in enumerate(lo):
            if n % 3 == 0:
                continue
            d = phases[n % 27]
            x = 2**d*n
            k = (x-2)//27
            c = 10+144*k
            if c >= B or k not in sparse_indices or c in seen:
                continue
            seen.add(c)
            seeds += 1
            parents_with_seeds.add(j)
            alternate = c != 298+432*j
            if alternate:
                alternative_seeds += 1
                parents_with_alternatives.add(j)
            assert 3*c+2 == 16*x
            assert orbit(c, 4)[-1] == x
            assert orbit(9*c-1, 4)[-1] == 81*x-10
            for r, z in enumerate(orbit(81*x-10, H)):
                if z in right:
                    hits.append(dict(j=j, B=B, a=a, n=n, d=d, k=k, c=c,
                                     r=r, s=right[z], z=z, alternate=alternate))
                    break
    return dict(limit=limit, sparse_parents=len(parents),
                without_direct_meeting=tested, paid_seeds=seeds,
                parents_with_seeds=len(parents_with_seeds),
                alternative_seeds=alternative_seeds,
                parents_with_alternatives=len(parents_with_alternatives),
                alternate_bridge_hits=sum(h["alternate"] for h in hits),
                hits=hits)


def composition_scan(rows, limit):
    """Replay sequential and opposed phase paths after one-hop exclusion."""
    parents = sparse_family(rows, 3178, 4608, limit)
    sparse_indices = sparse_family(rows, 10, 144, 22+32*limit)
    phases = {r: next(d for d in range(18) if (2**d*r) % 27 == 2)
              for r in range(27) if r % 3}

    def gates(start, B, H):
        seen = set()
        for a, n in enumerate(orbit(start, H)):
            if n % 3 == 0:
                continue
            d = phases[n % 27]
            x = 2**d*n
            k = (x-2)//27
            c = 10+144*k
            if c >= B or k not in sparse_indices or c in seen:
                continue
            seen.add(c)
            yield c, 81*x-10

    stats = dict(parents_after_forward_one_hop_exclusion=0,
                 sequential_pairs=0, sequential_hits=0,
                 opposed_pairs=0, opposed_hits=0, reverse_hits=0)
    for j in sorted(parents):
        B = 3178+4608*j
        H = B.bit_length()
        L, R = set(orbit(B, H)), set(orbit(9*B-1, H))
        if L & R:
            continue
        first = list(gates(B, B, H))
        if any(set(orbit(z, H)) & R for _, z in first):
            continue
        stats["parents_after_forward_one_hop_exclusion"] += 1
        second = list(gates(9*B-1, B, H))
        for _, z in second:
            stats["reverse_hits"] += bool(set(orbit(z, H)) & L)
        for c, z in first:
            for c2, z2 in gates(z, B, H):
                if c == c2:
                    continue
                stats["sequential_pairs"] += 1
                stats["sequential_hits"] += bool(set(orbit(z2, H)) & R)
            for c2, z2 in second:
                if c == c2:
                    continue
                stats["opposed_pairs"] += 1
                stats["opposed_hits"] += bool(set(orbit(z, H)) & set(orbit(z2, H)))
    return stats


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--limit", type=int, default=20000)
    args = parser.parse_args()
    if args.limit <= 0:
        parser.error("limit must be positive")
    rows = decode(args.source.read_text())
    result = scan(rows, args.limit)
    result["compositions"] = composition_scan(rows, args.limit)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
