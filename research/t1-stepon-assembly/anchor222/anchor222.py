#!/usr/bin/env python3
"""Anchor minimax on the pinned residual: the 222 M1 survivors.

Pinned model (exact labels; computational, not Lean, not a
Residual11 discharge):
  * Query pair (B, 9B-1), B = 3178 + 4608j from
    ../../m1-direct-profile/upstream-m1-survivors.tsv (222 rows).
  * Anchor: c = 10 (mod 144), S(c) (ray table in ../PaidMach.lean),
    c < B STRICT (sparse rank V(c) = c < B licenses Q(c) via Below).
  * Join edge: radius-48 shortcut-map balls of two arm endpoints
    intersect (each leg clock <= 48).
  * Paid edge: crosses an anchor pair (c, 9c-1); cost = c.
  * Path must alternate join/paid (no free clock reset by transiting
    an endpoint without crossing its pair); starts with a join from
    B, ends with a join to 9B-1 (or direct join, 0 anchors).
  * Minimax cost = max anchor on path (pay max, not sum);
    tie-break fewest anchors.

Exact over ALL anchors c < B (one scan pass, scan.c):
  direct, <=1 anchor, <=2 anchors (frontier join relation),
  frontier-empty obstruction, affine single-anchor line support.
Universe-restricted recursive minimax (minimax.c): anchors with
  c = 10 + 144k, k < K (default 50000; --K 200000 for sensitivity).
  "None in universe" is not an obstruction.

Usage: python3 anchor222.py [--K 50000]
"""
import argparse, csv, math, re, struct, subprocess, sys, tempfile
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent

def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

def ball(x, cap=48):
    s = set()
    for _ in range(cap + 1):
        s.add(x); x = T(x)
    return s

def survives(n):
    x = n
    for _ in range(n.bit_length() + 1):
        if 0 < x < n:
            return False
        x = T(x)
    return True

def load_rays():
    mach = (ROOT / "PaidMach.lean").read_text()
    chunks = re.findall(
        r"def raysChunk(\d+) : List \(Nat × Nat × Nat × Nat\) := \[(.*?)\n  \]",
        mach, re.S)
    rays = []
    for _, body in sorted(chunks, key=lambda x: int(x[0])):
        rays += [tuple(map(int, m)) for m in
                 re.findall(r"\((\d+), (\d+), (\d+), (\d+)\)", body)]
    assert len(rays) == 18822, len(rays)
    return rays

def inS(rays, c):
    return any(c >= b and (c - b) % d == 0 and survives(n + s * ((c - b) // d))
               for (n, s, b, d) in rays)

def s_anchors_below(rays, cmax):
    """All S(c), c = 10 mod 144, c <= cmax, by ray enumeration."""
    out = set()
    for (n, s, b, d) in rays:
        if b > cmax:
            continue
        g = math.gcd(d, 144)
        if (10 - b) % g:
            continue
        mm = 144 // g
        rhs = ((10 - b) // g) % mm
        t = (rhs * pow(d // g, -1, mm)) % mm if mm > 1 else 0
        while b + d * t <= cmax:
            c = b + d * t
            if c >= 10 and survives(n + s * t):
                out.add(c)
            t += mm
    return sorted(out)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--K", type=int, default=50000)
    args = ap.parse_args()
    rays = load_rays()
    rows = list(csv.DictReader(
        open(ROOT / ".." / "m1-direct-profile" / "upstream-m1-survivors.tsv"),
        delimiter="\t"))
    assert len(rows) == 222
    Bs = [int(r["b"]) for r in rows]
    assert all(B == 3178 + 4608 * int(r["j"]) for B, r in zip(Bs, rows))

    # Canonical affine anchor b0 = 298 + 432j: license check.
    sB = sum(inS(rays, B) for B in Bs)
    sb0 = sum(inS(rays, int(r["b0"])) for r in rows)
    print(f"S(B) {sB}/222   S(b0) {sb0}/222")
    assert (sB, sb0) == (222, 0)

    with tempfile.TemporaryDirectory() as td:
        td = Path(td)
        (td / "rays.tsv").write_text(
            "".join(f"{n} {s} {b} {d}\n" for n, s, b, d in rays))
        (td / "queries.txt").write_text("".join(f"{B}\n" for B in Bs))
        subprocess.run(["cc", "-O2", "-w", "-o", td / "scan", HERE / "scan.c"],
                       check=True)
        hits_txt = subprocess.run(
            [td / "scan", td / "rays.tsv", td / "queries.txt"],
            check=True, capture_output=True, text=True).stdout

        # --- exact analysis from hits ---
        front = defaultdict(set)   # (B,qarm) -> {(c,side)}
        hitset = defaultdict(set)  # (B,c) -> {(side,qarm)}
        for line in hits_txt.splitlines():
            B, c, side, qarm, ca, cq, p = map(int, line.split())
            front[(B, qarm)].add((c, side))
            hitset[(B, c)].add((side, qarm))
        direct = {B for B in Bs if ball(B) & ball(9 * B - 1)}
        single = defaultdict(list)
        for (B, c), s in hitset.items():
            if ((0, 0) in s and (1, 1) in s) or ((0, 1) in s and (1, 0) in s):
                single[B].append(c)
        le2 = {}
        for B in Bs:
            idx = defaultdict(list)
            for c2, side2 in front[(B, 1)]:
                other = (9 * c2 - 1) if side2 == 0 else c2
                for p in ball(other):
                    idx[p].append(c2)
            best = None
            for c1, side1 in front[(B, 0)]:
                other = (9 * c1 - 1) if side1 == 0 else c1
                cand = set()
                for p in ball(other):
                    cand.update(idx.get(p, ()))
                for c2 in cand:
                    if c2 != c1 and (best is None or max(c1, c2) < best[0]):
                        best = (max(c1, c2), c1, c2)
            le2[B] = best
        le2set = {B for B, v in le2.items() if v}
        frontR_empty = {B for B in Bs if not front[(B, 1)]}
        print(f"exact direct {len(direct)}/222  <=1 anchor {len(single)}/222  "
              f"<=2 anchors {len(le2set)}/222  "
              f"union {len(direct | set(single) | le2set)}/222")
        print(f"exact obstruction in model: no S anchor joins B_R ball "
              f"(frontR empty, not direct): "
              f"{len(frontR_empty - direct)}/222")
        assert len(direct) == 5 and len(single) == 44 and len(le2set) == 117
        assert len(direct | set(single) | le2set) == 121
        assert len(frontR_empty - direct) == 35

        # Affine single-anchor rules c = slope*j + intercept per family:
        # maximum support (distinct j) over all lines through pairs.
        fam = defaultdict(list)
        for r in rows:
            B, j = int(r["b"]), int(r["j"])
            for c in single.get(B, []):
                fam[(r["progression_r"], r["progression_m"])].append((j, c))
        maxsup = 0
        for pts in fam.values():
            pts = sorted(set(pts))
            for i in range(len(pts)):
                for k in range(i + 1, len(pts)):
                    j1, c1 = pts[i]; j2, c2 = pts[k]
                    if j1 == j2:
                        continue
                    slope = Fraction(c2 - c1, j2 - j1)
                    inter = Fraction(c1) - slope * j1
                    sup = len({j for j, c in pts
                               if Fraction(c) == slope * j + inter})
                    maxsup = max(maxsup, sup)
        print(f"affine single-anchor line max support per family: {maxsup}")
        assert maxsup < 3

        # --- universe-restricted recursive minimax ---
        anchors = s_anchors_below(rays, 10 + 144 * (args.K - 1))
        print(f"universe K={args.K}: {len(anchors)} S anchors")
        pid, ep_points, point_eps = {}, [], []
        for c in anchors:
            for x in (c, 9 * c - 1):
                ids, v = [], x
                for _ in range(49):
                    if v not in pid:
                        pid[v] = len(pid); point_eps.append([])
                    ids.append(pid[v]); v = T(v)
                ep_points.append(ids)
                for j in set(ids):
                    point_eps[j].append(len(ep_points) - 1)
        with open(td / "graph.bin", "wb") as f:
            f.write(struct.pack("<qq", len(anchors), len(pid)))
            f.write(struct.pack(f"<{len(anchors)}q", *anchors))
            vals = [0] * len(pid)
            for p, i in pid.items():
                vals[i] = p
            f.write(struct.pack(f"<{len(vals)}q", *vals))
            for ids in ep_points:
                f.write(struct.pack("<49i", *ids))
            off = [0]
            for lst in point_eps:
                off.append(off[-1] + len(lst))
            f.write(struct.pack(f"<{len(off)}q", *off))
            flat = [e for lst in point_eps for e in lst]
            f.write(struct.pack(f"<{len(flat)}i", *flat))
        subprocess.run(["cc", "-O2", "-w", "-o", td / "minimax",
                        HERE / "minimax.c"], check=True)
        (td / "queries_ex.txt").write_text(
            "339562\n" + "".join(f"{B}\n" for B in Bs))
        out = subprocess.run([td / "minimax", td / "graph.bin",
                              td / "queries_ex.txt"],
                             check=True, capture_output=True, text=True).stdout
        lines = [list(map(int, ln.split())) for ln in out.splitlines()]
        ex, res = lines[0], lines[1:]
        print(f"example 339562: minimax cost {ex[1]} anchors {ex[3:]}")
        assert ex[1] == 2170 and ex[2] == 1 and ex[3:] == [2170]
        solved = [r for r in res if r[1] >= 0]
        by_count = defaultdict(int)
        for r in solved:
            by_count[r[2]] += 1
        print(f"universe recursive minimax solved {len(solved)}/222 "
              f"(incl. direct), by #anchors {dict(sorted(by_count.items()))}, "
              f"none-in-universe {222 - len(solved)}")
        expected = {50000: 68, 200000: 104}
        if args.K in expected:
            assert len(solved) == expected[args.K], len(solved)
    print("ANCHOR222 OK (exact <=2 + affine negative + universe minimax; "
          "finite/computational, no Residual11 discharge claimed)")

if __name__ == "__main__":
    main()
