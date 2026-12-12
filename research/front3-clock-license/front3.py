#!/usr/bin/env python3
"""Front3 clock/license attack on the 35 cap-48 obstructed survivors
+ T1 mirror-identification computational checks.

Finite/computational only. No Collatz, Residual11, or StepOn claim.
Model pinned exactly as in anchor222 (PR #90): anchors c = 10 mod 144,
S(c) via the vendored 18,822-ray table, c < B strict, join = radius-cap
shortcut balls intersect, paid edge crosses (c, 9c-1), alternating
path, minimax cost = max anchor.

Optional: UPSTREAM_MERSENNE_SUPPORT=/path/to/TriplingMersenneSupport.lean
(from PrincipiaMathOrg/collatz-low-clocks @ 11eed2df) additionally
decodes upstream paperRequests and asserts tuple-for-tuple identity
with the vendored mirror table. Skipped when unset (CI).
"""
import csv, hashlib, os, re, statistics, subprocess, sys, tempfile
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent

def T(n): return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

def ball(x, cap=48):
    s = set()
    for _ in range(cap + 1):
        s.add(x); x = T(x)
    return s

def survives(n):
    x = n
    for _ in range(n.bit_length() + 1):
        if 0 < x < n: return False
        x = T(x)
    return True

def load_rays():
    mach = (ROOT / "t1-stepon-assembly" / "PaidMach.lean").read_text()
    chunks = re.findall(
        r"def raysChunk(\d+) : List \(Nat × Nat × Nat × Nat\) := \[(.*?)\n  \]",
        mach, re.S)
    rays = []
    for _, body in sorted(chunks, key=lambda x: int(x[0])):
        rays += [tuple(map(int, m)) for m in
                 re.findall(r"\((\d+), (\d+), (\d+), (\d+)\)", body)]
    return rays

def inS(rays, c):
    return any(c >= b and (c - b) % d == 0 and survives(n + s * ((c - b) // d))
               for (n, s, b, d) in rays)

def forward_check(B, x):
    v = x
    for _ in range(B.bit_length() + 1):  # range (log2 B + 2)
        if 0 < v and 196609 * v <= B: return True
        v = T(v)
    return False

def bank(B, Z):
    H = (B + 1).bit_length()  # log2 (B+1) + 1
    for dd in range(H):
        for h in range(H):
            u = (2**dd * Z + 1) // 3**h
            y = 2**h * u - 1
            if u > 0 and y > 0 and y + 1 == 2**h * u and \
               3**h * u == 2**dd * Z + 1 and 196609 * y <= B:
                return True
    return False

def paid_reaches(B, v, depth):
    """Exists paid y (196609y <= B) with T^j y = v, j <= depth.
    Mirror paidReaches is depth 31; upstream search at depth t is
    equivalent by upstream search_iff."""
    # reverse BFS from v: nodes at distance j are y with T^j y = v
    seen = {v}; frontier = [v]
    for _ in range(depth + 1):
        if any(0 < y and 196609 * y <= B for y in frontier):
            return True
        nxt = []
        for x in frontier:
            for y in (2 * x, (2 * x - 1) // 3 if x % 3 == 2 else None):
                if y is not None and y not in seen:
                    seen.add(y); nxt.append(y)
        frontier = nxt
    return False

def test4_mirror(B):
    fcB, fcHi = forward_check(B, B), forward_check(B, 9 * B - 1)
    bkB, bkHi = bank(B, B), bank(B, 6 * B - 1)
    sB = paid_reaches(B, B, 31); sHi = paid_reaches(B, 9 * B - 1, 31)
    return ((fcB or bkB) and (fcHi or bkHi)) or (fcB and sHi) or (sB and sHi)

def test4_upstream(B):
    """Upstream test4 (B/144) for B = 10 + 144k:
    extended || fullPair, search depth log2 B + 1."""
    fcB, fcHi = forward_check(B, B), forward_check(B, 9 * B - 1)
    bkB, bkHi = bank(B, B), bank(B, 6 * B - 1)
    depth = B.bit_length()  # log2 B + 1
    sB = paid_reaches(B, B, depth); sHi = paid_reaches(B, 9 * B - 1, depth)
    improved = (fcB or bkB) and (fcHi or bkHi)
    extended = improved or (fcB and sHi)
    return extended or (sB and sHi)

def decode_upstream(path):
    up = Path(path).read_text()
    def codebook(name):
        m = re.search(rf"def {name} : Codebook := \[(.*?)\]\n\ndef ", up, re.S)
        return [[int(x) for x in r.split(",") if x.strip()]
                for r in re.findall(r"#\[([^\]]*)\]", m.group(1))]
    sd, ss, pr, idx = [codebook(n) for n in
                       ["sourceDeltas", "sourceStrides",
                        "parentResiduals", "indexStrides"]]
    ch = re.findall(r'\((\d+),(\d+),"([^"]*)"\)',
                    up[up.index("def chunks"):up.index("private def digit")])
    def digit(c):
        if "A" <= c <= "Z": return ord(c) - 65
        if "a" <= c <= "z": return 26 + ord(c) - 97
        if "0" <= c <= "9": return 52 + ord(c) - 48
        return 62 if c == "-" else 63
    def unpack(s):
        n = 0
        for c in reversed(s): n = digit(c) + 64 * n
        return n
    def symbol(book, path_, bits):
        while True:
            if not book: return (0, bits)
            row = book[0]; code = 2 * path_ + bits % 2
            if code < len(row): return (row[code], bits // 2)
            book = book[1:]; path_ = code - len(row); bits //= 2
    paper = [(615, 576, 154, 144), (12799, 6912, 136522, 73728)]
    for count, prev, s in ch:
        count, prev, bits = int(count), int(prev), unpack(s)
        for _ in range(count):
            delta, bits = symbol(sd, 0, bits)
            s_, bits = symbol(ss, 0, bits)
            offset, bits = symbol(pr, 0, bits)
            d, bits = symbol(idx, 0, bits)
            n = max(prev + delta, 0)
            k = max((d * n // s_) + offset, 0) if s_ > 0 else 0
            paper.append((n, s_, 10 + 144 * k, 144 * d))
            prev = n
    return paper

def main():
    rays = load_rays()
    assert len(rays) == 18822, len(rays)
    assert all(b % 144 == 10 and d % 144 == 0 and d > 0 and n > 0
               for (n, s, b, d) in rays)
    h = hashlib.sha256()
    for r in rays: h.update(("%d %d %d %d\n" % r).encode())
    print(f"rays 18822, b%144=10 d%144=0 all, sha256(space-lines) {h.hexdigest()}")
    up_path = os.environ.get("UPSTREAM_MERSENNE_SUPPORT")
    if up_path:
        paper = decode_upstream(up_path)
        assert paper == rays, "paperRequests != mirror rays"
        print("upstream paperRequests decoded: IDENTICAL tuple-for-tuple, order included")
    else:
        print("upstream decode skipped (UPSTREAM_MERSENNE_SUPPORT unset)")

    rows = list(csv.DictReader(
        open(ROOT / "m1-direct-profile" / "upstream-m1-survivors.tsv"),
        delimiter="\t"))
    assert len(rows) == 222
    Bs = [int(r["b"]) for r in rows]
    b0_of = {int(r["b"]): int(r["b0"]) for r in rows}
    assert sum(inS(rays, B) for B in Bs) == 222
    assert sum(inS(rays, b0_of[B]) for B in Bs) == 0
    print("S(B) 222/222, S(b0) 0/222 (mirror inS, exact ray witnesses)")

    glue = (ROOT / "t1-stepon-assembly" / "PaidGlue.lean").read_text()
    paid = [int(x) for x in re.search(
        r"def Paid47 : List ℕ :=\s*\[(.*?)\]", glue, re.S).group(1)
        .replace("\n", " ").split(",") if x.strip()]
    gf = [int(x) for x in re.search(
        r"def GateFree2 : List ℕ := \[(.*?)\]", glue).group(1).split(",")]
    discharged = paid + gf
    assert len(paid) == 47 and len(gf) == 2
    assert all(B % 144 == 10 for B in discharged)
    assert all(inS(rays, B) for B in discharged)
    assert all(not test4_mirror(B) for B in discharged)
    assert all(not test4_upstream(B) for B in discharged)
    assert all((B - 10) // 144 % 19683 != 12374 for B in discharged)
    print("discharged 49: B%144=10, S(B), mirror test4=false, "
          "upstream test4(B/144)=false, residue != 12374 (all 49)")

    with tempfile.TemporaryDirectory() as td:
        td = Path(td)
        (td / "rays.tsv").write_text(
            "".join("%d %d %d %d\n" % r for r in rays))
        (td / "B222.txt").write_text("\n".join(map(str, Bs)) + "\n")
        subprocess.run(["cc", "-O2", "-w", "-o", td / "front3",
                        HERE / "front3.c"], check=True)
        def run(*args):
            out = subprocess.run([td / "front3", td / "rays.tsv", *args],
                                 check=True, capture_output=True, text=True)
            print(out.stderr.strip(), file=sys.stderr)
            return out.stdout

        # --- reproduce cap-48 model counts ---
        hits = run(td / "B222.txt", "hits48")
        front = defaultdict(set); hitset = defaultdict(set)
        for line in hits.splitlines():
            B, c, side, arm, ca, cq, p = map(int, line.split())
            front[(B, arm)].add((c, side)); hitset[(B, c)].add((side, arm))
        direct = {B for B in Bs if ball(B) & ball(9 * B - 1)}
        single = defaultdict(list)
        for (B, c), s in hitset.items():
            if ((0, 0) in s and (1, 1) in s) or ((0, 1) in s and (1, 0) in s):
                single[B].append(c)
        def le2_solved(B, cap, front):
            idx = defaultdict(list)
            for c2, side2 in front[(B, 1)]:
                other = (9 * c2 - 1) if side2 == 0 else c2
                for p in ball(other, cap): idx[p].append(c2)
            for c1, side1 in front[(B, 0)]:
                other = (9 * c1 - 1) if side1 == 0 else c1
                cand = set()
                for p in ball(other, cap): cand.update(idx.get(p, ()))
                if cand - {c1}: return True
            return False
        le2 = {B for B in Bs if le2_solved(B, 48, front)}
        obs = sorted(B for B in Bs if not front[(B, 1)] and B not in direct)
        print(f"cap48 reproduce: direct {len(direct)} <=1 {len(single)} "
              f"<=2 {len(le2)} union {len(direct | set(single) | le2)} "
              f"obstructed {len(obs)}")
        assert (len(direct), len(single), len(le2),
                len(direct | set(single) | le2), len(obs)) == (5, 44, 117, 121, 35)
        assert all(front[(B, 0)] for B in obs)
        (td / "B35.txt").write_text("\n".join(map(str, obs)) + "\n")

        # --- clock lever: minimal caps for the 35 ---
        cap_out = run(td / "B35.txt", "cap")
        single_cap, r_cap, r_clkq = {}, {}, {}
        for ln in cap_out.splitlines():
            m = re.match(r"Q (\d+) single_bestcap (\d+)", ln)
            if m: single_cap[int(m.group(1))] = int(m.group(2))
            m = re.match(r"Q (\d+) arm 1 bestcap (\d+) c \d+ side \d "
                         r"clkA \d+ clkQ (\d+) pt \d+ bestcap_gt2 (\d+)", ln)
            if m:
                B = int(m.group(1)); r_cap[B] = int(m.group(2))
                r_clkq[B] = int(m.group(3))
                assert int(m.group(4)) == r_cap[B]  # best join not at 1-2 cycle
        for cap in (56, 64, 80, 96, 128):
            print(f"cap{cap}: R-frontier nonempty "
                  f"{sum(r_cap[B] <= cap for B in obs)}/35, "
                  f"single-anchor path {sum(single_cap[B] <= cap for B in obs)}/35")
        print(f"R bestcap min/med/max {min(r_cap.values())}/"
              f"{statistics.median(r_cap.values())}/{max(r_cap.values())}, "
              f"clkQ median {statistics.median(r_clkq.values())}, "
              f"single bestcap min/med/max {min(single_cap.values())}/"
              f"{statistics.median(single_cap.values())}/{max(single_cap.values())}")
        assert [sum(r_cap[B] <= c for B in obs) for c in (56, 64, 80, 96, 128)] == [15, 25, 30, 33, 35]
        assert [sum(single_cap[B] <= c for B in obs) for c in (56, 64, 80, 96, 128)] == [3, 10, 21, 29, 35]
        assert max(r_cap.values()) == 100 and max(single_cap.values()) == 109

        # --- <=2 anchors at cap 56/64 ---
        for cap, expect in ((56, 7), (64, 20)):
            hits_c = run(td / "B35.txt", "hits", str(cap))
            front_c = defaultdict(set)
            for line in hits_c.splitlines():
                B, c, side, arm, ca, cq, p = map(int, line.split())
                front_c[(B, arm)].add((c, side))
            solved = {B for B in obs if le2_solved(B, cap, front_c)}
            print(f"cap{cap} <=2-anchor solved {len(solved)}/35")
            assert len(solved) == expect

        # --- license lever at cap 48 ---
        def cov_adj(j):
            return (j % 8 == 7 or j % 16 == 5 or j % 32 in (24, 9) or
                    j % 64 in (0, 1) or j % 128 in (112, 4, 17) or
                    j % 256 in (16, 100, 246, 241))
        def cov_gf(j):
            return (j % 2048 in (1203, 1095) or
                    j % 4096 in (2579, 3763, 3655) or
                    j % 8192 in (5571, 7699, 7123, 2739, 4019, 6727, 8007))
        Bmax = max(obs); cand = []
        cand += [(c, "small", -1) for c in range(1, 2000) if c % 9 == 1]
        j = 0
        while 10 + 144 * (22 + 32 * j) < Bmax:
            if cov_gf(j): cand.append((10 + 144 * (22 + 32 * j), "gatefree", -1))
            j += 1
        j = 0
        while 3178 + 4608 * j < Bmax:
            if cov_adj(j): cand.append((3178 + 4608 * j, "adjacent", 298 + 432 * j))
            j += 1
        (td / "cand.txt").write_text(
            "".join(f"{c} {k} {aux}\n" for c, k, aux in cand))
        cand_out = run(td / "B35.txt", "cand", td / "cand.txt")
        cand_front = defaultdict(set)
        for line in cand_out.splitlines():
            p = line.split()
            c, kind, B, side, arm = int(p[0]), p[1], int(p[2]), int(p[3]), int(p[4])
            if kind == "small":
                if not 1769481 * c < B: continue
            elif not c < B:
                continue
            cand_front[(kind, B, arm)].add((c, side))
        for kind, expect_l in (("small", 6), ("gatefree", 7), ("adjacent", 28)):
            r_front = sum(bool(cand_front[(kind, B, 1)]) for B in obs)
            l_front = sum(bool(cand_front[(kind, B, 0)]) for B in obs)
            print(f"license {kind}: R-frontier {r_front}/35 L-frontier {l_front}/35")
            assert r_front == 0 and l_front == expect_l

        # --- all c = 10 mod 144 anchors, license ignored ---
        all10 = run(td / "B35.txt", "all10")
        cnt_l, cnt_r, minc_r, rhits = {}, {}, {}, []
        for ln in all10.splitlines():
            p = ln.split()
            if p[0] == "Q":
                cnt_l[int(p[1])] = int(p[3]); cnt_r[int(p[1])] = int(p[7])
                minc_r[int(p[1])] = int(p[9])
            elif p[0] == "RHIT":
                rhits.append((int(p[1]), int(p[2])))
        print(f"all10 cap48: R joiners per B min/max "
              f"{min(cnt_r.values())}/{max(cnt_r.values())} total {sum(cnt_r.values())}, "
              f"L joiners median {statistics.median(cnt_l.values())} "
              f"range {min(cnt_l.values())}-{max(cnt_l.values())}")
        print(f"b0 joins R {len({B for B, c in rhits if c == b0_of[B]})}/35, "
              f"minc_R == b0 {sum(minc_r[B] == b0_of[B] for B in obs)}/35")
        assert sum(cnt_r.values()) == 156
        assert min(cnt_r.values()) == 1 and max(cnt_r.values()) == 18
        assert len({B for B, c in rhits if c == b0_of[B]}) == 35
        assert sum(minc_r[B] == b0_of[B] for B in obs) == 23
    print("FRONT3 OK (finite/computational; no Collatz/Residual11 claim)")

if __name__ == "__main__":
    main()
