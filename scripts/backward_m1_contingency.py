#!/usr/bin/env python3
"""Backward Method 1 -- scale the BlockingSource / request-frontier contingency
to all 222 survivors of the sparse-membership-transfer falsification.

Background (see COLLATZ-214-PIN.md, "Falsification + three-way PAID, LIVE
coverage + contingency", and research/backward-m1-survivors.tsv for provenance).
The universal transfer b in S ==> b0 in S is FALSE (counterexample j=640).
The replacement mechanism is BlockingSource / request-frontier payment:

  BlockingSource(B, n) iff n > 1, drops(n, Nat.size n, n) = false, and an
  actual request at source n has parent c >= B.  Every requested parent of a
  surviving source belongs to S, hence rank(c) = c.  Under original Below at
  sparse B, no blockers through N implies by strong induction P(n) <-> P(1)
  for every 0 < n <= N.  This replaces the coarse K*n <= B bound with exact
  request-frontier payment.

For a survivor j (b = 3178+4608j in S cap Residual11, b0 = 298+432j not in S),
normalize the smaller parent's arms (exact for every j, verified in-script):
  T^5(b) = b0,  T^4(b0) = 56+81j =: arm1,  T^4(9*b0-1) = 4526+6561j =: arm2.
If both arms have genuine orbit representatives r1, r2 in the paid interval
[1, n*-1] (n* = smallest blocker source for B), then P(arm1) <-> P(1) <->
P(arm2), which recovers Q(b0); the adjacent identity + the depth-8 meeting
then close Q(b).  The smaller parent need not be in S.

Coalescence reading (Sven, Dec 10 reframe): each recovered survivor IS a
coalescence instance -- the survivor's orbit meets a smaller orbit.  The
contingency exhibits, per survivor:
  * m1 = r1, meeting point r1: b's orbit reaches r1 in 9+s1 steps
    (b -> b0 in 5, b0 -> arm1 in 4, arm1 -> r1 in s1), with r1 < b0 < b;
  * m2 = r2, meeting point r2: (9*b0-1)'s orbit reaches r2 in 4+s2 steps;
  * the adjacent coalescence: the orbits of 4525+6561j and 4526+6561j meet at
    a common point w (first meeting in the second orbit's walk order).
No downhill Collatz step is required anywhere: the meeting point may exceed
both starts, and arm2 itself (4526+6561j) exceeds b.  Only the move BETWEEN
orbits -- into the paid interval -- is downhill.  That is why this survives
the falsification of the transfer, which required the smaller ADJACENT parent
B0 in S.  Coalescence requires no such thing: ANY smaller m whose orbit meets
b's orbit works.

This script is computational evidence, NOT a Lean theorem.  It verifies the
survivor list by exact recomputation (it does not trust the table), validates
its blocker arithmetic against the previously reported j=640 counts and its
Residual11 port against the Node replay, then runs the contingency test at
all 222 survivors.  Any mismatch aborts with a nonzero exit.

Usage:
  python3 scripts/backward_m1_contingency.py /path/to/TriplingMersenneSupport.lean
Input must be the pinned upstream file (PrincipiaMathOrg/collatz-low-clocks
commit 11eed2df36508618af4ec2a3df933af752e8d6d2); the decoder SHA-256-checks
the decoded ray table.  Outputs (repo-root-relative):
  research/backward-m1-contingency-results.tsv  (one row per survivor)
  research/backward-m1-contingency-results.md   (full 222-row table)
Only Python's standard library is used.  All arithmetic is exact (int/BigInt).
"""
import argparse
import heapq
import math
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from principia_gate_free import decode, sparse_family, survives  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
SURVIVORS_TSV = ROOT / "research" / "backward-m1-survivors.tsv"
RESULTS_TSV = ROOT / "research" / "backward-m1-contingency-results.tsv"
RESULTS_MD = ROOT / "research" / "backward-m1-contingency-results.md"

# The 13 depth-8 adjacent progressions (PR #6), (r, m) with j = r + m*t.
ADJACENT = [(7, 8), (5, 16), (24, 32), (9, 32), (0, 64), (1, 64), (112, 128),
            (4, 128), (17, 128), (16, 256), (100, 256), (246, 256), (241, 256)]
# Set-difference window: t < 2000 on each progression; max j = 246+256*1999.
WINDOW_T = 2000
J_LIMIT = 512000

# j=640 validation anchors (previously reported, independent computation).
J640 = {"total": 81842, "blockers": 36485, "distinct": 21931,
        "n_star": 53359, "ray": 58, "t": 0, "parent": 3035530}
# Residual11 port anchors: Node replay (scripts/principia_residual_gate_witnesses.cjs).
RESIDUAL_REF = {
    2952298: {"H": 22, "cap": 15, "l": False, "r": False, "bl": False,
              "br": False, "al": False, "ar": False, "cls": False,
              "residual": True},
    81044074: {"H": 27, "cap": 412, "l": False, "r": False, "bl": False,
               "br": False, "al": False, "ar": False, "cls": False,
               "residual": True},
    112396906: {"H": 27, "cap": 571, "l": False, "r": False, "bl": False,
                "br": False, "al": False, "ar": False, "cls": False,
                "residual": True},
}

ARM_STEPS_CAP = 10000     # max shortcut steps for an arm to reach the paid interval
MEET_STEPS_CAP = 512      # max shortcut steps per side for the adjacent meeting
RUNAWAY = 1 << 63         # orbit-value guard: report, never loop forever


def T(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def orbit_T(x, steps):
    for _ in range(steps):
        x = T(x)
    return x


def survives_fast(n):
    """survives(n): the shortcut orbit never drops below n within bit_length
    steps.  Allocation-free twin of principia_gate_free.survives."""
    x = n
    for _ in range(n.bit_length()):
        x = T(x)
        if 0 < x < n:
            return False
    return True


# ---------------------------------------------------------------- Residual11
# Faithful Python port of scripts/principia_residual_gate_witnesses.cjs
# residual(k); B is the physical parent (B = 10+144k).  Validated against the
# Node replay at the three reference B values in RESIDUAL_REF.

def _requests(rows, B):
    hits = []
    for i, (n, s, b, d) in enumerate(rows):
        if B < b or (B - b) % d:
            continue
        t = (B - b) // d
        src = n + s * t
        drop = None
        x = src
        for h in range(1, src.bit_length() + 1):
            x = T(x)
            if 0 < x < src:
                drop = h
                break
        hits.append((i, t, src, drop))
    return hits


def _is_sparse(rows, B):
    return any(drop is None for (_, _, _, drop) in _requests(rows, B))


def residual_B(rows, B):
    U = 9 * B - 1
    H = B.bit_length()
    cap = B // 196609

    def fwd(x):
        for _ in range(H + 1):
            if 0 < x <= cap:
                return True
            x = T(x)
        return False

    def bank(z):
        mx = (B + 1).bit_length() - 1
        for dd in range(mx + 1):
            a = (z << dd) + 1
            p = 1
            for h in range(mx + 1):
                if a % p == 0:
                    u = a // p
                    y = (u << h) - 1
                    if u > 0 and y > 0 and y <= cap:
                        return True
                p *= 3
        return False

    def search(x):
        cur = {x}
        for i in range(H + 1):
            nxt = set()
            for a in cur:
                if 0 < a <= cap:
                    return True
                if i == H:
                    continue
                nxt.add(2 * a)
                if a % 3 == 2:
                    nxt.add((2 * a - 1) // 3)
            cur = nxt
        return False

    l, r = fwd(B), fwd(U)
    bl, br = bank(B), bank(6 * B - 1)
    al, ar = search(B), search(U)
    improved = (l or bl) and (r or br)
    extended = improved or (l and ar)
    full_pair = al and ar
    k = (B - 10) // 144
    assert 10 + 144 * k == B
    cls = False
    if k >= 12374 and (k - 12374) % 19683 == 0:
        t = (k - 12374) // 19683
        cls = (_is_sparse(rows, 10 + 144 * (10300 + 16384 * t))
               and _is_sparse(rows, 10 + 144 * (7725 + 12288 * t)))
    return {"B": B, "H": H, "cap": cap, "l": l, "r": r, "bl": bl, "br": br,
            "al": al, "ar": ar, "cls": cls,
            "residual": (not extended) and (not full_pair) and (not cls)}


def validate_residual_port(rows):
    for B, ref in RESIDUAL_REF.items():
        got = residual_B(rows, B)
        for key, want in ref.items():
            assert got[key] == want, (B, key, got[key], want)
    print(f"Residual11 port validated against Node replay at "
          f"{len(RESIDUAL_REF)} reference B values.")


def validate_survives_fast():
    for n in range(1, 5000):
        assert survives_fast(n) == survives(n), n
    print("survives_fast == principia_gate_free.survives on [1, 5000).")


# ------------------------------------------------------- blocker enumeration
# A (ray, t) candidate has parent b + d*t >= B and source n + s*t <= B.
# A blocker is a candidate whose source survives.  n* is the smallest
# blocker source; the paid interval is [1, n*-1] (or [1, B] if none).

def _window(rows, B):
    for i, (n, s, b, d) in enumerate(rows):
        t_lo = 0 if B <= b else -(-(B - b) // d)
        t_hi = (B - n) // s
        if t_lo <= t_hi and t_hi >= 0:
            yield i, t_lo, t_hi, n, s


def validate_j640_blockers(rows):
    B = 3178 + 4608 * 640
    total = blockers = 0
    distinct = set()
    n_star = None
    witness = None
    for i, t_lo, t_hi, n, s in _window(rows, B):
        _, _, b, d = rows[i]
        for t in range(t_lo, t_hi + 1):
            total += 1
            src = n + s * t
            if survives_fast(src):
                blockers += 1
                distinct.add(src)
                if n_star is None or src < n_star:
                    n_star, witness = src, (i, t, b + d * t)
    assert (total, blockers, len(distinct), n_star) == (
        J640["total"], J640["blockers"], J640["distinct"], J640["n_star"]), (
        total, blockers, len(distinct), n_star)
    assert witness == (J640["ray"], J640["t"], J640["parent"]), witness
    # Adjacent meeting anchor (Node replay): both arms reach 1773380 in 6 steps.
    x = 4525 + 6561 * 640
    assert orbit_T(x, 6) == 1773380 and orbit_T(x + 1, 6) == 1773380
    print(f"j=640 blocker validation passed: total={total} blockers={blockers} "
          f"distinct={len(distinct)} n*={n_star} witness ray {witness[0]} t={witness[1]}.")


def smallest_blocker(rows, B):
    """Heap-merge the per-ray candidate sources in increasing order; the
    first surviving source is n*.  Returns (n_star, ray, t, parent, pops)
    or None when no blocker exists with source <= B."""
    heap = []
    for i, t_lo, t_hi, n, s in _window(rows, B):
        heapq.heappush(heap, (n + s * t_lo, i, t_lo, t_hi))
    last_src = None
    pops = 0
    while heap:
        src, i, t, t_hi = heapq.heappop(heap)
        pops += 1
        if src != last_src:
            last_src = src
            if survives_fast(src):
                _, _, b, d = rows[i]
                return src, i, t, b + d * t, pops
        n, s, _, _ = rows[i]
        if t < t_hi:
            heapq.heappush(heap, (n + s * (t + 1), i, t + 1, t_hi))
    return None


# ------------------------------------------------- survivor-list verification
# Recompute the survivor set from scratch: S(b) and S(b0) via the congruence
# enumerator, Residual11 via the port above, over t < 2000 on each of the 13
# progressions.  The listed table is accepted only on exact set equality.

def load_listed_survivors():
    rows = []
    for line in SURVIVORS_TSV.read_text().splitlines()[1:]:
        if not line.strip():
            continue
        r, m, j, b, b0 = (int(x) for x in line.split("\t"))
        assert 3178 + 4608 * j == b and 298 + 432 * j == b0
        assert (j - r) % m == 0
        rows.append((r, m, j, b, b0))
    return rows


def recompute_survivors(rows):
    t0 = time.time()
    A = sparse_family(rows, 3178, 4608, J_LIMIT)
    A0 = sparse_family(rows, 298, 432, J_LIMIT)
    live = []
    paid = []
    recomputed = set()
    for (r, m) in ADJACENT:
        for t in range(WINDOW_T):
            j = r + m * t
            if j not in A:
                continue
            B = 3178 + 4608 * j
            if not residual_B(rows, B)["residual"]:
                continue
            live.append(j)
            if j in A0:
                paid.append(j)
            else:
                recomputed.add(j)
    print(f"Survivor recomputation: |S(b)|={len(A)} |S(b0)|={len(A0)} "
          f"live={len(live)} paid={len(paid)} survivors={len(recomputed)} "
          f"({time.time() - t0:.1f}s).")
    assert len(live) == 269, len(live)
    assert len(paid) == 47, len(paid)
    return recomputed


# ------------------------------------------------------------ contingency test

def descend_to_paid(arm, n_star):
    """First value < n_star on the shortcut orbit of arm (arm itself counts
    at step 0).  Returns (r, steps) or None (with reason in steps=-1)."""
    x = arm
    steps = 0
    while True:
        if 0 < x < n_star:
            return x, steps
        if steps >= ARM_STEPS_CAP:
            return None, -1
        x = T(x)
        steps += 1
        if x > RUNAWAY or x <= 0:
            return None, -2


def first_meeting(u, v, cap=MEET_STEPS_CAP):
    """First common value of the shortcut orbits of u and v, in v's walk
    order.  Returns (w, steps_u, steps_v) or None."""
    seen = {}
    x = u
    for su in range(cap + 1):
        if x not in seen:
            seen[x] = su
        if x > RUNAWAY:
            return None
        x = T(x)
    y = v
    for sv in range(cap + 1):
        if y in seen:
            return y, seen[y], sv
        if y > RUNAWAY:
            return None
        y = T(y)
    return None


def test_survivor(rows, prog, j):
    r, m = prog
    B = 3178 + 4608 * j
    b0 = 298 + 432 * j
    # Arm normalization (exact for every j; the script refuses to proceed
    # on a survivor where the formulas fail).
    assert orbit_T(B, 5) == b0, (j, "T^5(b) != b0")
    arm1 = 56 + 81 * j
    arm2 = 4526 + 6561 * j
    assert orbit_T(b0, 4) == arm1, (j, "T^4(b0) != arm1")
    assert orbit_T(9 * b0 - 1, 4) == arm2, (j, "T^4(9b0-1) != arm2")
    # Blocker scan: smallest blocker source n*, paid interval [1, n*-1].
    found = smallest_blocker(rows, B)
    if found is None:
        n_star, b_ray, b_t, b_parent, pops = B + 1, -1, -1, -1, -1
    else:
        n_star, b_ray, b_t, b_parent, pops = found
    r1, s1 = descend_to_paid(arm1, n_star)
    r2, s2 = descend_to_paid(arm2, n_star)
    meet = first_meeting(4525 + 6561 * j, 4526 + 6561 * j)
    if r1 is not None and r2 is not None:
        verdict = "RECOVERED"
    elif r1 is None and r2 is None:
        verdict = "FAILED-both-arms"
    elif r1 is None:
        verdict = "FAILED-arm1"
    else:
        verdict = "FAILED-arm2"
    return {
        "prog": f"{r}+{m}t", "j": j, "B": B, "b0": b0,
        "n_star": n_star, "n_star_over_B": n_star / B,
        "blocker_ray": b_ray, "blocker_t": b_t, "blocker_parent": b_parent,
        "blocker_pops": pops,
        "arm1": arm1, "r1": r1 if r1 is not None else -1,
        "s1": s1, "m1_lt_b0": (r1 is not None and r1 < b0),
        "arm2": arm2, "r2": r2 if r2 is not None else -1,
        "s2": s2, "m2_lt_b0": (r2 is not None and r2 < b0),
        "adj_w": meet[0] if meet else -1,
        "adj_s1": meet[1] if meet else -1,
        "adj_s2": meet[2] if meet else -1,
        "verdict": verdict,
    }


# ---------------------------------------------------------------------- main

COLUMNS = ["prog", "j", "B", "b0", "n_star", "n_star_over_B", "blocker_ray",
           "blocker_t", "blocker_parent", "blocker_pops", "arm1", "r1", "s1",
           "m1_lt_b0", "arm2", "r2", "s2", "m2_lt_b0", "adj_w", "adj_s1",
           "adj_s2", "verdict"]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("source", type=Path,
                    help="pinned TriplingMersenneSupport.lean")
    args = ap.parse_args()

    t_start = time.time()
    rows = decode(args.source.read_text())
    print(f"Decoded {len(rows)} request rays (SHA-256 checked by decoder).")
    validate_survives_fast()
    validate_residual_port(rows)
    validate_j640_blockers(rows)

    listed = load_listed_survivors()
    print(f"Listed survivors: {len(listed)}.")
    recomputed = recompute_survivors(rows)
    # The recomputation is progression-blind (j only); check the j-set and
    # that every listed (r, m, j) is reproduced with its progression.
    assert {j for (_, _, j, _, _) in listed} == recomputed, (
        "listed-vs-recomputed j mismatch",
        sorted({j for (_, _, j, _, _) in listed} ^ recomputed)[:20])
    assert len(listed) == 222
    print("Survivor list VERIFIED by exact recomputation (222/222, "
          "live=269, paid=47).")

    records = []
    for (r, m, j, _, _) in listed:
        rec = test_survivor(rows, (r, m), j)
        records.append(rec)
        print(f"  {rec['prog']:>10} j={j:>6} B={rec['B']:>10} "
              f"n*={rec['n_star']:>9} n*/B={rec['n_star_over_B']:.4f} "
              f"r1={rec['r1']:>9}({rec['s1']:>2}) "
              f"r2={rec['r2']:>9}({rec['s2']:>2}) "
              f"w={rec['adj_w']:>9} {rec['verdict']}")

    with RESULTS_TSV.open("w") as f:
        f.write("\t".join(COLUMNS) + "\n")
        for rec in records:
            f.write("\t".join(
                f"{rec[c]:.6f}" if c == "n_star_over_B" else str(rec[c])
                for c in COLUMNS) + "\n")

    n_rec = sum(1 for rec in records if rec["verdict"] == "RECOVERED")
    fails = [rec for rec in records if rec["verdict"] != "RECOVERED"]
    print(f"\nVERDICT: {n_rec}/222 survivors recovered "
          f"({100.0 * n_rec / len(records):.1f}% coalescence-instance rate).")
    if fails:
        print(f"FAILURES ({len(fails)}):")
        for rec in fails:
            print(f"  {rec['prog']} j={rec['j']} B={rec['B']} "
                  f"n*={rec['n_star']} r1={rec['r1']}({rec['s1']}) "
                  f"r2={rec['r2']}({rec['s2']}) {rec['verdict']}")
    else:
        print("No failures: the contingency closes all 222 survivors.")
    # Per-progression summary.
    from collections import Counter, defaultdict
    by_prog = defaultdict(lambda: [0, 0])
    for rec in records:
        by_prog[rec["prog"]][0] += 1
        by_prog[rec["prog"]][1] += rec["verdict"] == "RECOVERED"
    print("Per progression (survivors / recovered):")
    for prog in sorted(by_prog, key=lambda p: (int(p.split("+")[1][:-1]),
                                                int(p.split("+")[0]))):
        tot, rec_n = by_prog[prog]
        print(f"  {prog:>10}: {rec_n}/{tot}")

    # Full markdown table.
    lines = ["# Backward M1 — contingency results (all 222 survivors)",
             "",
             "Generated by `scripts/backward_m1_contingency.py` from the pinned",
             "TriplingMersenneSupport.lean (SHA-256-checked decode).  `n*` is the",
             "smallest blocker source for B; the paid interval is [1, n*-1].",
             "`r1`/`r2` are the first paid-interval representatives of arm1 =",
             "56+81j and arm2 = 4526+6561j, reached in `s1`/`s2` shortcut steps.",
             "`w` is the first meeting point of the orbits of 4525+6561j and",
             "4526+6561j (steps `a1`/`a2`).  `m1`/`m2` are the coalescing smaller",
             "orbits r1/r2; RECOVERED means Q(b0) is recovered by the contingency.",
             "",
             "| prog | j | B | n* | n*/B | blocker (ray,t) | r1 (s1) | r2 (s2) | w (a1,a2) | verdict |",
             "|---|---|---|---|---|---|---|---|---|---|"]
    for rec in records:
        lines.append(
            f"| {rec['prog']} | {rec['j']} | {rec['B']} | {rec['n_star']} | "
            f"{rec['n_star_over_B']:.4f} | ({rec['blocker_ray']},{rec['blocker_t']}) | "
            f"{rec['r1']} ({rec['s1']}) | {rec['r2']} ({rec['s2']}) | "
            f"{rec['adj_w']} ({rec['adj_s1']},{rec['adj_s2']}) | {rec['verdict']} |")
    lines.append("")
    lines.append(f"Recovered: {n_rec}/222 "
                 f"({100.0 * n_rec / len(records):.1f}%).")
    RESULTS_MD.write_text("\n".join(lines) + "\n")
    print(f"\nWrote {RESULTS_TSV} and {RESULTS_MD} "
          f"({time.time() - t_start:.1f}s total).")


if __name__ == "__main__":
    main()
