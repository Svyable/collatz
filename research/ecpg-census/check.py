#!/usr/bin/env python3
"""EC-LCPG census: concrete loc/ent charge drop, falsifier first.

Stacked on PR #100 (EC-LCPG certificate format, head 6abb349).
Concrete charges for the Profile pair L=10+144k, R=89+1296k,
k=2+3j, at equal clock a (values x=T^a L, y=T^a R, odd counts
oL, oR):
  ent = |oL - (oR+2)|   (entropy defect; +2 = log_3(1296/144))
  loc = 0 if x==y else 1 (location mismatch; refined: gap |x-y|)
  charge = ent + loc
Lean core (ChargeFloor.lean): charge=0 iff meet+diff2 (ray
condition, #97); off-ray charge>=1 under any positive weights;
2-periodic after {1,2} entry, so entry-parity floor is a forever
floor; affine value gap capped+drop-to-zero iff identically zero.

This checker certifies computationally, for the 222 survivors:
  * exactly 29/222 attain charge 0 (the ray population, a<=122);
  * 193/222 are floored at charge>=1 at every pre-entry clock and
    at both cycle-entry parities (entry a<=275), hence forever
    by charge_floor_after_cycle. Min-charge distribution
    {1:93, 2:25, 3:75};
  * split: 93 attain ent=0 pre-entry (diff-2 clock) but loc=1,
    refined min gap 1..331 (31 with gap 1); 100 never attain
    ent=0 pre-entry (min ent defect {1:21, 2:79});
  * affine gap at the min-charge clock (parity-uniform class
    k=r+2^a t): coefficients equal exactly for the 29+93
    ent=0 group (gap constant in t, zero iff ray), differ for
    the 100 (gap affine with nonzero slope, exceeds cap 1000
    at an explicit t -- no uniform cap);
  * weighted charge floored for all weights 1..4; EC-gate floor
    arithmetic (equal rank, witness charge>=1, parent<=1 unpaid;
    boundary 1=1 is Phi-equality).
No Collatz/Residual11/StepOn/discharge claim. The concrete
loc/ent instantiation is falsified as a non-ray license: it buys
exactly the 29 ray survivors. Explicit guards; survives python3 -O.
"""
import csv
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path


def req(cond, msg):
    if not cond:
        raise SystemExit(f"CHECK FAILED: {msg}")


def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def charge_of(x, y, oL, oR):
    return abs(oL - (oR + 2)) + (0 if x == y else 1)


def census_row(j):
    k = 2 + 3 * j
    x, y = 10 + 144 * k, 89 + 1296 * k
    oL = oR = a = 0
    seq = []  # (a, x, y, oL, oR) pre-entry, then entry A, A+1
    while not (x in (1, 2) and y in (1, 2)):
        seq.append((a, x, y, oL, oR))
        if x & 1:
            oL += 1
        if y & 1:
            oR += 1
        x, y = T(x), T(y)
        a += 1
        req(a <= 400, f"cycle entry bound j={j}")
    entry = a
    for _ in range(2):
        seq.append((a, x, y, oL, oR))
        if x & 1:
            oL += 1
        if y & 1:
            oR += 1
        x, y = T(x), T(y)
        a += 1
    return k, entry, seq


def affine_form(r, m, a0, c0, clock):
    """Value A + C*t of T^clock(a0 + c0*(r + 2^m t)), parity-uniform
    or None. Exact Fraction arithmetic."""
    A = Fraction(a0 + c0 * r)
    C = Fraction(c0 * (1 << m))
    for _ in range(clock):
        if C.denominator != 1 or C % 2 != 0:
            return None
        if int(A) % 2 == 0:
            A, C = A / 2, C / 2
        else:
            A, C = (3 * A + 1) / 2, 3 * C / 2
    return A, C


def main():
    tsv = Path(sys.argv[1]) if len(sys.argv) > 1 else (
        Path(__file__).resolve().parent.parent
        / "m1-direct-profile" / "upstream-m1-survivors.tsv")
    rows = list(csv.DictReader(open(tsv), delimiter="\t"))
    req(len(rows) == 222, "222 survivors")

    recs = []
    for r in rows:
        j = int(r["j"])
        k, entry, seq = census_row(j)
        charges = [(charge_of(x, y, oL, oR), a, x, y, oL - oR)
                   for (a, x, y, oL, oR) in seq]
        minch = min(charges)
        pre = seq[:entry]
        ent0_pre = [s for s in pre if s[3] - s[4] == 2]
        recs.append(dict(j=j, k=k, entry=entry, seq=seq,
                         charges=charges, minch=minch,
                         ent0_pre=ent0_pre,
                         minent_pre=min(abs(s[3] - s[4] - 2) for s in pre)))

    meet = [r for r in recs if r["minch"][0] == 0]
    never = [r for r in recs if r["minch"][0] >= 1]
    req(len(meet) == 29, f"29 charge-0, got {len(meet)}")
    req(len(never) == 193, f"193 floored, got {len(never)}")
    req(Counter(r["minch"][0] for r in never) == Counter({1: 93, 2: 25, 3: 75}),
        f"min-charge distribution {Counter(r['minch'][0] for r in never)}")
    req(max(r["entry"] for r in recs) <= 275, "cycle entry a<=275")
    req(max(r["minch"][1] for r in meet) == 122, "last charge-0 clock a=122")
    # every clock checked: never group floored pre-entry AND at A, A+1
    for r in never:
        req(all(c >= 1 for c, *_ in r["charges"]),
            f"j={r['j']} charge floor at all checked clocks")
    print("charge 0 (ray population): 29/222 (a<=122); "
          "floored >=1 forever (pre-entry + entry parities, "
          "Lean periodicity): 193/222")
    print("never min-charge distribution:",
          dict(sorted(Counter(r["minch"][0] for r in never).items())))

    # --- split: ent=0 attainable vs entropy-floored
    ent0 = [r for r in never if r["ent0_pre"]]
    noent0 = [r for r in never if not r["ent0_pre"]]
    req(len(ent0) == 93 and len(noent0) == 100,
        f"split 93/100, got {len(ent0)}/{len(noent0)}")
    req(all(r["minch"][0] == 1 for r in ent0), "ent0 group min charge 1 (loc floor)")
    req(Counter(r["minent_pre"] for r in noent0) == Counter({1: 21, 2: 79}),
        f"no-ent0 min ent defect {Counter(r['minent_pre'] for r in noent0)}")
    gaps = [min(abs(s[1] - s[2]) for s in r["ent0_pre"]) for r in ent0]
    req(min(gaps) == 1 and max(gaps) == 331, f"ent0 min-gap range {min(gaps)}..{max(gaps)}")
    req(sum(g == 1 for g in gaps) == 31, "31 gap-1 near-meets")
    req(sum(g <= 3 for g in gaps) == 57, "57 min-gap<=3")
    req(sum(g <= 10 for g in gaps) == 82, "82 min-gap<=10")
    print("split: 93 ent=0 attainable, loc-floored (refined min gap "
          "1..331, 31 gap-1, 57 <=3, 82 <=10); 100 ent-floored "
          "(min ent defect 1:21, 2:79)")

    # no meet with wrong diff pre-entry anywhere (floor is ent+loc,
    # never loc=0 with ent>0 in this census)
    for r in recs:
        for (a, x, y, oL, oR) in r["seq"][:r["entry"]]:
            req(not (x == y and oL - oR != 2),
                f"meet-wrong-diff j={r['j']} a={a}")
    print("no equal-clock meet with diff!=2 pre-entry in 222/222")

    # --- controls
    by_j = {r["j"]: r for r in recs}
    for j in (18369, 421110):  # positive controls (#94 rays)
        req(by_j[j]["minch"][0] == 0, f"positive control j={j} charge 0")
    req(by_j[741]["minch"][0] == 1 and by_j[741]["ent0_pre"],
        "falsifier j=741 floored at 1, ent=0 attainable")
    req(min(abs(s[1] - s[2]) for s in by_j[741]["ent0_pre"]) == 1,
        "falsifier j=741 gap-1 near-meet")
    for j in (54006, 92224, 244470):  # boundary: diff2, opposite cycle pts
        r = by_j[j]
        cyc = r["charges"][r["entry"]:r["entry"] + 2]
        req(any(c == 1 and d == 2 and x != y for c, a, x, y, d in cyc),
            f"boundary j={j} charge 1 at diff-2 opposite cycle points")
        req(r["minch"][0] >= 1, f"boundary j={j} floored")
    print("controls: positive 18369/421110 charge 0; falsifier 741 "
          "charge floor 1 (gap-1); boundary 54006/92224/244470 "
          "charge 1 at opposite cycle points")

    # negative control: the guard itself must reject a false claim
    try:
        req(len(meet) == 30, "deliberate false claim")
        raise SystemExit("CHECK FAILED: negative control did not reject")
    except SystemExit as e:
        req("deliberate false claim" in str(e), "negative control message")

    # --- weighted floor: reweighting buys nothing
    for wE in range(1, 5):
        for wL in range(1, 5):
            for r in never:
                wmin = min(wE * abs(oL - oR - 2) + wL * (0 if x == y else 1)
                           for (a, x, y, oL, oR) in r["seq"])
                req(wmin >= 1, f"weighted floor wE={wE} wL={wL} j={r['j']}")
    print("weighted charge floored >=1 for all weights 1..4 x 1..4 (193/193)")

    # --- affine gap: cap falsifier / constant-gap floor
    coeff_eq = 0
    for r in recs:
        a = r["minch"][1]
        m = a
        r0 = r["k"] % (1 << m) if m else 0
        L = affine_form(r0, m, 10, 144, a)
        R = affine_form(r0, m, 89, 1296, a)
        req(L is not None and R is not None,
            f"parity-uniform affine form j={r['j']} a={a}")
        t0 = r["k"] // (1 << m) if m else r["k"]
        gap0 = (L[0] + L[1] * t0) - (R[0] + R[1] * t0)
        req(gap0 == r["minch"][2] - r["minch"][3],
            f"affine gap matches concrete j={r['j']}")
        slope = L[1] - R[1]
        if slope == 0:
            coeff_eq += 1
            # constant gap: zero iff ray (meet group), else floored
            req((gap0 == 0) == (r["minch"][0] == 0),
                f"constant gap zero iff charge 0, j={r['j']}")
            for t in (0, 1, 2, 17, 1000):
                req((L[0] + L[1] * t) - (R[0] + R[1] * t) == gap0,
                    f"gap constant in t j={r['j']}")
        else:
            # nonzero slope: exceeds cap 1000 at explicit t
            req(r["minch"][0] >= 2, f"nonzero slope only in ent-floored group j={r['j']}")
            found = None
            for t in range(0, 200000):
                if abs((L[0] - R[0]) + slope * t) > 1000:
                    found = t
                    break
            req(found is not None, f"affine gap exceeds cap 1000 j={r['j']}")
    req(coeff_eq == 122, f"coefficient-equal (ent=0) classes 122=29+93, got {coeff_eq}")
    print("affine gap at min-charge clock: coefficient-equal 122/222 "
          "(29 gap 0 = ray, 93 constant gap !=0 floored); "
          "100 nonzero slope, gap exceeds cap 1000 at explicit t "
          "(no uniform cap)")

    # --- EC gate floor arithmetic (mirrors ec_floor_unpaid)
    def ec_paid(rankB, chB, rankC, chC):
        return rankC + chC < rankB + chB
    for rank in range(6):
        req(not ec_paid(rank, 1, rank, 1), "boundary Phi-equality 1=1 unpaid")
        req(not ec_paid(rank, 0, rank, 1), "floored witness vs ray parent unpaid")
        req(ec_paid(rank, 1, rank, 0), "positive: charge drop 0<1 pays")
        req(not ec_paid(rank, 1, rank, 2), "charge rise unpaid")
    print("EC floor arithmetic: equal-rank witness charge>=1 never "
          "pays parent charge<=1; drop 0<1 pays (positive)")

    # --- independent re-derivation from scratch at sampled clocks
    def from_scratch(j, a):
        k = 2 + 3 * j
        x, y = 10 + 144 * k, 89 + 1296 * k
        oL = oR = 0
        for _ in range(a):
            if x & 1:
                oL += 1
            if y & 1:
                oR += 1
            x, y = T(x), T(y)
        return charge_of(x, y, oL, oR)
    for r in recs:
        for a in {r["minch"][1], r["entry"], r["entry"] + 1,
                  r["entry"] + 7, r["entry"] + 12}:
            expect = None
            if a < len(r["charges"]):
                expect = r["charges"][a][0]
            got = from_scratch(r["j"], a)
            if expect is not None:
                req(got == expect, f"re-derive j={r['j']} a={a}")
            if r["minch"][0] >= 1:
                req(got >= 1, f"forever floor spot j={r['j']} a={a} (entry+12)")
    print("independent from-scratch re-derivation agrees; floor "
          "holds at entry+7/entry+12 for 193/193")
    print("ECPG-CENSUS CHECK OK")


if __name__ == "__main__":
    main()
