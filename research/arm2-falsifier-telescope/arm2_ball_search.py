#!/usr/bin/env python3
"""Exact ball-refinement BFS for uniform arm-2 words, all refinements.

Arm 2: A2(j) = 4526 + 6561j -> 28601 + 41472j = 9B(j) - 1.
A word in moves D (2x), H (x/2, x even), O ((3x+1)/2, x odd),
P ((2x-1)/3, x = 2 mod 3) is uniform on a subclass j = mod*k + r iff
every H/O parity condition and every P mod-3 condition holds for all
k.  Writing the intermediate affine form as x_i(j) = s_i*j + c_i with
s_i = 2^E2 * 3^E3, the parity conditions constrain j only 2-adically
and the mod-3 conditions only 3-adically (CRT independence), so the
validity set of a word is a 2-adic ball times a 3-adic ball.  This
search tracks (E2, E3, c, ball2, ball3) exactly (Fractions), starting
from ball2 = (r mod 8) and ball3 = trivial, and refines the relevant
ball at each H/O/P step.  It therefore searches ALL dyadic and
triadic refinements of the residue class at once, unlike the earlier
mod-512 census, whose caps (e2 >= -8, |B| <= 5*10^7) excluded the
words found here (E2 excursions to -11 and -9).

Pruning, all sound for existence of a word of length <= maxdepth:
* remaining-steps bound: from (E2, E3) the offset still needed is
  (d2, d3) = (9 - E2, 4 - E3); a word suffix realizing it needs at
  least |d2 + d3| + |d3| moves (counts: #O-#P = d3, #D-#H = d2+d3),
  so prune if that exceeds the remaining depth.  (Parity is
  automatic: E2 = depth (mod 2) since every move has dE2 = +-1.)
* inverse-pair ban: adjacent inverse pairs (DH, HD, OP, PO) delete
  without changing endpoints or shrinking the validity ball (the
  deleted pair's own condition is automatic: H after D, P after O
  since (3x+1)/2 = 2 (mod 3), O after P since (2x-1)/3 is odd), so a
  shortest word has none.
* dominance: a state (E2, E3, c) reached at depth d with balls
  contained in those of an earlier-or-equal-depth state with the same
  (E2, E3, c) is useless; every continuation valid from it is valid
  from the dominator at no greater total length.

BFS pops in nondecreasing depth, so the first target popped is a
shortest word (over all refinements) for that residue class.
Shortestness is computational; the words are Lean-certified in
Arm2Falsifier.lean.  `--full DEPTH` additionally runs the plain
(A, B) BFS for the unrefined classes j = 2, 3 (mod 8) to that depth
(no word <= 101 for either; ~75 s at depth 101).
"""
from collections import deque
from fractions import Fraction
import sys
import time

EXPECTED = {
    2: ("HHHOOHHOOHHPDDDDDDDPPPDDDPDPPDP", (1706, 11), (0, 0)),
    3: ("OHOHHHHHODDPPPDDDDDDDPDPPDP", (227, 9), (0, 0)),
}
INV = {"D": "H", "H": "D", "O": "P", "P": "O"}
SCACHE = {}


def vp(f, p):
    if f == 0:
        return 10 ** 9
    n, d = abs(f.numerator), f.denominator
    if p == 2:
        return (n & -n).bit_length() - 1 - ((d & -d).bit_length() - 1)
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    while d % 3 == 0:
        d //= 3
        v -= 1
    return v


def refine(s, c, ball, eps, p):
    """Sub-ball of j in `ball` with s*j + c = eps (mod p) p-adically,
    i.e. v_p(s*j + c - eps) >= 1; None if empty."""
    a, u = ball
    pp = s * a + c - eps
    q = s * (p ** u)
    vq = vp(q, p)
    if vq >= 1:
        return ball if vp(pp, p) >= 1 else None
    if vp(pp, p) < vq:
        return None
    w = 1 - vq
    mod = p ** w
    f = -pp / q
    v = vp(f, p)
    n, d = f.numerator, f.denominator
    while n % p == 0:
        n //= p
    while d % p == 0:
        d //= p
    t0 = (pow(p, v, mod) * (n % mod) * pow(d % mod, -1, mod)) % mod
    return (a + (p ** u) * t0, u + w)


def sval(e2, e3):
    if (e2, e3) not in SCACHE:
        SCACHE[(e2, e3)] = (Fraction(2 ** e2 * 3 ** e3) if e2 >= 0
                            else Fraction(3 ** e3, 2 ** (-e2)))
    return SCACHE[(e2, e3)]


def contains(big, small, p):
    a, u = big
    a2, u2 = small
    return u <= u2 and (a2 - a) % (p ** u) == 0


def search(r, maxdepth):
    start = (0, 8, Fraction(4526), (r, 3), (0, 0), "")
    q = deque([start])
    best = {(0, 8, Fraction(4526)): [(0, (r, 3), (0, 0))]}

    def dominated(e2, e3, c, b2, b3, depth, selfkey=None):
        for entry in best.get((e2, e3, c), []):
            d, bb2, bb3 = entry
            if d <= depth and contains(bb2, b2, 2) and contains(bb3, b3, 3):
                if selfkey is not None and entry == selfkey:
                    continue
                return True
        return False

    t0 = time.time()
    popped = 0
    while q:
        e2, e3, c, b2, b3, w = q.popleft()
        popped += 1
        if dominated(e2, e3, c, b2, b3, len(w), selfkey=(len(w), b2, b3)):
            continue
        if (e2, e3, c) == (9, 4, Fraction(28601)) and w:
            print(f"r={r} depth<={maxdepth} popped={popped} "
                  f"word={w} len={len(w)} ball2={b2} ball3={b3} "
                  f"time={time.time()-t0:.1f}s")
            return w, b2, b3
        if len(w) >= maxdepth:
            continue
        rem = maxdepth - len(w) - 1
        s = sval(e2, e3)
        prev = w[-1] if w else ""
        cand = [("D", e2 + 1, e3, 2 * c, b2, b3)]
        nb = refine(s, c, b2, 0, 2)
        if nb:
            cand.append(("H", e2 - 1, e3, c / 2, nb, b3))
        nb = refine(s, c, b2, 1, 2)
        if nb:
            cand.append(("O", e2 - 1, e3 + 1, (3 * c + 1) / 2, nb, b3))
        nb = refine(s, c, b3, 2, 3)
        if nb:
            cand.append(("P", e2 + 1, e3 - 1, (2 * c - 1) / 3, b2, nb))
        for m, f2, f3, c2, nb2, nb3 in cand:
            if prev and INV[prev] == m:
                continue
            d2, d3 = 9 - f2, 4 - f3
            if abs(d2 + d3) + abs(d3) > rem:
                continue
            if dominated(f2, f3, c2, nb2, nb3, len(w) + 1):
                continue
            lst = best.setdefault((f2, f3, c2), [])
            lst[:] = [e for e in lst
                      if not (e[0] >= len(w) + 1
                              and contains(nb2, e[1], 2)
                              and contains(nb3, e[2], 3))]
            lst.append((len(w) + 1, nb2, nb3))
            q.append((f2, f3, c2, nb2, nb3, w + m))
    print(f"r={r} depth<={maxdepth} popped={popped} word=None "
          f"time={time.time()-t0:.1f}s")
    return None


def verify_affine(mod, r, w):
    """Exact (A, B) simulation: x = A*k + B, j = mod*k + r."""
    A, B = 6561 * mod, 4526 + 6561 * r
    e2, e3, min_e2, max_b = 0, 8, 0, B
    for m in w:
        if m == "D":
            A, B, e2 = 2 * A, 2 * B, e2 + 1
        elif m == "H":
            assert A % 2 == 0 and B % 2 == 0
            A, B, e2 = A // 2, B // 2, e2 - 1
        elif m == "O":
            assert A % 2 == 0 and B % 2 == 1
            A, B, e2, e3 = 3 * A // 2, (3 * B + 1) // 2, e2 - 1, e3 + 1
        else:
            assert A % 3 == 0 and B % 3 == 2
            A, B, e2, e3 = 2 * A // 3, (2 * B - 1) // 3, e2 + 1, e3 - 1
        min_e2 = min(min_e2, e2)
        max_b = max(max_b, B)
    assert (A, B) == (41472 * mod, 28601 + 41472 * r)
    counts = {m: w.count(m) for m in "DHOP"}
    print(f"verify mod={mod} r={r} (r%8={r % 8}) len={len(w)} "
          f"counts={counts} minE2={min_e2} finalE=({e2},{e3}) maxB={max_b}")
    return counts, min_e2, max_b


def full_class(r, maxdepth):
    """Plain (A, B) BFS on the unrefined class j = 8k + r."""
    start = (6561 * 8, 4526 + 6561 * r)
    target = (41472 * 8, 28601 + 41472 * r)
    q = deque([(start[0], start[1], 0, 0, "")])
    seen = {start}
    t0 = time.time()
    while q:
        A, B, e2, e3, w = q.popleft()
        if (A, B) == target and w:
            print(f"full r={r} depth<={maxdepth} word={w}")
            return w
        if len(w) >= maxdepth:
            continue
        rem = maxdepth - len(w) - 1
        moves = [("D", 2 * A, 2 * B, e2 + 1, e3)]
        if A % 2 == 0 and B % 2 == 0:
            moves.append(("H", A // 2, B // 2, e2 - 1, e3))
        if A % 2 == 0 and B % 2 == 1:
            moves.append(("O", 3 * A // 2, (3 * B + 1) // 2, e2 - 1, e3 + 1))
        if A % 3 == 0 and B % 3 == 2:
            moves.append(("P", 2 * A // 3, (2 * B - 1) // 3, e2 + 1, e3 - 1))
        for m, A2, B2, f2, f3 in moves:
            d2, d3 = 9 - f2, -4 - f3
            if abs(d2 + d3) + abs(d3) > rem:
                continue
            if (A2, B2) in seen:
                continue
            seen.add((A2, B2))
            q.append((A2, B2, f2, f3, w + m))
    print(f"full r={r} depth<={maxdepth} seen={len(seen)} word=None "
          f"time={time.time()-t0:.1f}s")
    return None


if __name__ == "__main__":
    # Shortest words over all refinements (BFS depth order + sound pruning).
    assert search(3, 27) == EXPECTED[3]
    assert search(2, 31) == EXPECTED[2]
    # Exact affine verification on the dyadic subclasses (ball3 trivial).
    verify_affine(512, 227, EXPECTED[3][0])
    verify_affine(2048, 1706, EXPECTED[2][0])
    print("17587 % 512 =", 17587 % 512, "(not in the 227 mod 512 subclass)")
    if "--full" in sys.argv:
        depth = int(sys.argv[sys.argv.index("--full") + 1])
        assert full_class(2, depth) is None
        assert full_class(3, depth) is None
    print("ARM2 BALL SEARCH OK")
