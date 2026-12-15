#!/usr/bin/env python3
"""Backward Method 5 — return-map inversion on the (2;1,4) section.

Section S = {10 + 144k : k >= 0} (Principia profile (2;1,4), g=2, d=1, D=4).
T is the shortcut Collatz map (Engine.lean `collatzStep`):
    T(n) = n/2 if n even else (3n+1)/2.
R(n) = first return of the T-orbit of n to S (j >= 1). R is PARTIAL: an
orbit may reach 1 without re-entering S (e.g. 10 -> 5 -> 8 -> 4 -> 2 -> 1);
then R(n) is undefined and n terminates outright.
Coalescence reading (Sven reframe, Dec 10): R(n) < n is a downhill move
between orbits (n meets the smaller orbit of R(n) at R(n) itself); a climbing
return R(n) > n gives no downhill witness at S-level, but the meeting point
may be larger than both starts, so climbing returns are tested for
off-section coalescence with a smaller orbit (climb witnesses), and the
profile pairing b ~ 9b-1 is tested directly.

Outputs a JSON summary to stdout and (optionally) a file. Stdlib only.
Deterministic: no randomness, no wall-clock dependence in the results.
"""

import json
import sys
import time
from collections import Counter
from fractions import Fraction

# ---------------------------------------------------------------- bounds
K_MAIN = 100_000      # section points in the main replay: k < K_MAIN
STEP_CAP = 100_000    # max T-steps while searching for a return
K_CHAIN = 20_000      # section points in the forward R-orbit chain test
MAX_R_ITERS = 60      # max R-iterations in the chain test
K_PAIR = 20_000       # section points in the profile-pairing test
D_PAIR = 400          # orbit depth per side in the profile-pairing test
K_WIT = 30_000        # section points in the climb-witness test
D_WIT = 300           # orbit depth per side in the climb-witness test
K_PRE = 1_000         # section points in the growing-preimage existence check
PRE_DEPTH = 12        # backward DFS depth for the preimage check
CHAIN_LINKS = 200     # links in the greedy backward chain
CHAIN_DEPTH = 14      # backward DFS depth per chain link
WORD_MAX_L = 6        # max length of periodic parity words examined

# ---------------------------------------------------------------- map
def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

def in_S(n):
    return n % 144 == 10

def S_point(k):
    return 10 + 144 * k

def return_map(n, cap=STEP_CAP):
    """First return of the T-orbit of n to S, or termination.

    Returns (rho, Rn, word, status):
      status "return": Rn in S is the first S-point after n (rho >= 1 steps),
        word is the parity vector of the excursion (0 = even step, 1 = odd).
      status "term": the orbit reaches 1 after rho steps without re-entering
        S (Rn is None). n terminates; the return map is undefined here.
      status "cap": no return and no 1 within cap steps (Rn is None).
    NOTE: R is a PARTIAL map on S. The smallest section point already shows
    it: 10 -> 5 -> 8 -> 4 -> 2 -> 1, never re-entering S.
    """
    x = n
    word = []
    for j in range(1, cap + 1):
        w = x & 1
        word.append(w)
        x = T(x)
        if x == 1:
            return j, None, word, "term"
        if in_S(x):
            return j, x, word, "return"
    return cap, None, word, "cap"

def affine_of_word(word):
    """Excursion word -> (a, b, c) with R(n) = (3^a * n + c) / 2^b, b = len(word).

    Verified against return_map on every replayed point (exact identity).
    """
    a = 0
    c = 0
    # forward affine composition: x -> (3^a x + c) / 2^b
    num_a = 1  # coefficient of n in the numerator
    num_c = 0
    den = 1
    for w in word:
        if w == 0:
            den *= 2
        else:
            num_a *= 3
            num_c = 3 * num_c + den
            den *= 2
    # num_a = 3^a, den = 2^b, num_c = c
    return num_a, den, num_c

# ---------------------------------------------------------------- main replay
def main_replay():
    t0 = time.time()
    rows = []  # (k, n, rho, Rn, a, b, c) for status == "return"
    terms = 0
    term_rhos = []
    caps = []
    for k in range(K_MAIN):
        n = S_point(k)
        rho, Rn, word, status = return_map(n)
        if status == "term":
            terms += 1
            term_rhos.append(rho)
            continue
        if status == "cap":
            caps.append(n)
            continue
        a_pow, den, c = affine_of_word(word)
        # exact identity check: R(n) = (3^a n + c) / 2^b
        assert (a_pow * n + c) == Rn * den, (n, rho, Rn, word)
        assert den == 2 ** rho
        rows.append((k, n, rho, Rn, a_pow, den, c))
    stats = {
        "bound_k": K_MAIN,
        "returns": len(rows),
        "terms_no_return": terms,
        "term_frac": round(terms / K_MAIN, 6),
        "caps_no_return_no_term": caps,
        "term_rho_mean": round(sum(term_rhos) / len(term_rhos), 3) if term_rhos else None,
        "seconds": round(time.time() - t0, 2),
    }
    rhos = Counter(r for _, _, r, _, _, _, _ in rows)
    stats["rho_min"] = min(rhos)
    stats["rho_max"] = max(rhos)
    stats["rho_mean"] = round(sum(r for _, _, r, _, _, _, _ in rows) / len(rows), 3)
    stats["rho_hist_top"] = sorted(rhos.items())[:12]
    climbing = [row for row in rows if row[3] > row[1]]
    descending = [row for row in rows if row[3] < row[1]]
    fixed = [row for row in rows if row[3] == row[1]]
    stats["climbing"] = len(climbing)
    stats["descending"] = len(descending)
    stats["fixed"] = len(fixed)
    stats["climbing_frac"] = round(len(climbing) / len(rows), 6)
    stats["max_climb_ratio"] = round(
        max(row[3] / row[1] for row in climbing), 6) if climbing else None
    stats["max_climb_n"] = max(climbing, key=lambda r: r[3] / r[1])[1] if climbing else None
    stats["min_return_ratio"] = round(min(row[3] / row[1] for row in rows), 8)
    # excursion-type census for climbing returns: (a_pow, den) with threshold
    # climbing  <=>  3^a n + c > 2^b n  <=>  n < c / (2^b - 3^a)  (when 2^b > 3^a)
    typ = Counter()
    thresholds = {}
    for (_, n, _, _, a_pow, den, c) in climbing:
        typ[(a_pow, den)] += 1
        if den > a_pow:
            thresholds[(a_pow, den)] = c / (den - a_pow)
    stats["climbing_types_top"] = [
        {"a_pow": a, "two_b": d, "count": cnt,
         "climb_threshold_n_lt": round(thresholds[(a, d)], 2)
         if (a, d) in thresholds else None}
        for (a, d), cnt in typ.most_common(15)
    ]
    # how many climbing returns have 2^b <= 3^a (unbounded climbing type)?
    stats["climbing_types_unbounded"] = sum(
        cnt for (a, d), cnt in typ.items() if d <= a)
    # descending: smallest R(n) reached
    stats["smallest_return"] = min(row[3] for row in rows)
    stats["returns_to_10"] = sum(1 for row in rows if row[3] == 10)
    return rows, stats

# ---------------------------------------------------------------- forward R-orbits
def forward_chain_test(rows):
    t0 = time.time()
    table = {n: Rn for _, n, _, Rn, _, _, _ in rows}
    memo = dict(table)

    def R(n):
        if n not in memo:
            _, Rn, _, _ = return_map(n)
            memo[n] = Rn
        return memo[n]

    max_consec_climbs = 0
    worst = None  # (n, iters_to_descend, max_consec_climbs)
    never_descend = []
    terminated = 0
    m_needed = Counter()
    for k in range(K_CHAIN):
        n = S_point(k)
        x = n
        consec = 0
        maxc = 0
        descended_at = None
        for it in range(1, MAX_R_ITERS + 1):
            y = R(x)
            if y is None:
                # R undefined: the orbit reaches 1 without re-entering S.
                # Terminating return: the chain is paid in full.
                terminated += 1
                descended_at = it
                break
            if y > x:
                consec += 1
                maxc = max(maxc, consec)
            else:
                consec = 0
            x = y
            if x < n:
                descended_at = it
                break
        if descended_at is None:
            never_descend.append(n)
        else:
            m_needed[descended_at] += 1
        if maxc > max_consec_climbs:
            max_consec_climbs = maxc
            worst = (n, descended_at, maxc)
    return {
        "bound_k": K_CHAIN,
        "max_R_iters": MAX_R_ITERS,
        "never_descended_below_start": never_descend,
        "terminated_via_undefined_return": terminated,
        "iters_to_descend_hist": sorted(m_needed.items()),
        "max_consecutive_climbing_returns": max_consec_climbs,
        "worst_case": worst,
        "seconds": round(time.time() - t0, 2),
    }

# ---------------------------------------------------------------- profile pairing
def profile_pair_test():
    t0 = time.time()
    met = 0
    nonmeet = []
    meet_depths = Counter()
    for k in range(K_PAIR):
        b = S_point(k)
        comp = 9 * b - 1  # 89 + 1296k
        orb_b = set()
        x = b
        for _ in range(D_PAIR):
            orb_b.add(x)
            x = T(x)
        x = comp
        met_at = None
        for j in range(D_PAIR):
            if x in orb_b:
                met_at = j
                break
            x = T(x)
        if met_at is None:
            nonmeet.append(b)
        else:
            met += 1
            meet_depths[met_at] += 1
    return {
        "bound_k": K_PAIR,
        "depth_per_side": D_PAIR,
        "met": met,
        "nonmeet_count": len(nonmeet),
        "nonmeet_first20": nonmeet[:20],
        "nonmeet_k_mod_16": Counter((b - 10) // 144 % 16 for b in nonmeet),
        "meet_depth_hist_top": sorted(meet_depths.items())[:10],
        "seconds": round(time.time() - t0, 2),
    }

# ---------------------------------------------------------------- climb witnesses
def climb_witness_test(rows):
    """For climbing n, does orbit(n) meet orbit(m), m in S, m < n, at p >= n
    within D_WIT steps on both sides? `seen` maps point -> smallest m in S
    whose D_WIT-step orbit reaches it from above its start (p >= m only:
    p < m < n can never satisfy p >= n)."""
    t0 = time.time()
    seen = {}
    for k in range(K_WIT):
        m = S_point(k)
        x = m
        for _ in range(D_WIT + 1):
            if x >= m:
                if x not in seen:
                    seen[x] = m
            x = T(x)
    climbing = [n for _, n, _, Rn, _, _, _ in rows
                if Rn > n and n < S_point(K_WIT)]
    witnessed = 0
    unwitnessed = []
    witness_ms = Counter()
    for n in climbing:
        x = n
        wit = None
        for _ in range(D_WIT + 1):
            if x >= n and x in seen and seen[x] < n:
                wit = seen[x]
                break
            x = T(x)
        if wit is None:
            unwitnessed.append(n)
        else:
            witnessed += 1
            witness_ms[wit] += 1
    return {
        "bound_k": K_WIT,
        "depth": D_WIT,
        "seen_points": len(seen),
        "climbing_tested": len(climbing),
        "climbing_with_climb_witness": witnessed,
        "climbing_without_witness": len(unwitnessed),
        "unwitnessed_first20": unwitnessed[:20],
        "unwitnessed_k_mod_32": Counter((n - 10) // 144 % 32 for n in unwitnessed),
        "seconds": round(time.time() - t0, 2),
    }

# ---------------------------------------------------------------- backward search
def backward_preimages(y, depth):
    """All x in S with R(x) = y reachable by a backward T-path of length
    <= depth whose intermediate nodes avoid S. DFS from y upward.

    Preimages of v are 2v (always) and (2v-1)/3 if v % 3 == 2 (shortcut
    map: T(w) = (3w+1)/2 = v for odd w iff w = (2v-1)/3). Note S-points
    are 1 mod 3, so the first backward step from y in S is forced: 2y.
    Returns list of (x, path_length)."""
    out = []
    # stack: (value, length, hit_S_inside) ; y itself is in S (start), so
    # intermediate nodes are the ones strictly between x and y.
    stack = [(y, 0)]
    while stack:
        v, d = stack.pop()
        if d >= depth:
            continue
        cands = [2 * v]
        if v % 3 == 2:
            cands.append((2 * v - 1) // 3)
        for w in cands:
            if w <= 0:
                continue
            nd = d + 1
            if in_S(w):
                # w is a candidate preimage x; path nodes strictly between
                # w and y were all non-S by construction (we never push
                # through an S node: see below).
                out.append((w, nd))
                # do not extend through w: a longer path through w would
                # have w as an intermediate S node, so R would not be y.
            else:
                stack.append((w, nd))
    return out

def growing_preimage_check(image):
    """For y in the image of R (small section points), does a growing
    preimage x in S, x > y, exist at backward depth <= PRE_DEPTH?
    y outside the image has no preimage at all, so it is excluded here;
    the image-membership counts are reported by the caller."""
    t0 = time.time()
    missing = []
    depths_used = Counter()
    tested = 0
    for k in range(K_PRE):
        y = S_point(k)
        if y not in image:
            continue
        tested += 1
        found = None
        # iterative deepening; stop at first depth with a growing preimage
        for d in range(1, PRE_DEPTH + 1):
            cands = [x for x, ln in backward_preimages(y, d) if x > y]
            if cands:
                found = (d, min(cands))
                depths_used[d] += 1
                break
        if found is None:
            missing.append(y)
    return {
        "bound_k": K_PRE,
        "image_points_tested": tested,
        "max_depth": PRE_DEPTH,
        "no_growing_preimage": missing,
        "depths_used_hist": sorted(depths_used.items()),
        "seconds": round(time.time() - t0, 2),
    }

def greedy_backward_chain(image):
    """Greedy infinite-chain procedure: from a starting y in the image of R,
    repeatedly take the smallest growing preimage (backward depth <= 14).
    Every link is PAID (to > from). The chain is a finite computed prefix
    of a procedure that continues as long as growing preimages exist."""
    t0 = time.time()
    start = min(y for y in image if y < S_point(K_PRE))
    y = start
    links = []
    for _ in range(CHAIN_LINKS):
        found = None
        for d in range(1, CHAIN_DEPTH + 1):
            cands = [x for x, ln in backward_preimages(y, d) if x > y]
            if cands:
                found = (d, min(cands))
                break
        if found is None:
            break
        d, x = found
        links.append({"from": y, "to": x, "depth": d,
                      "growth": round(x / y, 6)})
        y = x
    ratios = [l["growth"] for l in links]
    return {
        "links_built": len(links),
        "start": start,
        "end": y,
        "min_growth_per_link": min(ratios) if ratios else None,
        "max_growth_per_link": max(ratios) if ratios else None,
        "mean_growth_per_link": round(sum(ratios) / len(ratios), 6) if ratios else None,
        "first_10_links": links[:10],
        "last_5_links": links[-5:],
        "seconds": round(time.time() - t0, 2),
    }

# ---------------------------------------------------------------- parity paths
def periodic_parity_point(word):
    """Exact fixed point xi of the T-word `word` (0 = even step, 1 = odd).

    T^L(xi) = (3^a xi + C) / 2^L; xi = C / (2^L - 3^a). Verified exactly.
    Returns (xi as Fraction, verified_bool)."""
    A = Fraction(1)   # coefficient of x in numerator
    B = Fraction(0)   # constant in numerator
    D = Fraction(1)   # denominator
    for w in word:
        if w == 0:
            D *= 2
        else:
            A *= 3
            B = 3 * B + D
            D *= 2
    L = len(word)
    a = sum(word)
    assert A == 3 ** a and D == 2 ** L
    xi = B / (D - A)
    # exact verification: apply the word to xi
    x = xi
    for w in word:
        x = x / 2 if w == 0 else (3 * x + 1) / 2
    return xi, (x == xi)

def parity_path_table():
    rows = []
    for L in range(1, WORD_MAX_L + 1):
        for bits in range(2 ** L):
            word = [(bits >> (L - 1 - i)) & 1 for i in range(L)]
            xi, ok = periodic_parity_point(word)
            assert ok
            is_pos_int = xi > 0 and xi.denominator == 1
            rows.append({"word": "".join(map(str, word)), "xi": str(xi),
                         "positive_integer": bool(is_pos_int)})
    pos = [r for r in rows if r["positive_integer"]]
    return {
        "max_L": WORD_MAX_L,
        "words_total": len(rows),
        "positive_integer_points": pos,
        "sample_non_integer": [r for r in rows if not r["positive_integer"]][:12],
    }

# ---------------------------------------------------------------- doubling path
def doubling_avoidance():
    residues = []
    x = 10
    seen = {}
    for i in range(1, 501):
        x *= 2
        r = x % 144
        assert r != 10, f"doubling path hit S at i={i}"
        residues.append(r)
        if r in seen:
            cycle_start = seen[r]
            break
        seen[r] = i
    else:
        cycle_start = None
    return {
        "checked_i_up_to": 500,
        "hit_S": False,
        "residue_cycle": residues[cycle_start:] if cycle_start is not None else None,
        "residue_cycle_start_i": cycle_start,
    }

# ---------------------------------------------------------------- driver
def main():
    out = {"method": "M5 return-map inversion, section S = {10+144k}",
           "T": "shortcut: n/2 if even else (3n+1)/2"}
    rows, stats = main_replay()
    out["replay"] = stats
    # preimage census from the replay table
    pre = Counter(Rn for _, _, _, Rn, _, _, _ in rows)
    image = set(pre)
    out["preimage_census"] = {
        "distinct_return_values": len(pre),
        "preimage_count_max": max(pre.values()),
        "preimage_count_mean": round(sum(pre.values()) / len(pre), 3),
        "preimages_of_10": pre[10],
        "section_points_in_image_frac": round(
            sum(1 for k in range(K_MAIN) if S_point(k) in image) / K_MAIN, 6),
        "smallest_image_point": min(image),
    }
    out["forward_chains"] = forward_chain_test(rows)
    out["profile_pairing"] = profile_pair_test()
    out["climb_witnesses"] = climb_witness_test(rows)
    out["growing_preimages"] = growing_preimage_check(image)
    out["backward_chain"] = greedy_backward_chain(image)
    out["parity_paths"] = parity_path_table()
    out["doubling_avoidance"] = doubling_avoidance()
    print(json.dumps(out, indent=2))
    if len(sys.argv) > 1:
        with open(sys.argv[1], "w") as f:
            json.dump(out, f, indent=2)

if __name__ == "__main__":
    main()
