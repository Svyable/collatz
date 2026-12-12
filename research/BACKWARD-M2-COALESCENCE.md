# Backward M2: contraction family, dyadic coalescence rule, witness sweep

Status: **computational evidence only — no Lean certification is claimed.**
Nothing here is a theorem in Lean; every identity below is verified by exact
integer arithmetic and replayed numerically as described. Do not cite any
line of this note as proved.

## Verdicts (read first)

| # | Question | Verdict |
|---|---|---|
| (a) | Contraction family covering the surviving climb≥4 classes | **FALSIFIED** as posed: the (p/q) same-companion family is a singleton (the 8/9 of dd15214) to pattern length 16, with zero direct descents; the t-target and z-target transports have no non-trivial member at depth ≤16 for r=4..6 (depth ≤12 for r=4..8), confirmed by an independent numeric reverse-BFS. The whole surviving frontier S stays uncovered by this route. |
| (a') | Mersenne nine-edge contraction (verified instance) | **VERIFIED**: T⁹(303+512t) = 433+729t, pattern OOOOEOEOE, factor 512/729 ≈ 0.7023. It is a member of the contraction family, but it eliminates the Mersenne request family, not the climb≥4 classes. See §5. |
| (b) | Uniform meeting rule covering a residue class completely | **FOUND — the dyadic coalescence rule** (§3). It covers a full 1/4 of all residues, and each of its classes completely. It generalizes the j≡7 mod 8 bridge. |
| (c) | Coalescence witnesses for all residues (numeric sweep) | **DONE**: 98.94% of n ≤ 10⁶ have a smaller witness within 16 steps; the affine rules predict the closest witness exactly (0 cross-check violations). The 1.06% without a witness are concentrated in n ≡ 15 mod 16. |
| (a+c) | Chain: close S via coalescence (z ~ z−d, B(z−d), 6(z−d)+1 ~ 6z+1) | **Essentially empty**: closes 0.15% of S (only S₅, 384/65536 of its classes). The second meeting (offset 6d) is the bottleneck. |
| clock | Unequal-clock (asynchronous) meeting hunting on affine families | **RETIRED** per the Dec 10 clock-agreement note: equal slopes force equal powers of 2, hence equal step counts. All searches below were already synchronous (equal (a,s)); nothing is claimed from unequal clocks. The contraction transports use different depths on *different* targets, which is not the retired hunt. |

## 1. The surviving frontier (background, dd15214)

T is the shortcut Collatz map, B(z) means z ~ 6z+1 for z ≡ 2 mod 3.
With z = 27k−1, w = 24k−1 (w+1 = 8(z+1)/9), T²(w) = 2z+1 and
T³(6w+1) = 6z+1, so B(z) iff C(z) (z ~ 2z+1) given B(w). For odd
z = 2^r·u − 1 with g = v2(3^r·u − 1) ≥ 2, C(z) iff B(t) with
t = (3^r·u − 1)/4; for r ≥ 4, t > z. Surviving frontier S: z ≡ 26 mod 27,
odd, r ≥ 4, g ≥ 2 — 3.125% of z ≡ 26 mod 27. Replay (200,000 values,
`backward_m2_contraction.py replay`): S_r has share 2^−(r−3) of S
(r=4: 1/2, r=5: 1/4, r=6: 1/8, …).

## 2. (a) Contraction family — falsified as posed

### 2.1 Same-companion (p/q) search

A pattern π of length s with a odd steps sends x to (3^a·x + c(π))/2^s.
For T^s(w) = 2z+1 and T^(s+1)(6w+1) = 6z+1 with w = p·n−1, z = q·n−1,
the coefficients force a common a, the second length s+1, and
c(π₁) = 3^a − 2^s, c(π₂) = 5(3^a − 2^(s+1)), p = 2^(s+1), q = 3^a.
Exhaustive over all patterns to length 16 (`backward_m2_contraction.py pq`):
**exactly one row** — the 8/9 itself (a=2, s=2, OO / OOE, legal for all n,
replay over 200 values passes). A direct descent T^s(w) = z,
T^s(6w+1) = 6z+1 has **zero** rows to length 16. Analytic note: for the
e=1 subfamily (second length a+1) the max-achievable pattern constant
2(3^a−2^a) is below the required 5(3^a−2^(a+1)) for every a ≥ 3, so no
further member exists there at any length; the remaining (a,e) cases are
ruled out computationally to length 16. The 8/9 is the unique
same-companion contraction in scope — and since its companion C(z) is
exactly where S survives, it covers **no** surviving class.

### 2.2 t-target and z-target transports

For each r ≥ 4, parametrize S_r by z(s) = 27·2^r·(4s+d) − 1 (d=3 if r even,
else 1; then v2(z+1) = r and g ≥ 2) and t(s) = (27·3^r·(4s+d) − 1)/4.
A reverse BFS over affine forms in s from t(s) and from 6z(s)+1 (resp.
from z(s) and 6z(s)+1) looks for w < z, w ≡ 2 mod 3, with
T^d¹(w) = t and T^d²(6w+1) = 6z+1 (resp. T^d¹(w) = z). Such a w would
close S_r outright (z ~ t ~ w ~ 6w+1 ~ 6z+1, B(w) by least failure).
Result (`backward_m2_contraction.py ttarget`): for every r = 4..8, the
**only** match is the trivial w = z (d¹ = r+2, d² = 0), at depth ≤ 12;
at depth ≤ 16 for r = 4..6 (t-target) likewise. An independent numeric
reverse BFS per s (r=4,5; s=0..4; depth 12) confirms: no non-trivial w.
The reverse trees are genuinely thin (~300 nodes at depth 12), not
under-explored. **No transport member exists in this search space.**

## 3. (b) The dyadic coalescence rule — the uniform meeting rule

### 3.1 Pattern-pair lemma

Two rays x and x−d meet after patterns (π₁,π₂) with the SAME (a,s) iff
c(π₂) − c(π₁) = 3^a·d (d = −1 is the adjacent pair; d ≥ 1 is a smaller
partner). All meetings below are synchronous (equal clocks).

### 3.2 The rule (named exactly)

**Dyadic coalescence rule.** For all integers a ≥ 1, k ≥ 0, let d = 2^k,
s = k+a+2, and let x ≡ (2^(a+2) − 3)·2^k (mod 2^s). Then, with
t = (x − (2^(a+2) − 3)·2^k)/2^s,
  T^s(x) = T^s(x − d) = (3^a − 1) + 3^a·t.
The patterns are π₁ = E^k·O·E²·O^(a−1) and π₂ = E^(k+2)·O^a, and
c(π₂) − c(π₁) = 3^a·2^k. In particular, writing x = 2^k·y with y odd:
**if y ≡ 5 (mod 8) then x meets x − 2^k in k+3 steps at 2+3t**
(the a=1 case), and this alone covers a full 1/4 of all residues
(one class per k, disjoint by v2(x) = k).

Verified: `backward_m2_dyadic_rule.py` checks the constants, the unique
legal class, and replays t = 0..199 for all (a,k) with a ≤ 8, k ≤ 8
(72 instances, all OK).

| a | class (k=0) | meeting point | instances |
|---|---|---|---|
| 1 | x ≡ 5 mod 8 | 2 + 3t | the j≡7 mod 8 bridge (mirror) |
| 2 | x ≡ 13 mod 16 | 8 + 9t | |
| 3 | x ≡ 29 mod 32 | 26 + 27t | |
| 4 | x ≡ 61 mod 64 | 80 + 81t | |
| 5 | x ≡ 125 mod 128 | 242 + 243t | |
| 6 | x ≡ 253 mod 256 | 728 + 729t | |

The second structural bridge (j≡5 mod 16, patterns OOEE/EOEO, class
x ≡ 3 mod 16) is a separate d=1 rule, not a dyadic instance; it extends
by appending O's to both patterns (the O-append ladder), as does every
row in the census. The dyadic family is the E-prefix direction.

### 3.3 Coverage

Adjacent (d=−1) union coverage of j mod 2^16, reproduced from
`scripts/profile214_affine_search.py` and independently by the
pattern-pair enumeration:

| depth | cylinders | coverage of j |
|---|---|---|
| 8 | 13 | 82/256 = 32.03% |
| 10 | 30 | 351/1024 = 34.28% |
| 12 | 83 | 1476/4096 = 36.04% |
| 16 | 780 | 25241/65536 = 38.51% |
| 18 | 2551 | 103358/262144 = 39.43% |

Smaller-partner (d ≥ 1) union coverage of x mod 2^16 (pattern pairs,
s ≤ 16, d ≤ 128): **46079/65536 = 70.31%**; at s ≤ 18: **48114/65536 =
73.42%** (uncovered 17422 = 26.58%). No single parametric family covers
everything; the dyadic rule is the largest one (25%). Fully covered
small classes include x ≡ 5 mod 8, and mod 16 the classes 3, 5, 10, 13.
The coverage grows slowly with depth — there is no evidence it tends to
100% at any finite depth, and no complete residue class is covered by
the adjacent rule alone.

## 4. (c) Witness sweep (n ≤ 10⁶, depth 16)

`backward_m2_coalescence.py sweep`: for each n, the smallest m < n and
the largest m < n whose orbit meets n's orbit within 16 steps
(meeting point anywhere, possibly above n).

- No smaller witness: **10,606 / 1,000,000 = 1.06%**. Their residues are
  concentrated in n ≡ 15 mod 16 (6,542), n ≡ 7 mod 16 (2,032),
  n ≡ 11 mod 16 (2,031) — i.e. essentially all ≡ 7 mod 8 (the climbing
  residues); the single n ≡ 1 mod 16 case is n = 1 itself.
- Closest witness offset d_max = n − m_max: d=1 for 385,193 (38.93% of
  witnessed — matches the affine 38.51%); d=2 for 111,371; d=4 for 42,306;
  d=3 for 34,211; then a long tail (74,403 distinct offsets).
- Smallest witness m_min is usually tiny (27, 327, 127, 763, … top the
  counts) — small orbits cover many values.
- Meeting point above n in 3.49% of witnessed cases (the relaxation
  matters, but rarely for the minimal witness).
- **Cross-check: 0 violations.** For every n, the numeric closest offset
  d_max(n) is ≤ the affine rule's best offset for n mod 2^16 — the
  pattern-pair rules predict the sweep exactly.

## 5. Mersenne nine-edge contraction (verified instance)

Reported Dec 10, re-verified here symbolically and by replay over
t = 0..999: for every t ≥ 0, y = 303+512t < x = 433+729t and
**T⁹(y) = x**, pattern OOOOEOEOE (slopes stay even at every step, so the
pattern is t-independent), contraction factor 512/729 ≈ 0.7023. It
eliminates the Mersenne family J = 253+4374j, B_J = (32·2^J − 34)/3
(B_J ≡ 487 mod 729 for j = 0,1,2, checked). Per the brief: only 2 of the
18,822 request rays can generate this family, the rest excluded by
modular arithmetic at modulus 729 — that ray count is reported, not
re-derived here. **Distinction (recorded):** the elimination changes the
sparse set and therefore requires rebuilding the rank argument; it does
not prove the removed comparisons under the original rank.

## 6. (a+c) Chain: closing S via coalescence — 0.15%

Chain lemma: for z ≡ 2 mod 3 and d ≡ 0 mod 3, if z ~ z−d and
6z+1 ~ 6(z−d)+1 then B(z) follows (z ~ z−d ~ 6(z−d)+1 ~ 6z+1, B(z−d)
by least failure). Tested with the s ≤ 16, d ≤ 768 partner rules
(`backward_m2_chain.py`): **total 0.15% of S closed** (only S₅,
384/65536 of its classes; S₄, S₆–S₉: 0). Three closed S₅ cases were
spot-checked by exact iteration (e.g. z=197855, d=9: meetings at 19808
in 16 steps and at 11738 in 13 steps). The second meeting (offset 6d)
is the bottleneck: d ≡ 0 mod 3 rules are sparse and large offsets have
tiny coverage. The chain is real but negligible at this depth.

## 7. Method 10 (sibling burner) — complementarity, no duplication

Method 10 (`research/backward-m10-contracting-classes`, not yet landed on
the remote as of this writing) builds the systematic generator for
contracting inverse residue classes over all 18,822 request rays
(decoding Principia's packed certificate; prototype seen in scratch).
This burner's machinery is the pattern-pair / reverse-BFS machinery over
residue classes and the climb≥4 frontier — a different generator over a
different scope. The two are complementary; no generator code is
duplicated here. When the M10 branch lands, its generator should be
read and the two rule sets cross-checked for overlap.

## 8. Reproduction

All commands run from the repo root; Python 3 standard library only.

```
python3 scripts/backward_m2_coalescence.py pairs --max-s 16 --max-d 128
python3 scripts/backward_m2_coalescence.py sweep --N 1000000 --depth 16
python3 scripts/backward_m2_dyadic_rule.py --amax 8 --kmax 8
python3 scripts/backward_m2_contraction.py pq --max-s 16
python3 scripts/backward_m2_contraction.py ttarget --rmin 4 --rmax 8 --depth 12 --target t
python3 scripts/backward_m2_contraction.py ttarget --rmin 4 --rmax 8 --depth 12 --target z
python3 scripts/backward_m2_contraction.py replay --N 200000
python3 scripts/backward_m2_chain.py --max-s 16 --dmax 768 --rmax 9
```

Adjacent depth-18/20 counts come from `scripts/profile214_affine_search.py`
(depth 18: 2551 cells, 103358/262144 = 39.43%; depth 20 was running at
submission time — see the PR description for the final number if it landed).

## 9. Files

- `scripts/backward_m2_coalescence.py` — pattern-pair enumeration
  (adjacent + smaller partners), union coverage, numeric witness sweep.
- `scripts/backward_m2_dyadic_rule.py` — verification of the dyadic rule
  family (constants, unique legal class, replay).
- `scripts/backward_m2_contraction.py` — (p/q) family search, t/z-target
  reverse BFS, S replay.
- `scripts/backward_m2_chain.py` — coalescence chain test on S.
- `research/BACKWARD-M2-COALESCENCE.md` — this note.

Raw outputs (not in the repo): the 10⁶-row sweep table and the pair
censuses live in the burner's work directory; the aggregated tables
above are the record. No Lean files are included: no theorem is claimed
proved, and a full lake build was not attempted on this VM (1.5 shared
CPUs, frequent reboots); the Lean certification path for the dyadic rule
is to state it with `collatzStep` from `Collatz/Engine.lean` following
the `Profile214Bridge.lean` certificate pattern (explicit `stepEq` /
`iterStep` chains + `omega` parity side-conditions), one theorem per
(a,k) instance, then the closed-form statement.
