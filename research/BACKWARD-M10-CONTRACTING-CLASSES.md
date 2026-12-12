# Backward Method 10 — Contracting inverse residue-class generator

**Verdict: OPEN.** The generator eliminates **11 of 18,822** Principia request
rays as whole rays; **18,811 remain**. The residual has a precise structural
feature (below). The one-halving frontier is partially open: the k=1 family
and the PR #41 detour charts are found, k ≡ 2 (mod 3) is dead by a modular
obstruction, and k = 3, 4, 6 are failing cylinders at BFS depth 16 — but the
gate-driven detour spray now covers branch 4 at r = 2, which the BFS could
not see. No fixed-depth completeness is claimed; this is computational
evidence only, not a Lean-certified reduction.

## What was built

`scripts/backward_m10_contracting_classes.py` (stdlib only, ~47 s runtime)
generates contracting charts — tuples (x0, dx, y0, dy, a, b) with
T^a(x0 + dx·t) = T^b(y0 + dy·t) for all t ≥ 0, 0 < y0 < x0, 0 < dy ≤ dx —
by five mechanisms, and applies them to all 18,822 request rays (decoded
from Principia's `TriplingMersenneSupport.lean`; SHA-256 digest verified):

1. **Pure strips.** Inverse words (D/I) to length 15: 11,277 classes;
   forward words (E/O) to length 15: 54,257 classes. Every class verified
   by replay. Inverse shadow 246,915/531,441 residues mod 3^12 (46.46%);
   forward shadow 31,473/32,768 (96.05%). These are shadow measures, NOT
   convergence proportions.
2. **Fiber products (depth ≤ 10, the boundary — NOT expanded).** 2,046 maps,
   210,446 compatible unordered pairs, 209,908 valid strictly-contracting
   mixed charts; 49,742 distinct domains; 50 minimal domains after
   containment elimination; density 728,180/746,496 = 97.5464%.
3. **Two-halving control charts (PR #36).** D(n) = r+2 exactly, r = 2..12,
   verified by identity + contraction; exactness by exhaustive inverse
   search for r = 2..6. r = 4 matches `AtlasDepth.lean` depth_six exactly
   (12,879 + 15,552q → 6,439 + 7,776q, clocks 6/5).
4. **One-halving frontier BFS (PR #36 target).** Reverse BFS from seeds
   S_k = 4^k·h + (4^k−1)/3, i = 2..10, k = 1..6, depth 16: 4,186 distinct
   charts, all verified by forward replay. k = 1 yields a uniform closed
   family (x0, 9·2^(i+2), y0, 2^(i+5), i+2, i+5), ratio dy/dx = 8/9,
   verified i = 2..16. k ≡ 2 (mod 3) is DEAD: S_k ≡ 0 (mod 3), doublings
   preserve it, no odd inverse is ever legal. k = 3, 4, 6: 0 charts at
   depth ≤ 16 — precise failing cylinders, not a proof of nonexistence.
5. **Detour spray (PR #41).** Gate-driven: detour word w after q_k changes
   C to C_w (E: C_w ↦ 2C_w + 3^d; O: C_w ↦ 2C_w, d ↦ d+1); a tail of s odd
   inverses is legal iff 3^min(r,d+s) | C_w. Spray r = 2..6, k = 1..5,
   words ≤ 3 letters (≤ 2 doublings), tails 1..18: 329 (r,k,w,s) hits, 35
   distinct new charts, 26 (r,k,detour) combos. Reproduces the PR #41
   headline exactly: r=2, k=4, OE+O15 → (48,614,395, 76,527,504,
   42,631,167, 67,108,864, 4, 26), verified by forward replay AND by a
   reverse walk with explicit legality checks. New branch-4 charts beyond
   PR #41: OE+O16, OE+O18, EE+O18, EEO, OEO+O18. Route 1 gate confirmed:
   bare k=4 (r=2) admits no odd tail; bare k=10 admits a tail only once
   it is long (s=70 works, s≤18 does not — the tail must pay for the 4^10
   seed growth). The bare k=1 detour rediscovers the frontier k=1 family
   (e.g. (107,144,95,128,4,7) at r=2,k=1,"",s=4) and extends it to
   longer tails (s=17,18).

## Mersenne reproduction — and the per-ray vs per-parent distinction

Reproduced: class 433 mod 729 (word DIDIDIIII, slope 512/729), rays [0,1]
only; row 0 by forward OOOEOOEE (39+256t → 38+243t). **Rays 0 and 1 are
NOT eliminated as rays by this sweep.** The Mersenne argument eliminates
the Mersenne *parents* on those rays (ray 0: sources ≡ 39 mod 256; ray 1:
sources ≡ 433 mod 729, i.e. 1/27 of its sources) — a per-parent
elimination, not a per-ray one. A ray is eliminated here only when *every*
source on it has a D-certificate. This sweep's 11 eliminations are whole
rays; the Mersenne parents are a separate targeted result, reproduced
in-script but not counted in the 11.

## Elimination counts (per channel, 18,822 rays)

| channel | rays |
|---|---|
| pure strips (1-D tree union) | 10 |
| mixed charts (exact 2-D check, 127 candidates, 0 undecided) | 0 |
| single-chart containment: control | 0 |
| single-chart containment: frontier (k=1, i=2) | 1 (ray 18022) |
| single-chart containment: detour | 0 |
| **TOTAL eliminated** | **11** |
| **residual** | **18,811** |

Strip-eliminated rays (all by forward classes; no ray is solo-eliminated
by any single inverse class): 15063, 15064, 15280, 15281, 15282
(word OOOOOEOOEEEE, solo 5); 15162, 15163, 15164 (OOOOOOEOEEEE, solo 3);
17680, 17681 (OOOOOEOOEEEOE, solo 2). Each of the 10 is eliminated by a
single forward class. Per-class touched/solo counts for all 65,534 classes:
`research/backward-m10/backward-m10-per-class.tsv`. The most-touched
forward class touches 342 rays but eliminates none alone — most classes
touch many rays and close none.

## Atlas cross-check (M14's `atlas-depth10/counts.json`)

| quantity | M10 (strict) | M14 (reference) |
|---|---|---|
| maps | 2,046 | 2,047 |
| valid fiber products (unordered) | 209,908 | 212,492 |
| distinct residue domains | 49,742 | 49,980 |
| minimal domains | 50 | 36 |
| density | 728,180/746,496 = 97.5464% | 728,563/746,496 = 97.5977% |
| rays partially intersecting atlas | 510 | 510 (exact) |

Deltas are definition differences, not errors: M14 counts the depth-0 map
(2,047 vs 2,046) and *eventually*-contracting charts (210,119 oriented,
finite exceptions allowed); M10 counts strict contraction (y0 < x0,
dy ≤ dx for all t ≥ 0). The 510-ray partial-intersection count matches
exactly. Atlas artifacts: `atlas.json`, `minimal-charts.tsv` in the
shared `erdos-cook/backward-sweep/atlas-depth10/` directory (alongside
M14's `counts.json` / `charts.json` / `enumerate_depth10.py`).

## Residual structure — the shared feature

- Stride valuations: v3(s) modal 5 (15,196/18,811 = 81%), v2(s) modal 11
  (14,360 = 76%). The residual rays live deep in both trees, where strip
  coverage is thin.
- n mod 3: 0 → 11,265 rays, 1 → 7,546. **11,265 residual rays (60%) have
  ALL sources ≡ 0 (mod 3)** — no odd inverse ever applies to them, so no
  inverse class can cover them; only forward classes or mixed charts can.
  This is the debt/obstruction regime (fixed-depth obstruction: sources
  with n ≡ −1 mod 2^K, n ≡ 0 mod 3^L resist every fixed-depth catalogue).
- Uncovered residues mod 3^12: 284,526 of 531,441 (53.5%) admit no inverse
  class at all.
- 73 rays have v3(s) > 12 or v2(s) > 15 and were tested at ancestor nodes
  (sufficient condition; undercount, not overcount).

## Secondary effect: the 269 live parents

Live S(b) recomputed on the 13 progressions (t < 2000): 269, as expected;
Residual11 confirmed on all 269. **10 of 269 parents lose all requesting
sources** under D (parents 4341, 13752, 16374, 29304, 29496, 47233, 74742,
119286, 121473, 269814); 259 kept. This does NOT prove the removed
comparisons under the original rank — the sparse set changed, so the rank
argument must be rebuilt (see below).

## Coalescence witnesses (11/11 eliminated rays)

One explicit (ray, x, y, chart, word) per eliminated ray; x is the first
source on the ray, y < x with T^a(x) = T^b(y):

- 15063, 15064, 15280, 15281, 15282: (1,936,287 → 1,033,853, fwd OOOOOEOOEEEE)
- 15162, 15163, 15164: (1,435,839 → 766,646, fwd OOOOOOEOEEEE)
- 17680, 17681: (8,074,143 → 6,466,609, fwd OOOOOEOOEEEOE)
- 18022: (25,460,763 → 23,842,543, frontier n:O^2EO|m:OOOOEOOOOEEOOEE)

Full list in `research/backward-m10/backward-m10-summary.json`
(`witnesses`).

## Scope, limits, and what this does NOT claim

- **Computational evidence only.** No Lean certification; nothing here is a
  certified reduction. The Mersenne elimination is not Lean-certified.
- **No fixed-depth completeness.** Coverage is reported per ray and per
  class, never as a proportion of Collatz proved. Shadow measures (46.46%
  inverse, 96.05% forward) are measures of admissible residue classes,
  not of trajectories proved to converge.
- **Rank caveat (binding).** This work changes the sparse set (two-sided
  pruning). It does not prove the removed comparisons under the original
  rank, and the 10 parents removed from S2 do not close anything under
  M1's original-rank result (PR #21). The rank argument must be rebuilt
  on the pruned set.
- **Variable depth only.** The fixed bounded-clock atlas was NOT expanded
  (PR #36 standing order). The detour spray is a variable-depth method:
  tails up to 18 here, 70 for the bare k=10 check.
- **Coordination.** M2 (contraction family, `research/backward-m2-…`) and
  M16 (detour-chooser, input-first, `research/backward-m16-…`) are
  complementary: this generator is class-first (detour → progression →
  rays); M16 is input-first (live input → its detour). M14 owns the
  chart/atlas definitions; this script cross-checks them, it does not
  redefine them.

## Replay

```
python3 scripts/backward_m10_contracting_classes.py \
  ../TriplingMersenneSupport.lean \
  --out /tmp/m10out \
  --atlas-dir ~/workspace/erdos-cook/backward-sweep/atlas-depth10/
```

Runtime ~47 s on this VM. Outputs: `backward-m10-per-class.tsv`
(65,534 classes), `backward-m10-charts.tsv` (63,773 charts: 59,476 strip +
50 minimal mixed + 11 control + 4,186 frontier + 15 k=1 + 35 detour),
`backward-m10-summary.json` (elimination lists, witnesses, detour spray,
residual structure). The 209,908 mixed charts are reproducible from the
script and are not stored row-by-row; the 50 minimal domains are in
`atlas.json` / `minimal-charts.tsv`.
