# Front3: clock/license lever on the 35 obstructed + T1 mirror identification

Date: 2026-12-11. Author: Muse (subagent, for Sven).
Stacked on #90 (anchor minimax on pinned 222); #87 T1 assembly merged
to `main` as `c9b18f2` during this packet.

Exact labels throughout: **Lean** = `MirrorId.lean` (core-only,
generic in the ray table); **computational** = `front3.py`/`front3.c`
exact integer replay with assertions. No Collatz claim, no
Residual11 discharge, no `StepOn` claim for any new parent. Added
reach in the anchor model is not a discharge.

## 1. The 35 obstructed: license is dead at cap 48, clock is the lever

Model pinned as in #90 (alternating join/paid, cap-48 legs, anchors
`c ≡ 10 (mod 144)`, `S(c)`, `c < B` strict, cost = max anchor).
Independent reimplementation (`front3.c`) reproduces #90 exactly:
direct 5/222, ≤1 anchor 44/222, ≤2 anchors 117/222, union 121/222,
obstructed (R-frontier empty, not direct) **35/222**. S anchors
`c ≤ 2,332,121,194`: 2,097,440.

### License expansion at cap 48: zero R-frontier (computational, exact)

Every license type in play was added as paid edges at cap 48:

| license family | why `Q(c)` is paid | R-frontier | L-frontier |
|---|---|---|---|
| `S(c)`, `c < B` (original) | Below, `V(c) = c` | 0/35 | 35/35 |
| small window `c % 9 = 1`, `1769481·c < B` | Below, `V(c) = 1769481c` | 0/35 | 6/35 |
| gate-free `c = 10+144(22+32j)`, `Covered_gf j`, `c < B` | profile coalescence, no Below | 0/35 | 7/35 |
| adjacent `c = 3178+4608j`, `Covered_adj j`, `S(298+432j)`, `c < B` | Below at `b₀` + adjacent | 0/35 | 28/35 |

Combined ≤2-anchor paths (S+candidate, candidate+candidate) at
cap 48: **0/35**. License scarcity is not the obstruction; the
R arm (`9B−1`) is.

### Why: the R ball is joined by O(1) anchors, all unlicensed

Scanning **all** `c ≡ 10 (mod 144)`, `c < B`, license ignored
(computational, exact): the R ball (radius 48) is joined by
**1–18 anchors per B, 156 (B,c) pairs total**, while the L ball is
joined by 16–44,776 (median 1,189). The canonical anchor `b₀`
joins R for **35/35** (it is the minimum such `c` for 23/35) — the
adjacent normal-form join is present; only its license `S(b₀)`
fails (`S(b₀) = 0/222`, recomputed). The other 121 R-joiners are
likewise unlicensed by every family above. So at cap 48 the
obstruction is exactly: *the only anchors that can see the R arm
are ones Below does not pay.*

### Clock lever: exact thresholds (computational, exact over all S anchors `c < B`)

| cap | R-frontier nonempty | single-anchor path | ≤2-anchor path |
|---|---|---|---|
| 48 | 0/35 | 0/35 | 0/35 |
| 56 | 15/35 | 3/35 | 7/35 |
| 64 | 25/35 | 10/35 | 20/35 |
| 80 | 30/35 | 21/35 | — |
| 96 | 33/35 | 29/35 | — |
| 128 | 35/35 | 35/35 | — |

Minimal R-join cap per B: min 49, median 57, max 100. Minimal
single-anchor cap: min 50, median 72, max 109. The binding clock
is query-side: at the best R join, `clkQ` (R-arm clock) has median
55 vs anchor-side `clkA` median 28 — the R orbit's first ~48 points
avoid every S-anchor ball, then enter range. Best joins never meet
at the 1–2 cycle (best cap with meeting point `> 2` equals best cap
for 35/35), so this is not concrete-descent-in-disguise at the
threshold. No scaling with `log2 B`: the smallest obstructed
`B = 4,025,962` needs R-cap 99, while several `B > 10^9` need ≤ 55.
Cap 48 is simply below the R arm's isolation horizon; there is no
uniform cap-48 fix, and a cap that grows with `B` is not supported
by the data (threshold is orbit-geometry, not size).

Killed: license expansion at cap 48 (all families), whole-family
affine anchor at ≤1 (already #90), cap-48 recursion for the 35 in
this model. Residual: a uniform rule that pays `Q(b₀)`-type joins
without `S(b₀)` (i.e. a new license theorem, not more anchors), or
a clock argument that is uniform in the family (per-B caps above
are finite data, not a rule).

## 2. T1 mirror identification (upstream pinned `11eed2df`)

Upstream: PrincipiaMathOrg/collatz-low-clocks @
`11eed2df36508618af4ec2a3df933af752e8d6d2` (public). Definition
locations: `StepOn` in `OneFamilyResidual.lean:14`, `V`/`StepOnS`
in `OneFamilyChainEndToEnd.lean:22,26`, `q_of_sparse_below` /
`Class11` / `Residual11` in `OneFamilyStepBridge.lean:42,229,272`,
`Residual4`/`test4` in `TriplingFullHorizonResidual.lean:145-152`,
`S`/`paperRequests` in `TriplingMersenneSupport.lean:418-422`,
`Q`/`drops`/`liveRay`/`sparse`/`rank` in
`TriplingOneFamilySparseRequests.lean:14,29,60,66,193`,
`TriplingAgreementBelowWith` in `Collatz/Ledger/TriplingRevisedRank.lean:72`,
`shortcutStep` in `Collatz/Ledger/MixedResiduesMore.lean:17`,
`test`/`extended`/`search`/`bank`/`forwardCheck` in
`TriplingOriginalSymmetricResidual.lean` /
`TriplingResistantTwoBlockNative.lean:17`.

### Identifications proved (Lean, generic) + verified (computational)

1. **Step**: upstream `if Even n then n/2 else (3n+1)/2` = mirror
   `collatzStep`/`T` (`even_iff_mod`, `step_eq`).
2. **Descent test**: upstream `drops n f x` checks `f+1` values;
   mirror `dropsFrom k n x` checks `k`. `drops_eq`:
   `Up.drops n f x = dropsFrom (f+1) n x` exactly.
   `survives_eq`: mirror `survives n = !Up.drops n (log2 n + 1) n`.
3. **Ray table** (computational): decoding upstream
   `paperRequests` (codebooks + 295 chunks, decoder in `front3.py`
   behind `UPSTREAM_MERSENNE_SUPPORT`) gives **18,822 tuples
   identical to the vendored mirror table, order included**
   (sha256 of space-separated lines
   `273f4306d7b17b467efa1ae0e3a6bb9229a2ec314fb098ccaee83ff9c5cdde92`;
   note PaidMach's header hash uses a different serialization).
   Every ray: `b % 144 = 10`, `d % 144 = 0`, `d ≥ 144`, `n > 0`.
4. **Sparse set**: `sparse_eq_inS` — on profile `c % 144 = 10`,
   upstream `sparse` = mirror `inS` as Bools, any table with
   `d > 0`. `inS_profile` — with the table congruences, mirror
   membership forces `c % 144 = 10`, so upstream's guard is
   redundant and the two `S` predicates agree everywhere.
5. **Rank**: `V_eq_rank` — mirror `V S c = if S c then c else
   1769481c` = upstream `rank … 196609 c` given `S` agreement
   (`9·196609 = 1769481`).
6. **Below**: upstream `∀ c, 0<c → c%9=1 → W c < W B → Q P c` vs
   mirror `V c < B`. `below_iff`: identical at a sparse parent
   (`W B = B`, `W = V` pointwise). The mirror form is *not*
   definitionally upstream; it is equivalent in context.
7. **StepOn landing**: `stepOnMirror_imp_up` — mirror
   `StepOn (S rays) R` ⇒ upstream `StepOn R`, generic in the
   table given positivity/congruences. Note upstream `StepOn`
   takes no `S` parameter (fixed `TriplingMersenneSupport.S`);
   mirror `StepOn S R` with `S` the table set is the right shape.
   Per-case, the only Below use is at `c = b₀(j)` (admitted,
   `b₀ % 144 = 10`), so no general Below conversion is needed for
   the 49 certificates beyond the lemma above.
8. **Residual11**: upstream `Residual11 B = Residual4 B ∧ ¬Class11 B`
   where `Residual4 B = (test4 (B/144) = false)` and `Class11` is
   the height-11 progression **with sparse gate parents**
   (`S(gateA t) ∧ S(gateB t)`), not merely the residue. Mirror
   `Residual11 B = (test4 B = false) ∧ (B−10)/144 % 19683 ≠ 12374`.
   Mirror ⇒ upstream: residue excludes the whole progression, hence
   `¬Class11`; and mirror `test4` (paid-ancestor depth 31) false ⇒
   upstream `test4` (search depth `log2 B + 1 ≤ 31` for `B < 2^31`)
   false, by `search_imp_paidReaches` + `test4_mirror_false_imp_up`
   (Lean) with `fc`/`bank` components definitional (same ranges:
   `forwardCheck` range `log2 B + 2`, `bank` range `log2 (B+1) + 1`,
   same `atPair`). Converse is false in general (depth + Class11
   gates). Computationally for the 49 discharged: `B % 144 = 10`,
   `S(B)`, mirror `test4 = false`, upstream `test4 (B/144) = false`,
   residue `≠ 12374` — all 49/49. Since `hR` is unused in the
   per-case `Q` proofs, Residual11 identification is not on the
   T1 critical path; it certifies the 49 lie in upstream
   `Residual11` as well.

### Residuals (exact)

- **R1 (fuel)**: upstream `liveRay` fuel is `Nat.size s`; mirror
  `survives` fuel is `log2 s + 2` checks = upstream fuel
  `log2 s + 1` in `drops` form. Identification needs
  `Nat.size s = Nat.log2 s + 1` for `s > 0` (true; core/Mathlib
  library identity, not reproved in `MirrorId.lean`, which is
  stated with `log2` fuel). One lemma at landing.
- **R2 (instantiation)**: `MirrorId.lean` is generic in the table
  and does not import `PaidMach`; instantiating
  `stepOnMirror_imp_up` at the vendored table needs the
  computational table identity (item 3) turned into a Lean
  `rays = paperRequests` equation, or an import of the upstream
  closure. Not done here; no upstream import in this packet.
- **R3**: `hq`/`q_of_sparse_below` beyond the admitted instance is
  upstream-proved (`OneFamilyStepBridge.lean:42`); mirror side
  already discharges the admitted instance used by the 49.

## 3. Shipped / killed / residual

Shipped (this packet, draft): clock thresholds exact for the 35
(R-frontier 15/25/30/33/35 at caps 56/64/80/96/128; single-anchor
3/10/21/29/35; ≤2-anchor 7/35 at 56, 20/35 at 64); license
expansion killed at cap 48 (0/35 R-frontier, all families);
all-anchor R-isolation census (1–18 joiners, `b₀` always among
them, license the only failure); mirror identification generic
Lean bridge + computational table/test4 identity for the 49.

Killed: cap-48 license lever; "more anchors" for the 35;
mirror/upstream `Residual11` equality (only ⇒ holds);
`Below` definitional equality (only in-context equivalence).

Residual: uniform license for `b₀`-type joins or uniform clock
rule (the actual theorem-shaped gap); R1/R2 landing lemmas;
`StepOn S R_newFin` recursion untouched.
