# Uniform b0 license / clock attack on the 35 obstructed (post-#91)

Date: 2026-12-11. Author: Muse (subagent, for Sven).
Base: main cf3532e (#91 merged). Labels exact: **Lean** =
`Obstruction.lean` (core-only); **computational** = `check.py`
exact replay. **No Collatz, Residual11, StepOn, or discharge claim
for any parent, including the 35.** Added reach ≠ discharge.

## Setup (from merged #91 / PaidGlue)
All 222 survivors are adjacent-family: `B = 3178 + 4608j`,
`b0 = 298 + 432j` (verified row-by-row). PaidGlue
`profile_of_covered_and_small`: `CoveredAdj j → Profile (2+3j) →
Profile (22+32j)`, i.e. `Q(B)` follows from `CoveredAdj j` plus
`Q(b0)` (`Profile (2+3j)`). #91: `b0` joins the R arm 35/35 at
cap 48; only its license `S(b0)` fails (0/222); license expansion
at cap 48 is dead; clock thresholds max R-cap 100 / single 109.

## Shipped
1. **Single-gap isolation (computational).** `CoveredAdj(j)` holds
   **222/222**. So for every survivor, incl. the 35 obstructed,
   `Q(B) ⇐ Q(b0)` with no other missing hypothesis in this route.
2. **Uniform recursion obstruction (Lean, all j).**
   `coveredAdj_small_ne_profile_form`: `CoveredAdj j → 2+3j ≠
   22+32t` for all `t` (axioms propext, Quot.sound; exit 0,
   warningAsError). I.e. `Q(b0)=Profile(2+3j)` can **never** be
   closed by recursing the adjacent reduction or by a gate-free
   ray — both only produce `Profile(22+32t)`, and CoveredAdj forces
   `(2+3j)%32 ∈ {1,2,4,5,7,10,14,15,17,18,21,23,29,31}`, never 22.
   The reduction's output class and its small-input class are
   disjoint mod 32. Enlarging `S` to include b0-parents stalls at
   exactly this: StepOn at `b0` needs the same `Profile(2+3j)`.
3. **No uniform small clock (computational, 222).** Direct orbit
   join `T^≤cap(b0) ∩ T^≤cap(9b0−1)`: cap min/med/max 24/129/270,
   ≤48 only 8/222. `Q(B)` direct: 29/134/275, ≤48: 5/222 (the 5
   direct of #90/#91). A uniform cap-48 (or any small fixed cap)
   clock rule for `Q(b0)` is false on this family; per-B caps are
   finite data, not a rule (consistent with #91 thresholds).
4. **Affine Profile-ray search (computational, exact candidates).**
   Uniform joins `T^a(10+144k)=T^b(89+1296k)`, `a,b≤96`, for all
   `k` in a residue class mod M (3-sample agreement): M=32: 0
   classes; M=128: 0; M=256: 1; M=1024: 4; M=4096: 17 — covering
   **0/222** of the needed `k=2+3j` at every M. New rays exist but
   are sparse (~4/1024 classes) and miss this family entirely at
   cap ≤96.

## Killed
Adjacent-recursion license for `Q(b0)` (uniformly, Lean);
gate-free license for `Q(b0)` (same mod-32 obstruction);
uniform small-cap clock for `Q(b0)`/`Q(B)`; sparse affine-ray
rescue at cap ≤96, mod ≤4096 (0/222 coverage).

## Residual (exact)
A uniform license must be genuinely new: either (a) a Profile ray
family for `k%32 ∈ {1,2,4,5,10,14,17,18,21,29}` (the 222 classes;
cap >96 or non-affine), or (b) a license theorem paying `Q(b0)`
without `S(b0)` and without Profile form `22+32t`, or (c) a clock
argument uniform in `j` despite median direct-join cap 129 — e.g.
via the anchor model at cap growing with a proved bound, not the
finite max 109/100 of #91. None claimed here. The 35 remain
obstructed at cap 48; no discharge.
