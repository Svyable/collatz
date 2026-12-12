# Profile ray license: equal-clock theorem + rays for every needed residue (post-#93)

Date: 2026-12-11. Author: Muse (subagent, for Sven).
Base: main e510a06 (#93 merged). Labels exact: **Lean** = `Rays.lean`
(core-only, no imports, exit 0, warningAsError; axioms propext /
Classical.choice / Quot.sound for `ray_clock_eq`, propext / Quot.sound
for the ray theorems); **computational** = `check.py` + `census.c`
exact replay. **No Collatz, Residual11, StepOn, or discharge claim for
any parent, including the 35 obstructed.** Added reach ≠ discharge.

## Setup
`Profile P k := P (10+144k) ↔ P (89+1296k)`. Adjacent family
`B = 3178+4608j`, `b0 = 298+432j`, `Q(b0) = Profile (2+3j)`, and
merged `profile_of_covered_and_small`: `CoveredAdj j → Profile (2+3j)
→ Profile (22+32j)`, i.e. `Q(B)`. #93: `CoveredAdj` 222/222, so
`Q(B) ⇐ Q(b0)` is the single license gap; adjacent recursion and
gate-free rays only produce `Profile (22+32t)`, disjoint from the
needed `k = 2+3j`, `k%32 ∈ {1,2,4,5,10,14,17,18,21,29}`.
Residual (a) was a genuinely new Profile ray family for those classes.

## Correction to the #93 ray search object
#93 searched sample-agreement joins `T^a(10+144k)=T^b(89+1296k)`,
`a,b≤96`, at 3 points of a class mod `M≤4096`. Those are not uniform
rays: a parity-uniform ray (single affine word each side, the object
a Lean ray theorem proves) on `k = r+2^m t` has coefficient
`144·2^m·3^o/2^i` before step `i`, of 2-adic valuation `4+m-i`;
parity is uniform in `t` only while that is `≥1`, so clock
`a ≤ m+4`. A cap-96 uniform ray needs modulus `2^92`, not 4096.
This packet searches/proves the correct object: `a = m+4` primitive
dyadic rays, equal clock (below).

## Shipped
1. **Equal-clock theorem (Lean, uniform).** `ray_clock_eq`: if a
   parity-uniform ray on `k = r+2^m t` ends at common affine form
   with coefficient `C`, odd counts `oL, oR`, clocks `a, b`, so
   `2^a·C = 144·2^m·3^oL` and `2^b·C = 1296·2^m·3^oR`, then
   **`a = b` and `oL = oR + 2`** (via `pow2_mul_pow3_inj`:
   `2^b·3^x = 2^a·3^y → b=a ∧ x=y`). Every uniform Profile ray has
   equal clock; the left side pays exactly two extra odd steps for
   the factor `1296/144 = 9`. Census confirms `oL=oR+2` for every
   ray at `m≤24` (computational).
2. **Rays for every needed residue (Lean + computational minimality).**
   Primitive rays `Profile P (r+2^m t)` for all `t`, one per needed
   `k%32`, each at the minimal modulus for its residue (no ray with
   that residue at any smaller `m`, exact search), all clock `a=m+4`:

   | k%32 | r | m | a | odd L/R |
   |---|---|---|---|---|
   | 1 | 18241 | 16 | 20 | 8/6 |
   | 2 | 479682 | 19 | 23 | 10/8 |
   | 4 | 3332 | 15 | 19 | 8/6 |
   | 5 | 218949 | 18 | 22 | 10/8 |
   | 10 | 546858 | 20 | 24 | 9/7 |
   | 14 | 118414 | 17 | 21 | 9/7 |
   | 17 | 126385 | 17 | 21 | 9/7 |
   | 18 | 731442 | 23 | 27 | 12/10 |
   | 21 | 88789 | 22 | 26 | 13/11 |
   | 29 | 86237 | 17 | 21 | 9/7 |

   Residue 18 (62/222 survivors, the largest class) is last and
   sparsest: first ray at `m=23`, density `2^-23` per class.
3. **Census (computational, exact, m=11..24).** Ray classes mod `2^m`
   (clock `≤m+4`): 1, 3, 9, 30, 93, 259, 682, 1730, 4250, 10179,
   23888, 55130, 125480, 282034; density grows 0.00049 → 0.01681.
   Needed residues first appear: 4@15, 1@16, 14/17/29@17, 5@18,
   2@19, 10@20, 21@22, 18@23 — all ten by `m=23`.
4. **First survivor-covering rays (Lean).** Ray classes cover
   **0/222** survivor `k=2+3j` at every `m≤19`, **1/222** at
   `m=20..24`, **2/222** at `m=25` (computational curve):
   - `j=18369`, `k=55109` (`k%32=5`): ray `k=55109+2^20 t`, clock 24,
     odd 11/9. Lean: `profile_survivor18369 : Profile P 55109`,
     `coveredAdj_18369`. With merged transport, `Q(B)` comparison
     for `B=84647530`.
   - `j=421110`, `k=1263332` (`k%32=4`): ray `k=1263332+2^25 t`,
     clock 29, odd 16/14. Lean: `profile_survivor421110`,
     `coveredAdj_421110`; `Q(B)` comparison for `B=1940478058`.
   These are Profile/Q comparisons only — StepOn discharge still
   needs the sparse/below side, not claimed here.

## Killed / residual
Killed: sample-agreement sparse-ray rescue as stated in #93 (wrong
object; uniform rays obey `a≤m+4` and equal clock); any uniform ray
license at modulus `2^m`, `m≤19`, covering even one survivor;
residue-18 ray below `m=23`.
Residual (exact): ray density is ~1.7% at `m=24` and each needed-
residue ray is a single sparse class, so rays alone license only
2/222 survivors at `m≤25`. A uniform license for all `j` still needs
(b) a license theorem paying `Q(b0)` without `S(b0)`/`22+32t`, or
(c) a `j`-uniform clock bound, or a composition amplifying ray
density (e.g. ray input to a transport whose output class is
denser). None claimed here. The 35 remain obstructed at cap 48;
no discharge.

Verify: own workflow (Rays.lean warningAsError + no sorryAx +
check.py + census.c replay). Created via GitHub API (local worktree
execution-risk flagged, untouched).
