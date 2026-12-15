# Affine license rigidity — EXACT WALL + 2 fracture reductions

Date: 2026-12-12. Author: Muse (subagent, for Sven).
Base: main `8cb8b8c` (#97 merged). Labels exact: **Lean** =
`Rigidity.lean` (core-only, no imports, pinned v4.35.0-rc2,
`lean -DwarningAsError=true` exit 0, 0 sorry; axioms
propext/Quot.sound only); **computational** = `check.py`
(survives `python3 -O`, positive/falsifier/boundary controls,
independent affine re-derivation). **No Collatz, Residual11,
StepOn, or discharge claim for any parent.** Added reach ≠
discharge. Draft PR only; not submission-ready.

## Backwards induction

Apex: a uniform license for all 222 survivors, including the
193 never-ray (#97: no equal-clock meet with odd-diff 2, ever).
Beginner's shape question: what must such a license look like?
Any parity-uniform affine license joins the families
`L(k)=10+144k`, `R(k)=89+1296k` over `k = r + 2^m t` to a
licensed relation. The coefficient ratio is forced:
`vR/vL = 9·3^(oR-oL)·2^(a-b)` at clocks `a, b`. Since
`3^p 2^b = 3^q 2^a` forces `p=q, a=b`, every affine join is
rigid — unequal clocks buy nothing, and each licensed relation
pins the odd-count difference exactly.

## Shipped (Lean)

1. `diff_formula` — equal parity patterns transport differences
   exactly: `2^a (T^a x - T^a y) = 3^o (x - y)`.
2. `pow23_rigid` — `3^p 2^b = 3^q 2^a → p = q ∧ a = b`.
3. `coeff_eq` — parity-uniform affine family coefficient
   equation `2^a v = 3^o c1 2^m`.
4. `affine_join_rigid` — any-clock-pair affine join of the L/R
   families forces `a = b ∧ oL = oR + 2`. With #97's census,
   **the 193 admit no affine join at any clocks or modulus**
   (strictly stronger than equal-clock ray ceiling).
5. `defect_rigid` — defect joins pin `(a=b, oL-oR)`:
   self-similar `vR=9vL → 0`, triple `vR=3vL → 1`,
   inverse-triple `vL=3vR → 3`, inverse-self-similar
   `vL=9vR → 4`.
6. `entry_form_wall` — after `{1,2}` entry, licensed form
   `≡10 (mod 144)` never recurs; census conditions are finite.
7. `profile_of_meet` (positive side) — concrete any-clock meet
   licenses that `k`; uniformity is the wall, not the meet.
8. `profile_iff_of_inv_selfsim` + two concrete reductions:
   **Profile(546788) ↔ Profile(278)** (j=182262, clock 68,
   odd 38/34) and **Profile(1456100) ↔ Profile(520)**
   (j=485366, clock 59, odd 32/28). Fine rank `k'` drops by
   ~2000×/~2800× while coarse values rise — fracture shape.
   Family form (computational): `k=546788+2^70 t →
   k'=278+600378541187996484 t`, contraction `β/2^m =
   3^34/2^68`; `k=1456100+2^60 t → k'=520+411782264189298 t`.

## Census (computational)

Licensed defect-join necessary conditions on concrete orbits
to cycle entry (a≤275), all 222 survivors: ray 29; self-similar
0; triple 0; inverse-triple 0; inverse-self-similar exactly
the 2 above. **191/193 never-ray survivors admit no licensed
affine defect join at any clock or modulus.** Controls:
positive rays j=18369/421110; detection-positive j=741
(re-enters `y=9x-1` concretely, never licensed form — falsifier
for the licensed class); boundary j=54006/92224/244470 stay
unlicensed; pow23 brute-force uniqueness p,b≤12.

## Scope / NOT proved

- Profile(278) and Profile(520) themselves are **not** proved;
  the reductions are exact equivalences, not discharges.
- Family-uniform versions of the two reductions are
  computational (affine re-derivation in check.py); Lean
  certifies the concrete instances + the interface theorem.
- Non-affine licenses are untouched: value-dependent clock
  rules, inequality/descent with a pair potential, translation
  licenses for constant-gap families (93 coefficient-equal,
  #101), multi-parameter intermediates. Loc/ent floor (#101
  falsified), ray uniformization, finite shrink templates, and
  residue-counting are not revived.

## Next flip

Minimal missing lemma, now exact: a **non-affine** uniform
ingredient. Candidates ranked by leverage: (1) translation
license `P(y) ↔ P(y+g)` for the constant-gap families
(gap-1 subfamily first); (2) pair-potential descent on a class
closed under the pair step, with base cases disjoint from the
diagonal; (3) a value-dependent clock rule with a proved
bound. Any of these must cross the separating cut with a
strictly paid edge (#98); affine joins provably cannot.

Verify: `bash research/affine-license-rigidity/verify.sh`
(own workflow, exact head).
