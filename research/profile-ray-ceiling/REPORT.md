# Profile ray ceiling: exactly 29/222 survivors can ever be ray-licensed (post-#94/#95)

Date: 2026-12-12. Author: Muse (subagent, for Sven).
Base: main 1446f47 (#95 merged). Labels exact: **Lean** =
`Ceiling.lean` (core-only, no imports, exit 0,
`-DwarningAsError=true`; axioms propext/Quot.sound, none for
`ray_necessary`); **computational** = `check.py` exact replay
(survives `python3 -O`). **No Collatz, Residual11, StepOn, or
discharge claim for any parent, including the 35 obstructed
at cap 48.** Added reach ≠ discharge.

## Setup
`Profile P k := P (10+144k) ↔ P (89+1296k)`; adjacent family
`B = 3178+4608j`, `Q(b0) = Profile (2+3j)`, `CoveredAdj`
222/222, merged transport gives `Q(B)` from `CoveredAdj j +
Profile (2+3j)`. #94: equal-clock rays, 2/222 survivors at
`m≤25`, residual was density-amplifying composition or a
license theorem / j-uniform clock.

## Shipped
1. **Ray ceiling (Lean necessity + computational certificate).**
   `ray_necessary`: a parity-uniform ray covering `k` at clock
   `a` forces concrete equal-clock meet
   `T^a(10+144k) = T^a(89+1296k)` with odd-count difference
   exactly 2. `no_meet_after_cycle`: after both orbits enter
   `{1,2}`, value and odd-count difference are 2-periodic, so
   if neither residue class mod 2 at entry has meet+diff-2,
   no later clock does. Census: exactly **29/222** survivors
   ever meet with diff 2 (first meet `a≤122`); the other
   **193/222** are cycle-certified (entry `a≤275`, finite
   pre-entry check; exactly 3 boundary cases
   j=54006, 92224, 244470 have diff 2 at entry+1 but opposite
   cycle points). **No ray at any modulus or clock ever
   licenses those 193.** Ray density growth with `m` is
   irrelevant to them.
2. **7 new survivor rays (Lean).** j=38656 (m=33), 11008
   (35), 8438 (39), 2433 (40), 102756 (42), 71488 (44),
   219664 (45): `Profile P (k+2^m t)` + `CoveredAdj j`, each
   minimal modulus (computational). With #94's 2, **9/222**
   survivors are Lean ray-licensed; direct coverage at
   modulus m: 2 (m=25), 4 (35), 9 (45), 16 (60) of 222.
   Profile/Q comparisons only — no StepOn claim.
3. **×3 composition killed (Lean + computational).**
   `triple_step_universal`: `P(10+144k) ↔ P(32+432k)` for
   ALL k at clock 3 (both reach `4+54k`) — first ×3 step is
   free. But ×3 step ray density at m=18 is 28720/262144
   (11.0%) vs direct 1730 (0.66%), while both-steps
   intersection is only 538 (0.21%) < direct: steps are
   anti-correlated. Every fixed intermediate form `u+432k`,
   `u<432`, covers ≤2/222 survivors at m≤28 (best = direct;
   u=32 step1 222/222, step2 2/222). Composition through a
   fixed intermediate does not amplify survivor coverage.
   Near-join (|diff|≤1 density 3.6% at m=18, 21/222
   survivors at m≤25) + shift bridge also tested: 5/222
   total — intersection bottleneck again (exploratory,
   not in checker).

## Killed / residual
Killed: ray license for 193/222 survivors at any modulus
(forever, not just m≤25); fixed-intermediate ×3 composition
amplification; near-join+shift as stated. Residual (exact):
a uniform license must be **non-ray** — a license theorem
paying `Q(b0)` without an affine Profile ray, or a
j-uniform clock argument not factoring through equal-clock
affine joins — and it must handle the 193 diff-≠2 survivors,
for whom even the concrete equal-clock meet has the wrong
odd-count difference. The 35 remain obstructed at cap 48;
no discharge.

Verify: own workflow (Ceiling.lean warningAsError + no
sorryAx + `python3 -O check.py`).
