# Four-interruption rank-budget regression

This extends [#84](https://github.com/Svyable/collatz/pull/84) on its clock-78 source subray. The shortcut Collatz map is T. The two physical parents to compare are B and 9B−1, and a forward wallet pays at a clock i if 0 < 196609·T^i(arm) ≤ B. The pinned forward budget is bitlength(B), not a fixed 438. Pinned Principia revision: 11eed2df36508618af4ec2a3df933af752e8d6d2. The request mapping is the #81 row 18551.

| Control | Exact outcome |
| --- | --- |
| 466-bit specimen | First left/right payments at 89 and 481. The right misses its actual 466-step forward budget and the bank; inverse status is unknown. Do not infer Residual11. |
| Its larger congruence lifts | Both arms pay within the actual budget by clock 481. |
| Unbounded sparse all-odd continuation | The right misses through 438, but both arms pay within budget by clocks 89 and 452 for all specified sufficiently large members. |

## Affine transport

On a fixed parity word the exact map is (g·x+a)/2^i, with g odd and a nonnegative. On odd steps update g→3g and a→3a+2^i; on even steps keep them. Sharing h shortcut parities is equivalent to agreement modulo 2^h: both final values are integral, and the odd slope is a unit; conversely each step loses at most one low binary digit. For two source endpoints Y+Cj with C odd, this equivalence preserves the congruence on j. The parent stride D has v₂(D)=68, so h source parities give h+68 parent parities on both physical arms.

For an arm bounded initially by mB, the strict inequality 196609·T^i(arm)<B follows when the slope slack S=2^i−196609·m·g is positive and B>196609·a/S. The replay checks these inequalities with m=1 or 9. A uniform **miss** through 438 follows from 8·196609·g>2^i for each right-arm prefix, because 9B−1≥8B. Do not use a failed search as a miss certificate.

The explicit specimen has j<2^413. Every other nonnegative member of its cylinder has j'=j+2^413·t with t≥1 and parent at least 2^481, so clocks 89 and 481 both fit. Sharing 413 source bits fixes those words; the computed payment floors are 3,191,992 and 1,413,211. Only the original member is too short for the right-arm clock 481.

## Unbounded sparse counterfamily to clock 438

Put r=j mod 2^252 and y=T^330(X₀+F·r), with X₀,F and B₀,D as in the replay. At j'=r+2^252·u the first 330 source parities are fixed, since F=2187·2^78. No such prefix drops below the origin: at every prefix the replay checks g≥2^i and a≥0. There are 298 odd steps at clock 330, hence the source there is y+3^305·u. Choose integers L≥1024 in the verified residue class 2^L≡y+1 mod 3^305, and set u=(2^L−y−1)/3^305. The verifier lifts an exponent one factor of three at a time and checks that adding period 2·3^304 preserves the equation. The set of admissible L is unbounded. The clock-330 source is 2^L−1, so its next L steps are odd and increasing. The original source is <2^(330+L) since X₀+F·r<2^447, F·2^252=2187·2^330, and 2·2187<3^305. Therefore no drop occurs within its bit-length, which gives sparse membership through the pinned request as in #81.

A positive modular control uses the same r and odd suffix, constructed modulo 2^600 after clock 330. It fixes the 384 source parities after clock 78 that are needed for the two wallet proofs. The verifier checks the four interruption positions and the exact universal miss/pay inequalities. Since y<2^483, 3^305<2^610 and L≥1024, we have u≥2^(L−611) and B≥2^733; the affine floors and bit-length budget are satisfied. Thus this family misses 438 but clears the pinned forward test at its own budget. This is not a result for all four-interruption cylinders.

Run `node research/profile-seam49-clock-regression/verify.mjs`. This is a written proof with finite exact arithmetic replay, **not Lean**. Keep deadline-miss, actual-forward-budget-miss, and bank/inverse residual status separate in future search output.
