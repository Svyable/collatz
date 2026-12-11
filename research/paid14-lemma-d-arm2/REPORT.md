# Paid 14 checker + Lemma D Steps 2–4 + arm-2 residues

Date: 2026-12-11. Author: Muse (subagent, for Sven).

## Verdict

1. **The 14 blocked paid cases are Lean-certified.** A reflected
   checker (`Test4Check.lean`) replaces kernel `decide` on
   `test4 B = false`: algebra reduces `test4` to
   `fcB = bkB = sB = false` (one paid sweep, not four), and the
   sweep `paidC` is defined by explicit `Nat.rec` so the kernel
   reduces it iteratively instead of unfolding `brecOn` (the OOM
   wall). Soundness/completeness vs the original `paidReaches` is
   proved (`paidReaches_eq_paidC`, `test4_false_of`); no
   `native_decide`, standard axioms only. All 14 per-j files
   (`J155664` … `J421105`, sweep bounds 3648–9869) build exit 0
   with `q_paid_j* : Q P B`. **StepOn case count: 49/49**
   (33 paid + 2 gate-free from earlier packets + these 14),
   modulo the finite-case-split assembly `StepOn S DischargedFin`
   (T1), which is now the exact residual — no certificate is
   missing.
2. **Lemma D Steps 2–4 formalized** (`LemmaDSteps.lean`, core-only,
   imports `LemmaDCore`): shift-by-odd-multiple-of-`2^J` lemma,
   exact binomial odd-count distribution `cnt J k = binom J k`,
   weighted sum `∑_{x<2^L} 3^o·2^(L−o) = 5^L`, integer tail bound
   `3^t·2^(L−t)·#{x<2^L : o ≥ t} ≤ 5^L`, forcing threshold
   `o ≥ 3J/5`, injection counting (`count_le_of_inj`), and the
   per-block bound
   `3^(3J/5)·2^(J−3J/5)·(surviving ray params in dyadic block J)
   ≤ 5^J` (`block_weighted_bound`). Residual, exact: geometric
   block sum with real exponent `0.98` + finite union over the
   18,822-ray table (final `|S ∩ [0,X]| = O(X^0.98)` assembly).
3. **Arm-2 uniform words on further subclasses**
   (`Arm2Residues.lean`, exact BFS in `arm2_bfs_residues.py`):
   `j ≡ 5 (mod 16)`, `0 (mod 64)`, `1 (mod 64)`, `4 (mod 128)`
   transport arm 2 to the matching label `9B − 1`, Lean-checked,
   standard axioms (`246 (mod 256)` word BFS-verified only;
   Lean omega recursion-depth at coefficients ~10^7). BFS census mod 512
   depth ≤ 35: 164/512 classes have words (all `7 mod 8`, half of
   `5 mod 8`, 30/64 of `0`, 30/64 of `1`, 6/64 of `4`, 2/64 of
   `6`); **none of `2 mod 8` or `3 mod 8`** within the bound —
   a bounded-search constraint, not an obstruction theorem.
   `j = 17587 ≡ 3 (mod 8)` matching label remains open, consistent
   with the earlier no-path-≤68 constraint.

Caveats that travel: standalone mirror setting (`PaidGlue`/`PaidMach`
vendored from `research/overnight6`, no build against upstream
imports); `S` is the vendored 18,822-ray table; `Residual11`
follows the StrictResidual11 pattern (`test4 B` vs upstream
`test4 (B/144)` is a landing-time check); `B ∈ S` for arm-2
matching remains per-instance.

## Verification

`verify.sh` compiles `PaidGlue → PaidMach → Test4Check →` all 14
`J<j>` files, `LemmaDCore → LemmaDSteps`, and `Arm2Residues`,
all `-DwarningAsError=true`, checks no `sorryAx` in axiom audits,
and runs the BFS census script. Lean 4.35.0-rc2.

## Next flip

T1 assembly: finite case split over `DischargedFin` (49 cases,
all now certified) giving `StepOn S DischargedFin` in the mirror
setting; then landing checks (`test4 B` vs `test4 (B/144)`,
upstream `S` identification). Lemma D final assembly and the
`2/3 mod 8` arm-2 invariant (or longer words) are the other two
open gates.
